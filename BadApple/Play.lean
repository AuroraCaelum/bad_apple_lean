/-
# The player

`Plays fs` says "the remaining frames `fs` can be played one by one".
Advancing one frame requires a proof that the frame is the **unique** solution of some nonogram
(`Pictured p f`).

In `Video.lean` the clues of that nonogram are written directly under each `play`.

```lean
  play  -- 0019
    rows [[], [2], [1, 3], …]
    cols [[], [3, 8, 9], …]
    givens [(193, false)]      -- only when the clues alone allow several solutions
```

`play` builds the puzzle from the written clues and shows that the current frame is its unique solution.

* If `Proofs/Pxxx.lean` has a theorem proved for the same clues (`uniq_0019`), `play` checks that the
  clues are exactly the same and uses that theorem. For large screens `lake build` does these proofs in
  advance, spread over several cores.
* Otherwise it proves uniqueness on the spot (the same procedure as `unique_frame`).

The uniqueness procedure (`unique_frame`) lives in `Unique.lean`.
-/
import Lean
import BadApple.Unique
import BadApple.Widget

namespace BadApple

/-- The remaining frames `fs` can be played in order. -/
inductive Plays : List Frame → Prop
  /-- Playback ends once every frame has been shown. -/
  | fin : Plays []
  /-- If the current frame `f` is the unique solution of the puzzle `p`, move on to the next frame. -/
  | step (p : Puzzle) (f : Frame) (fs : List Frame) : Pictured p f → Plays fs → Plays (f :: fs)

open Lean Meta Elab Tactic

/-! ### Options -/

register_option badApple.screen : String := {
  defValue := "widget"
  descr := "What the infoview shows: \"widget\" (SVG nonogram board, default), \"text\" (the goal as a character picture), or \"both\""
}

register_option badApple.blank : String := {
  defValue := "nbsp"
  descr := "Blank cell character of the character picture: \"nbsp\" (U+00A0, default) or \"braille\" (U+2800)"
}

register_option badApple.prove : String := {
  defValue := "auto"
  descr := "How play proves a frame: \"auto\" (use the precomputed uniq_NNNN if it exists, otherwise prove on the spot), \"lookup\", or \"inline\""
}

register_option badApple.hintRowChars : Nat := {
  defValue := 0
  descr := "Width (in characters) of the widget's row clue area. Setting it to the maximum over the clip keeps the board size fixed across frames. 0 means computed per frame"
}

register_option badApple.hintColCount : Nat := {
  defValue := 0
  descr := "Height (in numbers) of the widget's column clue area. 0 means computed per frame"
}

/-! ### Reading expressions -/

/-- Reads the bits of a frame expression, unfolding constants. -/
partial def frameBits? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if let .const n _ := e then
    match (← getConstInfo n).value? with
    | some v => return ← frameBits? v
    | none => return none
  match_expr e with
  | BitVec.ofNat _ n => return n.nat? <|> n.rawNatLit?
  | OfNat.ofNat _ n _ => return n.nat? <|> n.rawNatLit?
  | _ => return none

/-- Unfolds `cNNNN := fNNNN :: cMMMM` and returns the first frame and the rest; `none` for the empty list. -/
def unconsClip? (c : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const n _ := c.consumeMData | return none
  let some v := (← getConstInfo n).value? | return none
  let_expr List.cons _ f rest := v.consumeMData | return none
  return some (f, rest)

/-! ### Character picture (`badApple.screen "text"`) -/

declare_syntax_cat screen_cell
syntax "█" : screen_cell
syntax "▀" : screen_cell
syntax "▄" : screen_cell
syntax "⠀" : screen_cell
/-- A blank cell (no-break space U+00A0). In any monospace font it is as wide as the other cells. -/
syntax " " : screen_cell
declare_syntax_cat screen_rule
syntax "─" : screen_rule
declare_syntax_cat screen_line
syntax "\n│" screen_cell* "│" : screen_line
syntax "\n┌" screen_rule* "┐" : screen_line
syntax "\n└" screen_rule* "┘" : screen_line
/-- A screen picture. Output-only notation, not meant to be typed in. -/
syntax (name := screen) "▶" ppHardSpace ident screen_line* : term

open PrettyPrinter Delaborator SubExpr in
@[delab app.BadApple.Plays]
def delabPlays : Delab := do
  let opts ← getOptions
  guard (badApple.screen.get opts != "widget")
  let e ← getExpr
  guard (e.getAppNumArgs == 1)
  let some (f, _) ← unconsClip? e.appArg! | failure
  let some bits ← frameBits? f | failure
  let label := mkIdent (Name.mkSimple s!"frame_{clipLabel f}")
  let braille := badApple.blank.get opts == "braille"
  let rule ← (Array.range W).mapM fun _ => `(screen_rule| ─)
  let mut lines : Array (TSyntax `screen_line) := #[← `(screen_line| ┌ $rule* ┐)]
  for r in [0:H / 2] do
    let mut cells : Array (TSyntax `screen_cell) := #[]
    for j in [0:W] do
      let top := bits.testBit (W * (2 * r) + j)
      let bot := bits.testBit (W * (2 * r + 1) + j)
      let c ← match top, bot with
        | true,  true  => `(screen_cell| █)
        | true,  false => `(screen_cell| ▀)
        | false, true  => `(screen_cell| ▄)
        | false, false => if braille then `(screen_cell| ⠀) else `(screen_cell|  )
      cells := cells.push c
    lines := lines.push (← `(screen_line| │ $cells* │))
  lines := lines.push (← `(screen_line| └ $rule* ┘))
  `(▶ $label $lines*)

/-! ### The `play` tactic -/

/-- The clue of one line, e.g. `[2, 1, 3]` -/
declare_syntax_cat badapple_clue
syntax "[" num,* "]" : badapple_clue
/-- A fixed cell `(193, false)`: cell index and whether it is white -/
declare_syntax_cat badapple_given
syntax "(" num "," ident ")" : badapple_given

/-- Shows that the current frame is the unique solution of the nonogram written below, and moves on to
the next frame. When no frames are left, a bare `play` without clues ends the playback.

The clues are not elaborated as Lean terms: `play` reads them directly and builds the puzzle value
(`Puzzle.mk …`) itself, so that the editor opens quickly even with thousands of frames. -/
syntax (name := playTac) "play"
  (ppLine colGt &"rows" "[" badapple_clue,* "]")?
  (ppLine colGt &"cols" "[" badapple_clue,* "]")?
  (ppLine colGt &"givens" "[" badapple_given,* "]")? : tactic

def readClues (stx : Syntax) : TacticM (Array (Array Nat)) :=
  stx[2].getSepArgs.mapM fun c => c[1].getSepArgs.mapM fun n => do
    let some v := n.isNatLit? | throwErrorAt n "play: clues must be natural numbers."
    pure v

def readGivens (stx : Syntax) : TacticM (Array (Nat × Bool)) :=
  stx[2].getSepArgs.mapM fun g => do
    let some k := g[1].isNatLit? | throwErrorAt g[1] "play: a cell index must be a natural number."
    match g[3].getId with
    | `true => pure (k, true)
    | `false => pure (k, false)
    | _ => throwErrorAt g[3] "play: the color of a fixed cell is true (white) or false (black)."

/-- Builds the `List (List Nat)` value of the clues. It is the same expression as writing `[[2], [1, 3]]` in a theorem statement. -/
def cluesExpr (cs : Array (Array Nat)) : Expr :=
  let nat := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [0]) nat
  let lit (xs : Array Nat) := xs.foldr (fun n acc => mkApp3 (mkConst ``List.cons [0]) nat (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [0]) nat)
  cs.foldr (fun c acc => mkApp3 (mkConst ``List.cons [0]) listNat (lit c) acc) (mkApp (mkConst ``List.nil [0]) listNat)

def givensExpr (gs : Array (Nat × Bool)) : Expr :=
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Bool)
  gs.foldr (fun (k, b) acc =>
    let pr := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Bool) (mkNatLit k)
      (mkConst (if b then ``Bool.true else ``Bool.false))
    mkApp3 (mkConst ``List.cons [0]) ty pr acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- Compact string for the widget: blocks separated by spaces, lines by commas. `[[2], [], [1, 3]]` → `"2,,1 3"` -/
def cluesStr (cs : Array (Array Nat)) : String :=
  ",".intercalate (cs.map fun c => " ".intercalate (c.map toString).toList).toList

@[tactic playTac] def evalPlay : Tactic := fun stx => do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let_expr Plays clip := tgt | throwError "play: the goal is not of the form `Plays _`."
  let given (i : Nat) : Option Syntax := if stx[i].isNone then none else some stx[i]
  let some (f, rest) ← unconsClip? clip
    | -- No frames left: finish.
      unless (given 1).isNone && (given 2).isNone && (given 3).isNone do
        throwError "play: no frames are left to play, so no clues should be given."
      let done := mkApp (mkConst ``Plays) (mkApp (mkConst ``List.nil [0]) (mkConst ``Frame))
      unless ← isDefEq tgt done do
        throwError "play: the remaining frame list `{clip}` is not empty."
      goal.assign (mkConst ``Plays.fin)
      replaceMainGoal []
  let label := clipLabel f
  let (some rowsStx, some colsStx) := (given 1, given 2)
    | throwError "play: write the clues of frame {label} as `rows [...]` and `cols [...]`."
  let rows ← readClues rowsStx
  let cols ← readClues colsStx
  let givens ← match given 3 with
    | some g => readGivens g
    | none => pure #[]
  let written := mkApp3 (mkConst ``Puzzle.mk) (cluesExpr rows) (cluesExpr cols) (givensExpr givens)
  let opts ← getOptions
  let mode := badApple.prove.get opts
  let ns := match clip.consumeMData with | .const n _ => n.getPrefix | _ => .anonymous
  let uniq := ns ++ Name.mkSimple s!"uniq_{label}"
  let useLemma := mode != "inline" && (← getEnv).contains uniq
  let (p, proof) ← if useLemma then
      -- The written clues must be exactly the puzzle of the precomputed theorem.
      -- The proof term uses the theorem's own expression, so the one built from the written clues
      -- is dropped after the comparison.
      let thmType ← inferType (mkConst uniq)
      let_expr Pictured pThm fThm := thmType | throwError "play: `{uniq}` is not of the form `Pictured _ _`."
      unless fThm == f || (← withReducible (isDefEq fThm f)) do
        throwError "play: `{uniq}` is about a different frame."
      unless written == pThm || (← withReducible (isDefEq written pThm)) do
        throwError "play: the written clues differ from the puzzle proved in `{uniq}`."
      pure (pThm, mkConst uniq)
    else if mode == "lookup" then
      throwError "play: the precomputed theorem `{uniq}` does not exist. Build the Proofs modules with `lake build` first."
    else
      -- Prove it on the spot, as an auxiliary theorem so that the large proof term does not pile up in the main theorem.
      let picType := mkApp2 (mkConst ``Pictured) written f
      let work ← mkFreshExprMVar picType
      proveUnique work.mvarId!
      pure (written, ← mkAuxTheorem picType (← instantiateMVars work))
  let next ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Plays) rest)
  goal.assign (mkApp5 (mkConst ``Plays.step) p f rest proof next)
  replaceMainGoal [next.mvarId!]
  -- Draw the nonogram board in the infoview.
  if badApple.screen.get opts != "text" then
    let bits := (← frameBits? f).getD 0
    let props := Json.mkObj [
      ("label", toJson label), ("w", toJson W), ("h", toJson H),
      ("bits", toJson (String.ofList (Nat.toDigits 16 bits))),
      ("rows", toJson (cluesStr rows)), ("cols", toJson (cluesStr cols)),
      ("givens", toJson (",".intercalate (givens.map fun (k, b) => s!"{k}{if b then "w" else "b"}").toList)),
      ("rowChars", toJson (badApple.hintRowChars.get opts)),
      ("colCount", toJson (badApple.hintColCount.get opts)),
      ("proof", toJson (if useLemma then s!"uniq_{label}" else "inline"))]
    Widget.savePanelWidgetInfo nonogramBoard.javascriptHash (pure props) stx

end BadApple
