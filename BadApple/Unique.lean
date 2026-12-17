/-
# Uniqueness proof for a single frame

`unique_frame` proves the goal `Pictured {clues} fNNNN`, i.e. "frame `fNNNN` is the unique solution
of these clues".

* Existence of the solution and the number of clues are computed directly by the kernel (`decide +kernel`).
* For "there is no other solution", `bv_decide` runs a SAT solver and Lean checks the LRAT proof it returns.

`Proofs/Pxxx.lean` imports only this module, so editing `play` or the widget (`Play.lean`, `Widget.lean`)
does not redo finished frame proofs. Conversely, editing this file, `Nonogram.lean` or `Geometry.lean`
makes every frame be proved again.
-/
import Lean
import BadApple.Geometry

namespace BadApple

open Lean Meta Elab Tactic

register_option badApple.satTimeout : Nat := {
  defValue := 3600
  descr := "How long (in seconds) bv_decide waits for the SAT solver on each frame. The default of 10 s is too short for large screens."
}

register_option badApple.statsDir : String := {
  defValue := ""
  descr := "If non-empty, every uniqueness proof writes its running time and LRAT step counts to a per-frame JSON file in this directory"
}

/-- `BadApple.Clip.c0017` → `"0017"`, `BadApple.Clip.f0017` → `"0017"` -/
def clipLabel (e : Expr) : String :=
  match e.consumeMData with
  | .const n _ => toString ((toString n.componentsRev.head!).drop 1)
  | _ => "???"

/-! ### Uniqueness proof -/

/-- Reads the number right before `marker`, e.g. in `"… 12906 steps before trimming …"`. -/
def numberBefore? (s marker : String) : Option Nat :=
  match s.splitOn marker with
  | pre :: _ :: _ => (String.ofList (pre.toList.reverse.takeWhile Char.isDigit).reverse).toNat?
  | _ => none

/-- Runs `x` while collecting the SAT trace messages, and reads the LRAT proof step counts
(before and after trimming) from them. The trace messages are not shown. -/
def withLratCount (x : TacticM Unit) : TacticM (Option Nat × Option Nat) := do
  let saved ← getTraceState
  setTraceState {}
  let msgs ← tryFinally
    (do
      withOptions (fun o => o.setBool `trace.Meta.Tactic.sat true) x
      let ts ← getTraceState
      ts.traces.toArray.mapM fun t => t.msg.toString)
    (setTraceState saved)
  let all := String.intercalate "\n" msgs.toList
  return (numberBefore? all " steps before trimming", numberBefore? all " steps after trimming")

/-- Proves the goal `Pictured p fNNNN`, where `p` is a puzzle with its clues written out.
If `badApple.statsDir` is set, records the running time and the LRAT step counts. -/
def proveUnique (goal : MVarId) : TacticM Unit := do
  let tgt ← instantiateMVars (← goal.getType)
  let_expr Pictured _ f := tgt | throwError "unique_frame: the goal is not of the form `Pictured _ _`."
  let .const fName _ := f.consumeMData | throwError "unique_frame: the frame is not a constant of the form `fNNNN`."
  let label := clipLabel f
  let opts ← getOptions
  let saved ← getGoals
  let t0 ← IO.monoMsNow
  let (t1, lrat) ← withEnableInfoTree false <| withMainContext do
    setGoals [goal]
    -- Number of clues and existence of the solution: computed directly by the kernel.
    evalTactic (← `(tactic| unfold Pictured))
    evalTactic (← `(tactic| refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, UniqueK.sound ?_⟩))
    -- Uniqueness: unfolding the continuation form (UniqueK) leaves only ∀ and →, so it goes straight to the SAT solver.
    evalTactic (← `(tactic| set_option maxRecDepth 2000000 in
      dsimp only [$(mkIdent fName):ident, UniqueK, RowsK, ColsK, GivensK, FitsFromK, rowOf, colOf, blk]))
    evalTactic (← `(tactic| intros))
    let t1 ← IO.monoMsNow
    let timeout := Syntax.mkNumLit (toString (badApple.satTimeout.get opts))
    let lrat ← withLratCount <| evalTactic (← `(tactic|
      set_option maxRecDepth 2000000 in bv_decide (config := { timeout := $timeout })))
    unless (← getGoals).isEmpty do throwError "unique_frame: the proof of frame {label} is not finished."
    pure (t1, lrat)
  setGoals saved
  let t2 ← IO.monoMsNow
  let dir := badApple.statsDir.get opts
  unless dir.isEmpty do
    let j := Json.mkObj [("frame", toJson label), ("total_ms", toJson (t2 - t0)),
      ("sat_ms", toJson (t2 - t1)), ("lrat_before", toJson lrat.1), ("lrat_after", toJson lrat.2)]
    IO.FS.createDirAll dir
    IO.FS.writeFile (System.FilePath.mk dir / s!"{label}.json") (j.compress ++ "\n")

/-- Proves the goal `Pictured {clues} fNNNN`. Used once per frame in `Proofs/Pxxx.lean`. -/
syntax (name := uniqueFrameTac) "unique_frame" : tactic

@[tactic uniqueFrameTac] def evalUniqueFrame : Tactic := fun _ => do
  proveUnique (← getMainGoal)
  replaceMainGoal []

end BadApple
