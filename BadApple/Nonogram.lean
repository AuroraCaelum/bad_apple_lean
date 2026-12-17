/-
# Nonogram specification

This part does not depend on the resolution. The definitions that do (`Frame`, `rowOf`,
`colOf`, `Solves`, `Pictured`) are generated into `Geometry.lean` by `tools/gen_lean.py`.

A line (a row or a column) satisfies the clue `[l₁, l₂, …]` when placing white blocks of
lengths `l₁, l₂, …` in this order, each separated by at least one cell, reproduces the
line exactly (`FitsFrom`).
-/
namespace BadApple

/-- A line of `w` cells holding one white block of length `l` that starts at cell `s` -/
def blk (w l : Nat) (s : BitVec 8) : BitVec w :=
  BitVec.ofNat w (2 ^ l - 1) <<< s

/-- Placing the blocks `ls` in order on the line `r`, from cell `lo` on, leaves no cell over.
Each placed block is removed from the line (`^^^`), and the next block is searched for
one cell after its end. -/
def FitsFrom (w : Nat) : List Nat → BitVec 8 → BitVec w → Prop
  | [],      _,  r => r = 0
  | l :: ls, lo, r =>
    ∃ s : BitVec 8, lo ≤ s ∧ s ≤ BitVec.ofNat 8 (w - l) ∧
      r &&& blk w l s = blk w l s ∧
      FitsFrom w ls (s + BitVec.ofNat 8 (l + 1)) (r ^^^ blk w l s)

/-- The clue of the line `r` is `ls`. -/
def Fits (w : Nat) (ls : List Nat) (r : BitVec w) : Prop := FitsFrom w ls 0 r

/-- The fixed cells (givens) have the stated colors. -/
def GivensOK {n : Nat} (g : BitVec n) : List (Nat × Bool) → Prop
  | [] => True
  | (k, b) :: rest => g.getLsbD k = b ∧ GivensOK g rest

/-- A nonogram puzzle: row clues, column clues, and fixed cells used only when needed -/
structure Puzzle where
  rows : List (List Nat)
  cols : List (List Nat)
  givens : List (Nat × Bool) := []

/-! ### Continuation form for uniqueness proofs

`FitsFrom` hides the block start positions behind `∃`. A uniqueness proof has to eliminate
those `∃` on the hypothesis side, and doing that with `simp` produces large proof terms; on
big screens this step used to dominate the running time. So `FitsFromK` states "`K` holds
for every way of fitting the line" using only `∀`, and the lemma that derives `K` from
`FitsFromK … K` and `FitsFrom …` is proved once. Each frame then only needs to unfold
definitions (`dsimp`) before handing the goal to `bv_decide`. -/

/-- `K` holds for every way of fitting the blocks `ls` to the line `r`. -/
def FitsFromK (w : Nat) : List Nat → BitVec 8 → BitVec w → Prop → Prop
  | [],      _,  r, K => r = 0 → K
  | l :: ls, lo, r, K =>
    ∀ s : BitVec 8, lo ≤ s → s ≤ BitVec.ofNat 8 (w - l) →
      r &&& blk w l s = blk w l s →
      FitsFromK w ls (s + BitVec.ofNat 8 (l + 1)) (r ^^^ blk w l s) K

theorem FitsFromK.elim {w : Nat} {K : Prop} : ∀ (ls : List Nat) (lo : BitVec 8) (r : BitVec w),
    FitsFromK w ls lo r K → FitsFrom w ls lo r → K := by
  intro ls
  induction ls with
  | nil => intro lo r hk hf; exact hk hf
  | cons l ls ih =>
    intro lo r hk hf
    obtain ⟨s, h1, h2, h3, h4⟩ := hf
    exact ih _ _ (hk s h1 h2 h3) h4

/-- `K` holds if all fixed cells match. -/
def GivensK {n : Nat} (g : BitVec n) : List (Nat × Bool) → Prop → Prop
  | [], K => K
  | (k, b) :: rest, K => g.getLsbD k = b → GivensK g rest K

theorem GivensK.elim {n : Nat} (g : BitVec n) {K : Prop} : ∀ (gs : List (Nat × Bool)),
    GivensK g gs K → GivensOK g gs → K := by
  intro gs
  induction gs with
  | nil => intro hk _; exact hk
  | cons kb rest ih =>
    obtain ⟨k, b⟩ := kb
    intro hk hg
    obtain ⟨h1, h2⟩ := hg
    exact ih (hk h1) h2

/-! ### Decidability instances, so that existence can be proved with `decide +kernel` -/

/-- Position of the lowest set bit of `n` (searching at most `fuel` cells). -/
def lowBit (n : Nat) : (fuel : Nat) → Nat
  | 0 => 0
  | k + 1 => if n % 2 = 1 then 0 else lowBit (n / 2) k + 1

/-- For the start of a block, first try the lowest set bit of the remaining line, and only
if that fails check all 256 values. Both paths decide the same proposition, so nothing
extra needs proving. -/
instance decFitsFrom (w : Nat) : (ls : List Nat) → (lo : BitVec 8) → (r : BitVec w) →
    Decidable (FitsFrom w ls lo r)
  | [], _, r => inferInstanceAs (Decidable (r = 0))
  | l :: ls, lo, r =>
    have : ∀ s : BitVec 8, Decidable (FitsFrom w ls (s + BitVec.ofNat 8 (l + 1)) (r ^^^ blk w l s)) :=
      fun _ => decFitsFrom w ls _ _
    let P := fun s : BitVec 8 => lo ≤ s ∧ s ≤ BitVec.ofNat 8 (w - l) ∧
      r &&& blk w l s = blk w l s ∧ FitsFrom w ls (s + BitVec.ofNat 8 (l + 1)) (r ^^^ blk w l s)
    let s₀ := BitVec.ofNat 8 (lowBit r.toNat w)
    if h : P s₀ then isTrue ⟨s₀, h⟩
    else inferInstanceAs (Decidable (∃ s : BitVec 8, P s))

instance (w : Nat) (ls : List Nat) (r : BitVec w) : Decidable (Fits w ls r) :=
  decFitsFrom w ls 0 r

instance decGivensOK {n : Nat} (g : BitVec n) : (gs : List (Nat × Bool)) → Decidable (GivensOK g gs)
  | [] => isTrue trivial
  | (k, b) :: rest =>
    have := decGivensOK g rest
    inferInstanceAs (Decidable (g.getLsbD k = b ∧ GivensOK g rest))

end BadApple
