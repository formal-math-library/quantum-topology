import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Levels of a ribbon graph

A ribbon graph meets a horizontal plane, with coordinates `x` and `z`, in framed points. Seen
along `z` they are read from left to right, two points over one `x` by their `z`. When the points
move a little, those that change places cross with the larger `z` on top, and a framing that
passes the cut opposite to that of a drawing gives a curl.

## Main definitions

* `Canon.Skein.RibbonLevel.Level`, `Canon.Skein.RibbonLevel.levelEnds`: levels and their ends.
* `Canon.Skein.RibbonLevel.stepWord`: the word of a small move of a level.
* `Canon.Skein.RibbonLevel.IsLevelWord`: the word of a path of levels.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- Framed points of the horizontal plane: for each, its place and its framing vector, both in the
coordinates `x` and `z`. -/
abbrev Level (ι : Type w) : Type w := ι → (ℝ × ℝ) × (ℝ × ℝ)

/-- The points are distinct and no framing vector vanishes. -/
def IsLevel (c : Level ι) : Prop :=
  Function.Injective (fun i => (c i).1) ∧ ∀ i, (c i).2 ≠ 0

/-- The level `c` is so near to `o` that its points are told apart by the places in `o` and no
framing turns by a right angle. -/
def IsClose (o c : Level ι) : Prop :=
  ∀ i, ‖(c i).2 - (o i).2‖ < ‖(o i).2‖ / 4 ∧
    ∀ j, j ≠ i → ‖(c i).1 - (o i).1‖ < ‖(o i).1 - (o j).1‖ / 4

/-- Further left, or over the same `x` with smaller `z`. -/
def leftOf (c : Level ι) (i j : ι) : Bool :=
  decide ((c i).1.1 < (c j).1.1 ∨ (c i).1.1 = (c j).1.1 ∧ (c i).1.2 ≤ (c j).1.2)

variable (e : ι → TangleEnd κ)

variable (over : ι → ι → Bool)

/-- The strand `a` pulled to the left across the strands `A`, a strand `x` of them being on top
when `over x a` holds. -/
def pullWord (a : ι) : List ι → List (Slice κ Coupon)
  | [] => []
  | x :: A => (pullWord a A).map (Slice.whisker · [e x] []) ++
      [⟨[], .crossing (e x) (e a) (over x a), A.map e⟩]

/-- Strands in the first order brought into the second one by crossings only of those that change
places, `x` being on top of `y` when `over x y` holds. -/
def layeredWord [DecidableEq ι] : List ι → List ι → List (Slice κ Coupon)
  | _, [] => []
  | l, a :: m =>
      (pullWord e over a (l.takeWhile (· != a))).map
          (Slice.whisker · [] (((l.dropWhile (· != a)).tail).map e)) ++
        (layeredWord (l.erase a) m).map (Slice.whisker · [e a] [])

/-- So many curls on a strand, positive ones for a positive number. -/
def curlPower (a : TangleEnd κ) (m : ℤ) : List (Slice κ Coupon) :=
  (List.replicate m.natAbs (curlWord a (decide (0 < m)))).flatten

/-- Curls on strands side by side. -/
def curlsWord (m : ι → ℤ) : List ι → List (Slice κ Coupon)
  | [] => []
  | i :: l => (curlPower (e i) (m i)).map (Slice.whisker · [] (l.map e)) ++
      (curlsWord m l).map (Slice.whisker · [e i] [])

/-- The angle of a framing against that of a drawing, which points to the left of the strand,
with values in `(-π, π]`: it decreases along a positive twist. -/
def frameArg (a : TangleEnd κ) (h : ℝ × ℝ) : ℝ :=
  bif a.2 then Complex.arg ⟨-h.1, -h.2⟩ else Complex.arg ⟨h.1, h.2⟩

/-- How often a framing passes the cut in a small move, counted positive in a positive twist. -/
def turns (a c : Level ι) (i : ι) : ℤ :=
  round ((frameArg (e i) (c i).2 - frameArg (e i) (a i).2) / (2 * Real.pi))

variable [Fintype ι]

/-- The points of a level from left to right. -/
def listing (c : Level ι) : List ι :=
  Finset.univ.toList.mergeSort (leftOf c)

/-- The ends of a level from left to right. -/
def levelEnds (c : Level ι) : List (TangleEnd κ) := (listing c).map e

/-- The word of a small move from `a` to `c`: crossings, the larger `z` on top, then curls. -/
def stepWord (a c : Level ι) : List (Slice κ Coupon) :=
  letI := Classical.decEq ι
  layeredWord e (fun i j => decide ((a j).1.2 < (a i).1.2)) (listing a) (listing c) ++
    curlsWord e (turns e a c) (listing c)

/-- The composite of the small moves between `n + 1` times. -/
def chainWord (γ : ℝ → Level ι) (t : ℕ → ℝ) : ℕ → List (Slice κ Coupon)
  | 0 => []
  | n + 1 => chainWord γ t n ++ stepWord e (γ (t n)) (γ (t (n + 1)))

/-- The word is that of the path `γ` on `[p, q]`: the interval is cut so finely that on each piece
the path stays close to a level, and the word is the composite of the small moves. -/
def IsLevelWord (γ : ℝ → Level ι) (p q : ℝ) (w : List (Slice κ Coupon)) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = p ∧ t n = q ∧
    (∀ k < n, t k ≤ t (k + 1) ∧
      ∃ o, IsLevel o ∧ ∀ s ∈ Icc (t k) (t (k + 1)), IsClose o (γ s)) ∧
    w = chainWord e γ t n

/-- A word of the path `γ` on `[p, q]`. -/
def levelWord (γ : ℝ → Level ι) (p q : ℝ) : List (Slice κ Coupon) :=
  Classical.epsilon (IsLevelWord e γ p q)

end Canon.Skein.RibbonLevel

end
