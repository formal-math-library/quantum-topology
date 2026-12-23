import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.Links3.Garside.IntervalGerm
import Canon.Lemmas.Links3.Garside.PermThree
import Canon.Published3.Garside.BalancedInterval
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs

/-!
# Tests of balanced intervals and their germs

* Every interval is balanced for a length that is constant on conjugacy classes, for instance for
  the reflection length of a Coxeter group.
* In the symmetric group of three letters, the interval below the longest permutation for the number
  of inversions and the interval below a three-cycle for the number of transpositions are balanced
  lattices. The interval below a three-cycle for the number of inversions is not balanced.
* In a cyclic group of order ten there is a balanced interval that is not a lattice.
* The germ of a balanced lattice is a Garside germ, and its divisibility is the order of the
  interval.
-/

namespace Published3.BalancedIntervalSanity

section Conjugation

variable {G R : Type*} [Group G] [AddCommMonoid R] {l : G → R}

/-- For a length that is constant on conjugacy classes every interval is balanced. -/
theorem isBalancedInterval_of_conj (hl : ∀ x y, l (x * y) = l (y * x)) (w : G) :
    IsBalancedInterval l w := by
  intro x
  rw [PrefixLE, hl w, add_comm]

/-- For the reflection length of a Coxeter group every interval is balanced. -/
theorem isBalancedInterval_reflectionLength {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) : IsBalancedInterval (GarsideBaxter.reflectionLength cs) w :=
  isBalancedInterval_of_conj (fun x y => by
    rw [← GarsideBaxter.reflectionLength_conj cs y (x * y), ← mul_assoc, mul_inv_cancel_right]) w

/-- The unit alone is a balanced lattice. -/
theorem isBalancedLattice_one {G : Type*} [Group G] {l : G → ℕ} (h1 : l 1 = 0)
    (h0 : ∀ x, l x = 0 → x = 1) : IsBalancedLattice l 1 := by
  have h (x : G) (hx : PrefixLE l x 1) : x = 1 := h0 x (by
    have h2 : l x + l (x⁻¹ * 1) = l 1 := hx
    omega)
  have h3 : PrefixLE l 1 1 := by simp [PrefixLE, h1]
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun {x y} hx hy => ?_, fun {x y} hx hy => ?_⟩
  · simp [h x hx, h1]
  · rwa [h0 x (by omega)]
  · rw [h x hx, h y hy]
    exact ⟨1, h3, h3, fun _ hc _ => hc⟩
  · rw [h x hx, h y hy]
    exact ⟨1, h3, h3, h3, fun _ _ hc _ => hc⟩

end Conjugation

section Examples

local instance {G : Type*} [Group G] (l : G → ℕ) : DecidableRel (PrefixLE l) :=
  fun x y => inferInstanceAs (Decidable (l x + l (x⁻¹ * y) = l y))

open Equiv PermThree

/-- For the number of inversions the interval below a three-cycle is not balanced. -/
theorem not_isBalancedInterval_inversions :
    ¬ IsBalancedInterval inversions (swap 0 1 * swap 1 2) := by
  unfold IsBalancedInterval
  decide

/-- This interval is a chain; as it is not balanced, it is not a balanced lattice. -/
theorem not_isBalancedLattice_inversions :
    ¬ IsBalancedLattice inversions (swap 0 1 * swap 1 2) :=
  fun h => not_isBalancedInterval_inversions h.isBalancedInterval

/-- For the number of inversions the interval below the longest permutation is a balanced lattice.
-/
theorem isBalancedLattice_inversions : IsBalancedLattice inversions (swap 0 2) := by
  refine Links.IntervalGerm.isBalancedLattice_of_meet ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · unfold IsBalancedInterval
    decide
  · decide

/-- For the number of transpositions the interval below a three-cycle is a balanced lattice. -/
theorem isBalancedLattice_transpositions :
    IsBalancedLattice transpositions (swap 0 1 * swap 1 2) := by
  refine Links.IntervalGerm.isBalancedLattice_of_meet ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · unfold IsBalancedInterval
    decide
  · decide

/-- The length of the elements of a cyclic group of order ten in the generators `1`, `3`, `7` and
`9`. -/
def cyclicLength (x : Multiplicative (ZMod 10)) : ℕ :=
  if x.toAdd = 0 then 0 else if x.toAdd = 5 then 3 else if x.toAdd.val % 2 = 1 then 1 else 2

/-- In a cyclic group of order ten the interval below the element of order two is balanced and not a
lattice: `2` and `4` are both above `1` and above `3`, and nothing lies in between. -/
theorem not_isBalancedLattice_cyclicLength :
    IsBalancedInterval cyclicLength (.ofAdd 5) ∧ ¬ IsBalancedLattice cyclicLength (.ofAdd 5) := by
  refine ⟨isBalancedInterval_of_conj (fun x y => by rw [mul_comm]) _, fun h => ?_⟩
  obtain ⟨d, h2, h4, hd⟩ := h.exists_meet (x := .ofAdd 2) (y := .ofAdd 4) (by decide) (by decide)
  have h1 := hd (.ofAdd 1) (by decide) (by decide)
  have h3 := hd (.ofAdd 3) (by decide) (by decide)
  revert d
  decide

/-- In the germ of the three-cycle `(0 1) (1 2)` for the number of transpositions, `(0 1)` and
`(1 2)` have a product in this order only, and no transposition has a square. -/
theorem mul_transpositions (h1 : transpositions 1 = 0)
    (hl : ∀ x y, transpositions (x * y) ≤ transpositions x + transpositions y)
    (hb : IsBalancedInterval transpositions (swap 0 1 * swap 1 2))
    {x y z : {x // PrefixLE transpositions x (swap 0 1 * swap 1 2)}} (hx : x.1 = swap 0 1)
    (hy : y.1 = swap 1 2) (hz : z.1 = swap 0 1 * swap 1 2) :
    (intervalGerm transpositions (swap 0 1 * swap 1 2) h1 hl hb).mul x y = some z ∧
      (intervalGerm transpositions (swap 0 1 * swap 1 2) h1 hl hb).mul y x = none ∧
        (intervalGerm transpositions (swap 0 1 * swap 1 2) h1 hl hb).mul x x = none := by
  refine ⟨(Links.IntervalGerm.mul_eq_some_iff h1 hl hb x y z).2 ?_, dif_neg ?_, dif_neg ?_⟩ <;>
    simp only [hx, hy, hz] <;> decide

end Examples

section Germ

variable {G : Type*} [Group G] {l : G → ℕ} {w : G} (h1 : l 1 = 0) (h0 : ∀ x, l x = 0 → x = 1)
  (hl : ∀ x y, l (x * y) ≤ l x + l y)

include h0 in
/-- The germ of a balanced lattice is a Garside germ, and its greatest common divisors are greatest
lower bounds. -/
theorem exists_isGarside (h : IsBalancedLattice l w) {Δ : {x // PrefixLE l x w}} (hΔ : Δ.1 = w) :
    ∃ hG : (intervalGerm l w h1 hl h.isBalancedInterval).IsGarside Δ,
      ∀ x y c : {x // PrefixLE l x w},
        PrefixLE l c.1 (hG.gcd x y).1 ↔ PrefixLE l c.1 x.1 ∧ PrefixLE l c.1 y.1 := by
  obtain rfl : Δ = ⟨w, Links.IntervalGerm.prefixLE_refl h1 w⟩ := Subtype.ext hΔ
  refine ⟨Links.IntervalGerm.isGarside h1 hl h0 h, fun x y c => ?_⟩
  obtain ⟨hx, hy, hd⟩ := ((Links.IntervalGerm.isGarside h1 hl h0 h).exists_gcd x y).choose_spec
  rw [Links.IntervalGerm.leftDvd_iff] at hx hy
  refine ⟨fun hc => ⟨Links.IntervalGerm.prefixLE_trans hl hc hx,
    Links.IntervalGerm.prefixLE_trans hl hc hy⟩, fun hc => ?_⟩
  exact (Links.IntervalGerm.leftDvd_iff h1 hl _ _ _).1
    (hd c ((Links.IntervalGerm.leftDvd_iff h1 hl _ _ _).2 hc.1)
      ((Links.IntervalGerm.leftDvd_iff h1 hl _ _ _).2 hc.2))

end Germ

end Published3.BalancedIntervalSanity
