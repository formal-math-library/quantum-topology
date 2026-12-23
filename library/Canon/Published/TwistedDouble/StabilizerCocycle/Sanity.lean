/-
Tests for the 2-cocycles of the centralizers of a group with a 3-cocycle.
-/
import Canon.Lemmas.FurtherTheory.TwistedDoubleTheta
import Canon.Published.TwistedDouble.InflatedCocycle
import Canon.Published.TwistedDouble.StabilizerCocycle
import Mathlib

/-!
# Tests for the 2-cocycles of centralizers

* `α_g` is a 2-cocycle of the centralizer of `g`, symmetric at `g`. It is the scalar `θ_g` of the product
  of the twisted quantum double.
* For the group of order two with its nontrivial 3-cocycle `α_g` takes the value `-1`.
* For the standard 3-cocycle `κ` of a cyclic group `α_g (x, y) = κ (x, y, g)`.
* A value on a function that is not symmetric in its arguments.
-/

namespace Published.TwistedDouble

namespace StabilizerCocycleSanity

open FurtherTheory.TwistedDouble groupCohomology Multiplicative TwistedQuantumDouble

theorem mul_eq {G : Type*} [Group G] {g : G} (x : Subgroup.centralizer {g}) : (x : G) * g = g * x :=
  Subgroup.mem_centralizer_singleton_iff.1 x.2

/-- Property. `α_g` is the scalar `θ_g` of the product of the twisted quantum double, at elements of the
centralizer of `g`. -/
theorem theta_eq {k G : Type*} [Field k] [Group G] (ω : G × G × G → kˣ) {g : G}
    (x y : Subgroup.centralizer {g}) : theta ω g x y = stabilizerCocycle ω g x y := by
  rw [theta_centralizer (mul_eq x) (mul_eq y), stabilizerCocycle, mul_right_comm]

/-- Property. For a normalized 3-cocycle `ω` the function `α_g` is a 2-cocycle of the centralizer. -/
theorem stabilizerCocycle_cocycle {k G : Type*} [Field k] [Group G] {ω : G × G × G → kˣ}
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) {g : G}
    (x y z : Subgroup.centralizer {g}) :
    stabilizerCocycle ω g x y * stabilizerCocycle ω g (x * y) z =
      stabilizerCocycle ω g x (y * z) * stabilizerCocycle ω g y z := by
  have h := theta_assoc hω g x y z
  rw [mul_assoc (x : G)⁻¹, ← mul_eq x, inv_mul_cancel_left, mul_comm (theta ω g y z)] at h
  simpa only [← theta_eq, Subgroup.coe_mul] using h

/-- Property. The two values of `α_g` at `g` and another element agree: `g` acts by an operator that
commutes with the others. -/
theorem stabilizerCocycle_comm {G M : Type*} [Group G] [CommGroup M] (ω : G × G × G → M) {g : G}
    (x : Subgroup.centralizer {g}) :
    stabilizerCocycle ω g x ⟨g, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ =
      stabilizerCocycle ω g ⟨g, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ x := by
  simp [stabilizerCocycle]

/-- Value. For the standard 3-cocycle `κ` of a cyclic group `α_g (x, y) = κ (x, y, g)`. -/
theorem stabilizerCocycle_cyclic (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n))
    (x y : Subgroup.centralizer {g}) :
    stabilizerCocycle (fun t => (cyclicCocycle n).1 t.1 t.2.1 t.2.2) g x y =
      (cyclicCocycle n).1 x y g := by
  have h : (cyclicCocycle n).1 g x y = (cyclicCocycle n).1 x g y := by
    ext
    change Complex.exp _ = Complex.exp _
    congr 2
    rw [add_comm g.toAdd, add_comm (g.toAdd.val : ℂ)]
  rw [stabilizerCocycle, h, mul_inv_cancel, one_mul]

/-- The nontrivial 3-cocycle of the group of order two, with the value `-1` at the generators. -/
def orderTwo (t : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : ℤˣ :=
  if t = (ofAdd 1, ofAdd 1, ofAdd 1) then -1 else 1

/-- Value. On the group of order two `α_g (g, g) = -1` for the generator `g`. -/
theorem stabilizerCocycle_orderTwo :
    stabilizerCocycle orderTwo (ofAdd 1) ⟨ofAdd 1, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
      ⟨ofAdd 1, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ = -1 := by
  decide

/-- The function `(a, b, c) ↦ a + 10 b + 100 c` on triples of residues modulo five, which is not a
cocycle. -/
def digits (t : Multiplicative (ZMod 5) × Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) :
    Multiplicative ℤ :=
  ofAdd (t.1.toAdd.val + 10 * t.2.1.toAdd.val + 100 * t.2.2.toAdd.val : ℤ)

/-- Value. `α_1 (2, 3) = 321 - 312 + 132` for this function. -/
theorem stabilizerCocycle_digits :
    stabilizerCocycle digits (ofAdd 1)
      ⟨ofAdd 2, Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)⟩
      ⟨ofAdd 3, Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)⟩ = ofAdd 141 := by
  decide

end StabilizerCocycleSanity

end Published.TwistedDouble
