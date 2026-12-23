import Canon.Published2.QuantumTorus.Commutation
import Canon.Skein.BalancedChekhovFock
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi

/-!
# Tests of the bicharacters of a quantum torus

* The products: `e a * e b` is `cocycle • e (a + b)` and `commutationFactor • (e b * e a)`, and both
  scalars are determined by these equations.
* Properties: multiplicative in each variable, the condition of a two-cocycle, the commutation
  factor is the cocycle divided by the cocycle in the opposite order.
* Values: in the quantum torus of rank two with `l = e (1, 0)` and `m = e (0, 1)` they are `A` and
  `A ^ 2`; for two balanced monomials of the ideal triangle with the parameter `w` they are `w⁻¹`
  and `w ^ (-2)`.
* What fails: the cocycle is not symmetric.
-/

namespace Published2.QuantumTorus.CommutationSanity

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)

/-! ### The products of basis elements -/

/-- The product of two basis elements is the cocycle times the basis element of the sum. -/
theorem e_mul_e_eq (a b : Λ) :
    e (R := R) q ω a * e q ω b = (cocycle q ω a b : R) • e q ω (a + b) :=
  e_mul_e a b

/-- The scalar in the product of two basis elements is the cocycle. -/
theorem eq_cocycle (a b : Λ) (c : R) (h : e (R := R) q ω a * e q ω b = c • e q ω (a + b)) :
    c = cocycle q ω a b :=
  smul_e_injective (a + b) (h.symm.trans (e_mul_e_eq q ω a b))

/-- Two basis elements commute up to the commutation factor. -/
theorem e_mul_e_swap (a b : Λ) :
    e (R := R) q ω a * e q ω b = (commutationFactor q ω a b : R) • (e q ω b * e q ω a) :=
  e_mul_e_comm a b

/-- The scalar by which two basis elements commute is the commutation factor. -/
theorem eq_commutationFactor (a b : Λ) (c : R)
    (h : e (R := R) q ω a * e q ω b = c • (e q ω b * e q ω a)) :
    c = commutationFactor q ω a b := by
  have h1 : (c * (cocycle q ω b a : R)) • e (R := R) q ω (b + a) =
      ((commutationFactor q ω a b : R) * (cocycle q ω b a : R)) • e q ω (b + a) := by
    rw [mul_smul, mul_smul, ← e_mul_e_eq, ← h, ← e_mul_e_swap]
  exact (cocycle q ω b a).isUnit.mul_right_cancel (smul_e_injective (b + a) h1)

/-! ### Properties -/

/-- The cocycle is multiplicative in the first variable. -/
theorem cocycle_add_left (a b c : Λ) :
    cocycle q ω (a + b) c = cocycle q ω a c * cocycle q ω b c := by
  rw [cocycle, map_add, AddMonoidHom.add_apply, zpow_add, cocycle, cocycle]

/-- The cocycle is multiplicative in the second variable. -/
theorem cocycle_add_right (a b c : Λ) :
    cocycle q ω a (b + c) = cocycle q ω a b * cocycle q ω a c := by
  rw [cocycle, map_add, zpow_add, cocycle, cocycle]

/-- The cocycle satisfies the condition of a two-cocycle, which makes the product associative. -/
theorem cocycle_isCocycle (a b c : Λ) :
    cocycle q ω a b * cocycle q ω (a + b) c = cocycle q ω b c * cocycle q ω a (b + c) := by
  rw [cocycle_add_left, cocycle_add_right, mul_comm (cocycle q ω a c), mul_left_comm]

/-- The commutation factor is the cocycle divided by the cocycle in the opposite order. -/
theorem commutationFactor_eq_div (a b : Λ) :
    commutationFactor q ω a b = cocycle q ω a b / cocycle q ω b a :=
  zpow_sub q _ _

/-- The commutation factors of a pair and of the opposite pair are inverse to each other. -/
theorem commutationFactor_swap (a b : Λ) :
    commutationFactor q ω b a = (commutationFactor q ω a b)⁻¹ := by
  rw [commutationFactor_eq_div, commutationFactor_eq_div, inv_div]

/-- For a skew-symmetric form the commutation factor is the square of the cocycle. -/
theorem commutationFactor_eq_sq (hω : ∀ a b, ω b a = -ω a b) (a b : Λ) :
    commutationFactor q ω a b = cocycle q ω a b ^ 2 := by
  rw [commutationFactor_eq_div, cocycle, cocycle, hω a b, zpow_neg, div_inv_eq_mul, sq]

/-! ### The quantum torus of rank two -/

/-- In the quantum torus with the generators `l = e (1, 0)` and `m = e (0, 1)` the cocycle of `l`
and `m` is `A`. -/
theorem cocycle_l_m (A : Rˣ) : cocycle A detForm (1, 0) (0, 1) = A := by
  rw [cocycle, show detForm (1, 0) (0, 1) = 1 from rfl, zpow_one]

/-- In the quantum torus with the generators `l = e (1, 0)` and `m = e (0, 1)` the commutation
factor of `l` and `m` is `A ^ 2`: this is the relation `l * m = A ^ 2 • (m * l)`. -/
theorem commutationFactor_l_m (A : Rˣ) : commutationFactor A detForm (1, 0) (0, 1) = A ^ 2 := by
  rw [commutationFactor, show detForm (1, 0) (0, 1) - detForm (0, 1) (1, 0) = 2 from rfl]
  exact zpow_natCast A 2

/-- The cocycle is not symmetric: for the rational parameter `2` its values at `(l, m)` and at
`(m, l)` differ. -/
theorem cocycle_not_symmetric (A : ℚˣ) (hA : (A : ℚ) = 2) :
    cocycle A detForm (1, 0) (0, 1) ≠ cocycle A detForm (0, 1) (1, 0) := by
  intro h
  rw [cocycle_l_m, cocycle, show detForm (0, 1) (1, 0) = -1 from rfl] at h
  have h1 := congrArg (Units.val) h
  rw [zpow_neg_one, Units.val_inv_eq_inv_val, hA] at h1
  norm_num at h1

/-! ### Balanced monomials -/

/-- The ideal triangle: one triangle whose three sides are three different edges. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The balanced weight of the ideal triangle with the value `1` at the sides other than `i`. -/
def corner (i : Fin 3) : Surface.balancedExponents triangle :=
  ⟨fun j => if j = i then 0 else 1, fun _ => by fin_cases i <;> exact ⟨1, rfl⟩⟩

/-- For the balanced monomials `Z₀ Z₁` and `Z₁ Z₂` of the ideal triangle, with the sides listed
counterclockwise, the scalars are `w ^ (-1)` and `w ^ (-2)`. -/
theorem balanced_triangle (w : Rˣ) :
    cocycle w (weilPeterssonForm triangle) (corner 2) (corner 0) = w⁻¹ ∧
      commutationFactor w (weilPeterssonForm triangle) (corner 2) (corner 0) = (w ^ 2)⁻¹ := by
  have h1 : weilPeterssonForm triangle (corner 2) (corner 0) = -1 := by decide
  have h2 : weilPeterssonForm triangle (corner 0) (corner 2) = 1 := by decide
  refine ⟨by rw [cocycle, h1, zpow_neg_one], ?_⟩
  rw [commutationFactor, h1, h2, show (-1 - 1 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]

end Published2.QuantumTorus.CommutationSanity
