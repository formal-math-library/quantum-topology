/-
Tests of the Coxeter matrices of rank three.
-/
import Canon.Published3.Coxeter.TriangleMatrix
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Coxeter matrix of a triangle, tested

* The reflections in the sides of a triangle of the plane with the angles `π / n`, `π / p` and
  `π / q` satisfy the relations of the Coxeter matrix `[n, p, q]`.
* The symmetry groups of the tetrahedron, the cube and the dodecahedron: the Coxeter matrices of the
  types `A₃`, `B₃` and `H₃` are `[3, 2, 3]`, `[3, 2, 4]` and `[3, 2, 5]`.
-/

namespace Published3.TriangleMatrixSanity

open Complex ComplexConjugate
open scoped Real

/-- If the composite of two maps of the plane is a rotation whose angle is a multiple of `2π / m`,
then its `m`-th power is the identity. -/
theorem rotation_pow (f g : Function.End ℂ) (c w : ℂ) (hf : ∀ z, f (g z) = c + w * (z - c)) (m : ℕ)
    (hw : w ^ m = 1) : (f * g) ^ m = 1 := by
  have h : ∀ (m : ℕ) (z : ℂ), ((f * g) ^ m) z = c + w ^ m * (z - c) := by
    intro m
    induction m with
    | zero =>
      intro z
      rw [pow_zero, pow_zero, one_mul, add_sub_cancel]
      rfl
    | succ m ih =>
      intro z
      rw [pow_succ]
      change ((f * g) ^ m) (f (g z)) = _
      rw [ih, hf]
      ring
  funext z
  rw [h m z, hw, one_mul, add_sub_cancel]
  rfl

/-- The triangle with a side from `0` to `1` and the angles `π / n` at `0`, `π / p` at `1` and
`π / q` at the third vertex: the reflections in the side from `0` to `1`, in the second side at `0`
and in the second side at `1` satisfy the relations of the Coxeter matrix. -/
theorem isLiftable_reflections (n p q : ℕ) (hn : n ≠ 1) (hp : p ≠ 1) (hq : q ≠ 1) (hn' : n ≠ 0)
    (hp' : p ≠ 0) (hq' : q ≠ 0) (h : (n : ℂ)⁻¹ + (p : ℂ)⁻¹ + (q : ℂ)⁻¹ = 1) :
    (triangleCoxeterMatrix n p q hn hp hq).IsLiftable (G := Function.End ℂ)
      ![fun z => conj z, fun z => exp (2 * π * I / n) * conj z,
        fun z => 1 + exp (-(2 * π * I / p)) * conj (z - 1)] := by
  have habc : exp (2 * π * I / n) * exp (2 * π * I / p) * exp (2 * π * I / q) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_two_pi_mul_I]
    congr 1
    linear_combination (2 * π * I) * h
  have ha := isPrimitiveRoot_exp n hn'
  have hb := isPrimitiveRoot_exp p hp'
  have hc := isPrimitiveRoot_exp q hq'
  rw [exp_neg]
  generalize exp (2 * π * I / n) = a at *
  generalize exp (2 * π * I / p) = b at *
  generalize exp (2 * π * I / q) = c at *
  have ha' : conj a = a⁻¹ := (inv_eq_conj (ha.norm'_eq_one hn')).symm
  have hb' : conj b = b⁻¹ := (inv_eq_conj (hb.norm'_eq_one hp')).symm
  have ha0 : a ≠ 0 := ha.ne_zero hn'
  have hb0 : b ≠ 0 := hb.ne_zero hp'
  have hc0 : c ≠ 0 := hc.ne_zero hq'
  have hc1 : a * b ≠ 1 := fun h => hc.ne_one (by omega) (by simpa [h] using habc)
  have hab : (a * b) ^ q = 1 := by
    rw [eq_inv_of_mul_eq_one_left habc, inv_pow, hc.pow_eq_one, inv_one]
  obtain ⟨d, hd⟩ : ∃ d, d = a + a * b * (d - 1) :=
    ⟨a * (1 - b) / (1 - a * b), by field_simp [sub_ne_zero.2 hc1.symm]; ring⟩
  have hs : ∀ z : ℂ, conj (conj z) = 0 + 1 * (z - 0) := by simp
  have hsr : ∀ z, conj (a * conj z) = 0 + a⁻¹ * (z - 0) := by simp [ha']
  have hst : ∀ z, conj (1 + b⁻¹ * conj (z - 1)) = 1 + b * (z - 1) := by simp [hb']
  have hrs : ∀ z, a * conj (conj z) = 0 + a * (z - 0) := by simp
  have hr : ∀ z, a * conj (a * conj z) = 0 + 1 * (z - 0) := by simp [ha', ha0]
  have hrt : ∀ z, a * conj (1 + b⁻¹ * conj (z - 1)) = d + a * b * (z - d) := fun z => by
    rw [hst]
    linear_combination -hd
  have hts : ∀ z, 1 + b⁻¹ * conj (conj z - 1) = 1 + b⁻¹ * (z - 1) := by simp
  have htr : ∀ z, 1 + b⁻¹ * conj (a * conj z - 1) = d + (a * b)⁻¹ * (z - d) := fun z => by
    rw [map_sub, hsr, map_one]
    field_simp
    linear_combination hd
  have ht : ∀ z, 1 + b⁻¹ * conj (1 + b⁻¹ * conj (z - 1) - 1) = 0 + 1 * (z - 0) := by
    simp [hb', hb0]
  intro i j
  fin_cases i <;> fin_cases j
  · exact rotation_pow _ _ 0 1 hs 1 (one_pow 1)
  · exact rotation_pow _ _ 0 a⁻¹ hsr n (by rw [inv_pow, ha.pow_eq_one, inv_one])
  · exact rotation_pow _ _ 1 b hst p hb.pow_eq_one
  · exact rotation_pow _ _ 0 a hrs n ha.pow_eq_one
  · exact rotation_pow _ _ 0 1 hr 1 (one_pow 1)
  · exact rotation_pow _ _ d (a * b) hrt q hab
  · exact rotation_pow _ _ 1 b⁻¹ hts p (by rw [inv_pow, hb.pow_eq_one, inv_one])
  · exact rotation_pow _ _ d (a * b)⁻¹ htr q (by rw [inv_pow, hab, inv_one])
  · exact rotation_pow _ _ 0 1 ht 1 (one_pow 1)

/-- The Coxeter matrix of type `A₃`. -/
theorem triangleCoxeterMatrix_A (h2 : 2 ≠ 1) (h3 : 3 ≠ 1) :
    triangleCoxeterMatrix 3 2 3 h3 h2 h3 = CoxeterMatrix.A 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Coxeter matrix of type `B₃`. -/
theorem triangleCoxeterMatrix_B (h2 : 2 ≠ 1) (h3 : 3 ≠ 1) (h4 : 4 ≠ 1) :
    triangleCoxeterMatrix 3 2 4 h3 h2 h4 = CoxeterMatrix.B 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Coxeter matrix of type `H₃`. -/
theorem triangleCoxeterMatrix_H (h2 : 2 ≠ 1) (h3 : 3 ≠ 1) (h5 : 5 ≠ 1) :
    triangleCoxeterMatrix 3 2 5 h3 h2 h5 = CoxeterMatrix.H₃ := rfl

end Published3.TriangleMatrixSanity
