/-
Tests of the universal property of the quantum coordinate ring of `SL(2)`.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.Published3.QuantumGroup.OqSL2Lift

/-!
# The universal property of `O_q(SL(2))`, tested

The map that belongs to a matrix has the prescribed values on the generators and is the only such
map.  The matrix of generators gives the identity, the identity matrix the counit, and the product
of two commuting copies of the matrix of generators the comultiplication.  Triangular matrices over
a noncommutative algebra give algebra maps, for `q = 1` so do the matrices of determinant one, and
for `q ≠ 1` a unipotent matrix gives none.
-/

namespace Published3.OqSL2Sanity

open QuantumGroup QuantumGroup.OqSL2

open scoped TensorProduct

variable {R : Type*} [CommRing R] {q : Rˣ} {B : Type*} [Ring B] [Algebra R B]

/-- The map that belongs to a matrix sends the generators to the entries of the matrix. -/
theorem lift_generators (M : {M : Matrix (Fin 2) (Fin 2) B //
      M 1 0 * M 0 0 = q • (M 0 0 * M 1 0) ∧ M 1 1 * M 0 1 = q • (M 0 1 * M 1 1) ∧
      M 0 1 * M 0 0 = q • (M 0 0 * M 0 1) ∧ M 1 1 * M 1 0 = q • (M 1 0 * M 1 1) ∧
      M 0 1 * M 1 0 = M 1 0 * M 0 1 ∧ M 0 0 * M 1 1 - q⁻¹ • (M 0 1 * M 1 0) = 1 ∧
      M 1 1 * M 0 0 - q • (M 1 0 * M 0 1) = 1}) :
    Published3.OqSL2.lift q M a = M.1 0 0 ∧ Published3.OqSL2.lift q M b = M.1 0 1 ∧
      Published3.OqSL2.lift q M c = M.1 1 0 ∧ Published3.OqSL2.lift q M d = M.1 1 1 := by
  have h := congrArg Subtype.val ((Published3.OqSL2.lift q).symm_apply_apply M)
  exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0,
    congrFun (congrFun h 1) 1⟩

/-- The matrix that belongs to an algebra map consists of the images of the generators. -/
theorem lift_symm_apply (f : OqSL2 R q →ₐ[R] B) :
    ((Published3.OqSL2.lift q).symm f).1 = !![f a, f b; f c, f d] := by
  obtain ⟨ha, hb, hc, hd⟩ := lift_generators ((Published3.OqSL2.lift q).symm f)
  rw [Equiv.apply_symm_apply] at ha hb hc hd
  rw [ha, hb, hc, hd]
  exact Matrix.eta_fin_two _

/-- Two algebra maps with the same values on the generators are equal. -/
theorem eq_of_generators {f g : OqSL2 R q →ₐ[R] B} (ha : f a = g a) (hb : f b = g b)
    (hc : f c = g c) (hd : f d = g d) : f = g :=
  (Published3.OqSL2.lift q).symm.injective <| Subtype.ext <| by
    rw [lift_symm_apply, lift_symm_apply, ha, hb, hc, hd]

/-- The matrix of generators over `O_q(SL(2))` itself gives the identity. -/
theorem exists_lift_eq_id :
    ∃ M, M.1 = !![a, b; c, d] ∧ Published3.OqSL2.lift q M = .id R (OqSL2 R q) :=
  ⟨_, lift_symm_apply (.id R _), Equiv.apply_symm_apply _ _⟩

/-- The identity matrix over the ground ring gives the counit. -/
theorem exists_lift_eq_counit :
    ∃ M, M.1 = 1 ∧ Published3.OqSL2.lift q M = Bialgebra.counitAlgHom R (OqSL2 R q) := by
  refine ⟨_, (lift_symm_apply _).trans ?_, Equiv.apply_symm_apply _ _⟩
  simp [coalgebra_counit, Matrix.one_fin_two]

/-- The product of two commuting copies of the matrix of generators gives the comultiplication. -/
theorem exists_lift_eq_comul :
    ∃ M, M.1 = !![a ⊗ₜ 1, b ⊗ₜ 1; c ⊗ₜ 1, d ⊗ₜ 1] * !![1 ⊗ₜ a, 1 ⊗ₜ b; 1 ⊗ₜ c, 1 ⊗ₜ d] ∧
      Published3.OqSL2.lift q M = Bialgebra.comulAlgHom R (OqSL2 R q) := by
  refine ⟨_, (lift_symm_apply _).trans ?_, Equiv.apply_symm_apply _ _⟩
  simp [coalgebra_comul]

/-- If `y u = q u y` for a unit `u` of the algebra, then the triangular matrix with rows `u y` and
`0 u⁻¹` gives an algebra map. -/
theorem exists_triangular (u : Bˣ) (y : B) (h : y * u = q • (u * y)) :
    ∃ f : OqSL2 R q →ₐ[R] B, f a = u ∧ f b = y ∧ f c = 0 ∧ f d = ↑u⁻¹ := by
  have h' : ↑u⁻¹ * y = ↑u⁻¹ * (y * u) * ↑u⁻¹ := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨_, lift_generators ⟨!![(u : B), y; 0, (u⁻¹ : Bˣ)], ?_⟩⟩
  simpa [h, smul_mul_assoc, mul_smul_comm] using h'

/-- For `q = 1` every matrix of determinant one over a commutative algebra gives an algebra map. -/
theorem exists_classical {C : Type*} [CommRing C] [Algebra R C]
    (M : Matrix.SpecialLinearGroup (Fin 2) C) :
    ∃ f : OqSL2 R 1 →ₐ[R] C, f a = M 0 0 ∧ f b = M 0 1 ∧ f c = M 1 0 ∧ f d = M 1 1 := by
  have h := M.det_coe
  rw [Matrix.det_fin_two] at h
  exact ⟨_, lift_generators ⟨M.1, by simp [mul_comm, h]⟩⟩

/-- Over a field with `q ≠ 1` no algebra map to the ground field sends the generators to the
entries of the unipotent matrix with rows `1 1` and `0 1`. -/
theorem not_exists_unipotent {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    ¬ ∃ f : OqSL2 K q →ₐ[K] K, f a = 1 ∧ f b = 1 ∧ f c = 0 ∧ f d = 1 := by
  rintro ⟨f, ha, hb, -, -⟩
  have h := ((Published3.OqSL2.lift q).symm f).2.2.2.1
  rw [lift_symm_apply] at h
  refine hq (Units.ext ?_)
  simpa [ha, hb, Units.smul_def, eq_comm] using h

end Published3.OqSL2Sanity
