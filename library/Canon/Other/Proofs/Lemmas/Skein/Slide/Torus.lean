import Canon.Other.Proofs.Lemmas.Skein.Slide.Absorption
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The slide relations in the skein algebra of the punctured torus

The longitude, the meridian and `-A⁻³` times the A-smoothing of their product satisfy the two
relations of the slide, with `q = A⁻²`.
-/

noncomputable section

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The longitude `x₁`, the meridian `x₂` and the rescaled diagonal `-A⁻³ x₃` satisfy the
relations of the slide at `q = A⁻²`. -/
theorem slideRelations :
    Slide.Relations (A⁻¹ ^ 2) (puncturedClass A x₁) (puncturedClass A x₂)
      ((-(↑A⁻¹ : R) ^ 3) • puncturedClass A x₃) := by
  obtain ⟨h₁, -, h₃⟩ := commutator_relations (R := R) A
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  constructor
  · have h := congrArg (fun x => (↑A⁻¹ : R) • x) h₁
    simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, sub_eq_iff_eq_add] at h
    rw [h, inv_pow, inv_inv, Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]
    match_scalars <;> first
      | ring1
      | linear_combination
          -((↑A⁻¹ : R) * (A : R) ^ 2 * ((A : R) * ↑A⁻¹ + 1)) * hA
  · have h := congrArg (fun x => (A : R) • x) h₃
    simp only [smul_sub, smul_smul, Units.mul_inv, one_smul] at h
    have h' : puncturedClass A x₁ * puncturedClass A x₃ = ((A : R) * A) •
        (puncturedClass A x₃ * puncturedClass A x₁) -
          ((A : R) * ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) • puncturedClass A x₂ := by
      rw [← h]; abel
    rw [mul_smul_comm, smul_mul_assoc, h', inv_pow, inv_inv, Units.val_pow_eq_pow_val, ← inv_pow,
      Units.val_pow_eq_pow_val]
    match_scalars <;> first
      | ring1
      | linear_combination
          ((A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 + (A : R) * ↑A⁻¹ + 1 - (↑A⁻¹ : R) ^ 4) * hA

end Canon.Skein.Torus
