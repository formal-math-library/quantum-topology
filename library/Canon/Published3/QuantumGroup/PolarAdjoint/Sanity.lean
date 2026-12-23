/-
Tests for the antiinvolution of the polarization.
-/
import Canon.Lemmas.Links3.QuantumGroup.PolarAdjoint
import Canon.Published3.QuantumCrystal.Polarization.Sanity
import Canon.Published3.QuantumGroup.PolarAdjoint

/-!
# Tests for the antiinvolution of the polarization

* It reverses products, it is an involution, and it has the stated values on the generators, which
  determine it.
* For the polarization of an integrable highest weight module it takes every element of the quantum
  group to its adjoint.
-/

namespace Published3.PolarAdjointSanity

open _root_.QuantumGroup QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- `φ` fixes `1`, reverses products and is an involution. -/
theorem polarAdjoint_antiinvolution : polarAdjoint k q R 1 = 1 ∧
    (∀ x y, polarAdjoint k q R (x * y) = polarAdjoint k q R y * polarAdjoint k q R x) ∧
    ∀ x, polarAdjoint k q R (polarAdjoint k q R x) = x :=
  ⟨PolarAdjoint.polarAdjoint_one, PolarAdjoint.polarAdjoint_mul,
    PolarAdjoint.polarAdjoint_polarAdjoint⟩

/-- `φ (F_i) = q_i E_i K̃_i`, `φ (E_i) = q_i F_i K̃_{-i}` and `φ (K_μ) = K_μ`. -/
theorem polarAdjoint_generators :
    (∀ i, polarAdjoint k q R (Uq.F k q R i) =
      ((q ^ C.d i : kˣ) : k) • (Uq.E k q R i * Uq.K k q R (R.root i))) ∧
    (∀ i, polarAdjoint k q R (Uq.E k q R i) =
      ((q ^ C.d i : kˣ) : k) • (Uq.F k q R i * Uq.K k q R (-R.root i))) ∧
    ∀ μ, polarAdjoint k q R (Uq.K k q R μ) = Uq.K k q R μ :=
  ⟨PolarAdjoint.polarAdjoint_F, PolarAdjoint.polarAdjoint_E, PolarAdjoint.polarAdjoint_K⟩

/-- `φ` is the only linear map that fixes `1`, reverses products and has these values. -/
theorem eq_polarAdjoint {f : Uq k q R →ₗ[k] Uq k q R} (h1 : f 1 = 1)
    (hmul : ∀ x y, f (x * y) = f y * f x)
    (hF : ∀ i, f (Uq.F k q R i) = ((q ^ C.d i : kˣ) : k) • (Uq.E k q R i * Uq.K k q R (R.root i)))
    (hE : ∀ i, f (Uq.E k q R i) = ((q ^ C.d i : kˣ) : k) • (Uq.F k q R i * Uq.K k q R (-R.root i)))
    (hK : ∀ μ, f (Uq.K k q R μ) = Uq.K k q R μ) : f = polarAdjoint k q R :=
  Uq.linearMap_ext_of_antihom h1 PolarAdjoint.polarAdjoint_one hmul PolarAdjoint.polarAdjoint_mul
    (fun i => (hE i).trans (PolarAdjoint.polarAdjoint_E i).symm)
    (fun i => (hF i).trans (PolarAdjoint.polarAdjoint_F i).symm)
    (fun μ => (hK μ).trans (PolarAdjoint.polarAdjoint_K μ).symm)

section Polarization

open QuantumCrystal

variable {P : Type*} [AddCommGroup P] {W : WeightLattice C P} {lam : P} {hlam : W.IsDominant lam}

/-- For the polarization `( , )` of an integrable highest weight module `φ (u)` is the adjoint of
`u`: `(u x, y) = (x, φ (u) y)`. -/
theorem polarization_smul_left {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum)
    (x y : IntegrableModule W lam hlam) :
    B (u • x) y = B x (polarAdjoint (RatFunc ℚ) (genericParameter ℚ) W.torusDatum u • y) := by
  have hq (i : I) : (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X ^ C.d i)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rfl
  induction u using Uq.induction_on generalizing x y with
  | algebraMap r =>
    have h1 : polarAdjoint (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (algebraMap _ _ r) =
        algebraMap _ _ r := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PolarAdjoint.polarAdjoint_one]
    rw [h1, algebraMap_smul, algebraMap_smul, map_smul, map_smul, LinearMap.smul_apply]
  | E i =>
    rw [PolarAdjoint.polarAdjoint_E', smul_assoc, mul_smul, hq]
    exact QuantumCrystalPolarizationSanity.E_smul_left h i x y
  | F i =>
    rw [PolarAdjoint.polarAdjoint_F', smul_assoc, mul_smul, hq]
    exact h.adjoint i x y
  | K μ =>
    rw [PolarAdjoint.polarAdjoint_K]
    exact QuantumCrystalPolarizationSanity.K_smul_left h μ x y
  | add u v hu hv => rw [add_smul, map_add, LinearMap.add_apply, hu, hv, map_add, add_smul, map_add]
  | mul u v hu hv => rw [mul_smul, hu, hv, PolarAdjoint.polarAdjoint_mul, mul_smul]

end Polarization

end Published3.PolarAdjointSanity
