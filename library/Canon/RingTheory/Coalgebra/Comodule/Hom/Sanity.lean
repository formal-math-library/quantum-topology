import Canon.RingTheory.Coalgebra.Comodule.Hom
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for maps of comodules

The comodule maps contain the identity and are closed under composition. The endomorphisms of the
regular comodule are the maps `(1 ⊗ φ) ∘ Δ` for the linear forms `φ`. Exchanging the two points
of `ℚ[ℤˣ]` is not one of them.
-/

namespace ComoduleHomSanity

open Coalgebra TensorProduct MonoidAlgebra

variable {R C L M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid L] [Module R L] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Property: the identity is a comodule map. -/
theorem id_mem_hom (P : LeftComodule R C M) : LinearMap.id ∈ P.hom P := by
  show P.coact ∘ₗ LinearMap.id = LinearMap.id.lTensor C ∘ₗ P.coact
  rw [LinearMap.lTensor_id, LinearMap.comp_id, LinearMap.id_comp]

/-- Property: comodule maps compose. -/
theorem comp_mem_hom {P : LeftComodule R C L} {Q : LeftComodule R C M} {S : LeftComodule R C N}
    {f : L →ₗ[R] M} {g : M →ₗ[R] N} (hf : f ∈ P.hom Q) (hg : g ∈ Q.hom S) :
    g ∘ₗ f ∈ P.hom S := by
  show S.coact ∘ₗ g ∘ₗ f = (g ∘ₗ f).lTensor C ∘ₗ P.coact
  have hf' : Q.coact ∘ₗ f = f.lTensor C ∘ₗ P.coact := hf
  have hg' : S.coact ∘ₗ g = g.lTensor C ∘ₗ Q.coact := hg
  rw [← LinearMap.comp_assoc, hg', LinearMap.comp_assoc, hf', LinearMap.lTensor_comp,
    LinearMap.comp_assoc]

/-- Property: a linear map of `C` to itself is an endomorphism of the regular comodule exactly
when it is `(1 ⊗ φ) ∘ Δ` for a linear form `φ`. -/
theorem mem_hom_self_iff (f : C →ₗ[R] C) :
    f ∈ (LeftComodule.self R C).hom (LeftComodule.self R C) ↔
      ∃ φ : C →ₗ[R] R, f = (TensorProduct.rid R C).toLinearMap ∘ₗ φ.lTensor C ∘ₗ comul := by
  show (comul (R := R) (A := C)) ∘ₗ f = f.lTensor C ∘ₗ comul ↔ _
  constructor
  · intro h
    refine ⟨counit ∘ₗ f, LinearMap.ext fun c => ?_⟩
    have h1 := congrArg (counit.lTensor C) (LinearMap.congr_fun h c)
    simp only [LinearMap.comp_apply, lTensor_counit_comul, ← LinearMap.lTensor_comp_apply] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← h1, TensorProduct.rid_tmul, one_smul]
  · rintro ⟨φ, rfl⟩
    ext c
    set T : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C :=
      ((TensorProduct.rid R C).toLinearMap ∘ₗ φ.lTensor C).lTensor C with hT
    have hleft : ∀ x : C ⊗[R] C, comul (TensorProduct.rid R C (φ.lTensor C x)) =
        T (TensorProduct.assoc R C C C (comul.rTensor C x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp_all
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
          LinearMap.rTensor_tmul]
        induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp_all [add_tmul, smul_add]
        | tmul u v => simp [hT, TensorProduct.tmul_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hleft]
    rw [coassoc_apply]
    simp only [hT, LinearMap.lTensor_comp, LinearMap.comp_apply]

/-- Example: the identity of the regular comodule of `ℚ[ℤˣ]` is an endomorphism. -/
theorem id_mem_hom_self :
    LinearMap.id ∈ (LeftComodule.self ℚ (MonoidAlgebra ℚ ℤˣ)).hom
      (LeftComodule.self ℚ (MonoidAlgebra ℚ ℤˣ)) :=
  id_mem_hom _

/-- Non-example: exchanging the two points of `ℚ[ℤˣ]` does not commute with the coproduct. -/
theorem mulLeft_not_mem_hom_self :
    LinearMap.mulLeft ℚ (single (-1 : ℤˣ) (1 : ℚ)) ∉
      (LeftComodule.self ℚ (MonoidAlgebra ℚ ℤˣ)).hom
        (LeftComodule.self ℚ (MonoidAlgebra ℚ ℤˣ)) := by
  intro h
  obtain ⟨φ, hφ⟩ := (mem_hom_self_iff _).1 h
  have h1 := LinearMap.congr_fun hφ (single (1 : ℤˣ) (1 : ℚ))
  simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    MonoidAlgebra.comul_single] at h1
  simp at h1
  have h2 := congrArg (fun x : MonoidAlgebra ℚ ℤˣ => x.coeff (-1)) h1
  simp at h2

end ComoduleHomSanity
