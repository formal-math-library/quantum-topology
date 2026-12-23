import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation
import Canon.RepresentationTheory.Soergel.Demazure
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe u v

open Module
open scoped TensorProduct

namespace MvPolynomial

variable (k : Type*) [CommRing k]

abbrev GeometricQuotient (n : ℕ) : Type _ :=
  MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {esymm (Fin (n + 1)) k 1}

noncomputable def geometricQuotientGrading (n : ℕ) (i : ℤ) :
    Submodule k (GeometricQuotient k n) :=
  (weightedHomogeneousSubmodule k (fun _ : Fin (n + 1) ↦ (2 : ℤ)) i).map
    (Ideal.Quotient.mkₐ k _).toLinearMap

instance geometricQuotientGrading.gradedMonoid (n : ℕ) :
    SetLike.GradedMonoid (geometricQuotientGrading k n) where
  one_mem := ⟨1, (WeightedHomogeneousSubmodule.gradedMonoid (R := k)
      (w := fun _ : Fin (n + 1) ↦ (2 : ℤ))).one_mem, map_one (Ideal.Quotient.mkₐ k _)⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, (WeightedHomogeneousSubmodule.gradedMonoid (R := k)
      (w := fun _ : Fin (n + 1) ↦ (2 : ℤ))).mul_mem hp hq, map_mul (Ideal.Quotient.mkₐ k _) _ _⟩

noncomputable instance geometricQuotientGrading.gradedAlgebra (n : ℕ) :
    GradedAlgebra (geometricQuotientGrading k n) :=
  letI := weightedGradedAlgebra k fun _ : Fin (n + 1) ↦ (2 : ℤ)
  let f : MvPolynomial (Fin (n + 1)) k →ₐ[k] DirectSum ℤ (geometricQuotientGrading k n ·) :=
    (DirectSum.toAlgebra k _ (fun i ↦ DirectSum.lof k ℤ (geometricQuotientGrading k n ·) i ∘ₗ
        LinearMap.codRestrict (geometricQuotientGrading k n i) ((Ideal.Quotient.mkₐ k _).toLinearMap
          ∘ₗ (weightedHomogeneousSubmodule k (fun _ : Fin (n + 1) ↦ (2 : ℤ)) i).subtype)
          fun p ↦ ⟨p, p.2, rfl⟩)
      rfl fun a b ↦ by
        simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
        congr 1).comp (DirectSum.decomposeAlgEquiv _).toAlgHom
  have hf {i : ℤ} {p : MvPolynomial (Fin (n + 1)) k}
      (hp : p ∈ weightedHomogeneousSubmodule k (fun _ : Fin (n + 1) ↦ (2 : ℤ)) i) :
      f p =
        DirectSum.of (geometricQuotientGrading k n ·) i ⟨Ideal.Quotient.mk _ p, p, hp, rfl⟩ := by
    erw [AlgHom.comp_apply, DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem _ hp,
      DirectSum.toAlgebra_apply, DirectSum.toSemiring_of]
    rfl
  have he (j : ℕ) : esymm (Fin (n + 1)) k j ∈
      weightedHomogeneousSubmodule k (fun _ : Fin (n + 1) ↦ (2 : ℤ)) (2 * j) :=
    IsWeightedHomogeneous.sum _ _ _ fun t ht ↦ by
      have h := IsWeightedHomogeneous.prod t X _ fun i _ ↦ isWeightedHomogeneous_X k
        (fun _ : Fin (n + 1) ↦ (2 : ℤ)) i
      rwa [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul, mul_comm] at h
  GradedAlgebra.ofAlgHom _
    (Ideal.Quotient.liftₐ _ f fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hf (he _)]
      exact mul_eq_zero_of_right _ (DFinsupp.single_eq_zero.2
        (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)))))
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun j ↦
      (congrArg (DirectSum.coeAlgHom _) (hf (isWeightedHomogeneous_X k _ j))).trans
        (DirectSum.coeAlgHom_of _ _ _)))
    (by
      rintro i ⟨_, p, hp, rfl⟩
      exact hf hp)

structure IsFiniteBigradedAlgebra {Λ : Type*} [Finite Λ] (deg : Λ → ℤ) (Y : Type*)
    [AddCommMonoid Y] [DecidableEq Y] (A : Type*) [Ring A] [Algebra (MvPolynomial Λ k) A]
    (𝒜 : Y × ℤ → AddSubgroup A) [GradedRing 𝒜] : Prop where
  deg_pos : ∀ α, 0 < deg α
  algebraMap_mem : ∀ (i : ℤ) (p : MvPolynomial Λ k), p ∈ weightedHomogeneousSubmodule k deg i →
    algebraMap (MvPolynomial Λ k) A p ∈ 𝒜 (0, i)
  finite : Module.Finite (MvPolynomial Λ k) A

end MvPolynomial

namespace GradedModule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

noncomputable def gradedDim (𝒱 : ℤ → Submodule k V) : LaurentPolynomial ℤ :=
  ∑ᶠ i, finrank k (𝒱 i) • LaurentPolynomial.T (-i)

variable {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M]

noncomputable def gradedRank (𝒜 : ℤ → Submodule k A) (ℳ : ℤ → Submodule k M) :
    LaurentPolynomial ℤ :=
  gradedDim fun i ↦ (ℳ i).map
    ((Ideal.span (⋃ j > 0, (𝒜 j : Set A)) • (⊤ : Submodule A M)).mkQ.restrictScalars k)

end GradedModule

namespace GradedBimodule

section BimodModule

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]

abbrev bimodModule (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) : Module k B :=
  Module.restrictScalars k (R ⊗[k] Rᵐᵒᵖ) B

attribute [scoped instance] GradedBimodule.bimodModule

theorem bimod_isScalarTower (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) :
    IsScalarTower k (R ⊗[k] Rᵐᵒᵖ) B :=
  IsScalarTower.restrictScalars k (R ⊗[k] Rᵐᵒᵖ) B

attribute [scoped instance] GradedBimodule.bimod_isScalarTower

end BimodModule

end GradedBimodule
