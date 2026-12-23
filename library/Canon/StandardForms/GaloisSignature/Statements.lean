import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.NumberTheory.TotallyPositive
import Canon.StandardForms.GaloisSignature
import Canon.TensorCat.DimensionSignature
import Canon.TensorCat.SuperWittGroup
import Canon.TensorCat.WittGroup
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Signatures as characters of the Witt groups over `Vec` and `sVec`: statement

The signature of the square root of the global dimension, multiplied by that of the symmetric
category, is a homomorphism on the Witt group over vector spaces and on the Witt group over
super vector spaces.
-/

universe u u₃

namespace StandardForms.GaloisSignature

open CategoryTheory MonoidalCategory TensorCat

/-- **Signatures are characters of `W(E)` for `E = Vec, sVec`.**  Let `σ` be an automorphism of
the algebraic numbers.  The dimension of a fusion category is totally positive and
`ε'_σ = σ(√dim) / √(σ dim)`.  In `W(E)` every element is a class, classes are equal exactly
for Witt equivalent categories, `[E] = 1` and inverses come from reversed braidings.  There
`[C] ↦ ε'_σ(C) ε'_σ(E)` is well defined and is a homomorphism to `ℤˣ`; so
`ε'_σ(C ⊠_E D) ε'_σ(E) = ε'_σ(C) ε'_σ(D)` and `ε'_σ(Z(A, E)) = ε'_σ(E)`.
Duals exist in `sVec` and in every centre `Z(A)`, and the rest holds for any choice of them.

Convention: over `Vec` every fusion category is one over `E` in one way, with `⊠_E = ⊠`, `Z(A, E) = Z(A)`, and non-degeneracy a trivial Müger centre. Morphisms form types in the universe of `ℂ` and the objects of the classified categories in the next one; the duals of `sVec` are any choice.

Catalogue: qt-thm-w-std-galois-signatures-of-braided-fusion-categories-a -/
theorem dimensionSignature_monoidHom_vec_and_superVec
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    Nonempty (RightRigidCategory (SuperVec ℂ).1) ∧
    (∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [MonoidalPreadditive A] [MonoidalLinear ℂ A], IsFusion ℂ A →
        Nonempty (RightRigidCategory (DrinfeldCenter A))) ∧
    ∀ [RightRigidCategory (SuperVec ℂ).1],
    (∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [RightRigidCategory A], IsFusion ℂ A →
        IsTotallyPositiveB (globalDim ℂ A) ∧
        ∃ (hdim : globalDim ℂ A ∈ algebraicClosure ℚ ℂ)
          (hroot : ((Real.sqrt (globalDim ℂ A).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ),
          ((dimensionSignature σ A : ℤ) : ℂ) =
            ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ) /
              (Real.sqrt ((σ ⟨_, hdim⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ)) ∧
    (∀ x : WittGroup.{0, 0} ℂ, ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : Linear ℂ C) (_ : MonoidalCategory C) (_ : BraidedCategory C) (hC : IsFusion ℂ C)
      (h : HasTrivialMugerCenter C), wittClass ℂ C hC h = x) ∧
    (∀ y : SuperWittGroup.{0, 0} ℂ, ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D)
      (_ : Linear ℂ D) (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion ℂ D)
      (e : (SuperVec ℂ).1 ⥤ D) (_ : e.Braided) (h : IsBraidedFusionOver ℂ e),
      haveI := h.additive; haveI := h.linear; haveI := h.full; haveI := h.faithful
      superWittClass ℂ e h.essImage_eq = y) ∧
    (∃ h h', wittClass ℂ (FGModuleCat.{0} ℂ) h h' = 1) ∧
    (∃ h : IsBraidedFusionOver ℂ (𝟭 (SuperVec ℂ).1),
      haveI := h.isFusion
      superWittClass ℂ (𝟭 (SuperVec ℂ).1) h.essImage_eq = 1) ∧
    (∃ (ε : WittGroup.{0, 0} ℂ →* ℤˣ) (εs : SuperWittGroup.{0, 0} ℂ →* ℤˣ),
      ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C] [RightRigidCategory C] [hC : IsFusion ℂ C]
        (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
        [BraidedCategory D] [RightRigidCategory D] [hD : IsFusion ℂ D],
        (∀ (hc : HasTrivialMugerCenter C) (hd : HasTrivialMugerCenter D),
          ε (wittClass ℂ C hC hc) =
            dimensionSignature σ C * dimensionSignature σ (FGModuleCat.{0} ℂ) ∧
          (wittClass ℂ C hC hc = wittClass ℂ D hD hd ↔ IsWittEquivalent ℂ C D) ∧
          (IsWittEquivalent ℂ C D → dimensionSignature σ C = dimensionSignature σ D) ∧
          (∃ x, x = (wittClass ℂ C hC hc)⁻¹ ∧
            (letI := reverseBraidedCategory C; ∃ h, wittClass ℂ C hC h = x)) ∧
          ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
            [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P] [RightRigidCategory P]
            (T : C × D ⥤ P) [T.Monoidal], IsDeligneProduct ℂ T → IsProdBraided T →
              dimensionSignature σ P * dimensionSignature σ (FGModuleCat.{0} ℂ) =
                dimensionSignature σ C * dimensionSignature σ D) ∧
        ∀ (e : (SuperVec ℂ).1 ⥤ C) [e.Braided] (he : IsBraidedFusionOver ℂ e)
          (f : (SuperVec ℂ).1 ⥤ D) [f.Braided] (hf : IsBraidedFusionOver ℂ f),
          haveI := he.additive; haveI := he.linear; haveI := he.full; haveI := he.faithful
          haveI := hf.additive; haveI := hf.linear; haveI := hf.full; haveI := hf.faithful
          εs (superWittClass ℂ e he.essImage_eq) =
            dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 ∧
          (superWittClass ℂ e he.essImage_eq = superWittClass ℂ f hf.essImage_eq ↔
            IsSuperWittEquivalent ℂ e f) ∧
          (IsSuperWittEquivalent ℂ e f → dimensionSignature σ C = dimensionSignature σ D) ∧
          (∃ x, x = (superWittClass ℂ e he.essImage_eq)⁻¹ ∧
            (letI := reverseBraidedCategory C
             ∃ (_ : e.Braided) (h : _), superWittClass ℂ e h = x)) ∧
          ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
            [BraidedCategory P] [RightRigidCategory P], IsSuperTensorProduct ℂ e f P →
              dimensionSignature σ P * dimensionSignature σ (SuperVec ℂ).1 =
                dimensionSignature σ C * dimensionSignature σ D) ∧
    ∀ (A : Type u) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory (DrinfeldCenter A)],
      IsFusion ℂ A →
        dimensionSignature σ (DrinfeldCenter A) = dimensionSignature σ (FGModuleCat.{0} ℂ) ∧
        ∀ (s : (SuperVec ℂ).1 ⥤ DrinfeldCenter A) [s.Braided], IsFusionOver ℂ s →
          dimensionSignature σ (relativeCentre s).FullSubcategory =
            dimensionSignature σ (SuperVec ℂ).1 :=
  sorry

end StandardForms.GaloisSignature
