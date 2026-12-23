import Canon.TensorCat.FRS.InductionBimodule
import Canon.TensorCat.FRS.MoritaEquivalence
import Canon.TensorCat.FRS.SimpleBimodule
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.GaussSum
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularTensorCategory

/-!
# Torus partition functions of algebras in modular categories

For a special symmetric Frobenius algebra `A` in a modular category the dimensions of the spaces
of bimodule morphisms from `U_i ⊗^+ A ⊗^- U_j` to `A` form a modular invariant, and they depend
only on the Morita class of `A`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]

/-- Let `A` be a special symmetric Frobenius algebra in a modular category over `ℂ` and let
`Z_{ij}` be the dimension of the space of bimodule morphisms to `A` from `U_i ⊗ A ⊗ U_j`, with
left crossing `c_{A,U}` and right crossing `c_{V,A}`, as the first clause spells out.  Then the natural numbers `Z_{ij}` commute
with `s` and with the diagonal matrix of the twists, hence with `S = s / D` for every square root
`D` of the dimension and with `T = exp(-2πi c/24) diag θ`.  The entry at the unit is the dimension
of the bimodule endomorphisms of `A`, and it is `1` exactly when `A` is a simple bimodule.

Catalogue: qt-thm-w-torus-partition-function-of-the-frs-construction
First proved or stated (we believe): Böckenhauer, Evans, Kawahigashi (1999), On alpha-induction, chiral generators and modular invariants for subfactors [braided subfactors]; Fuchs, Runkel, Schweigert (2002), TFT construction of RCFT correlators I: Partition functions [modular tensor categories]. -/
theorem torusPartitionFunction_isModularInvariant [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModularTensorCategory ℂ θ) (A : C)
    [FrobeniusObj A] (hA : IsSpecialSymmetricFrobenius ℂ θ A) :
    let Z : Matrix (SimpleClass C) (SimpleClass C) ℂ := Matrix.of fun i j =>
      (inductionMultiplicity ℂ true false A i.out j.out : ℂ)
    (∀ U V : C,
      ((BimoduleStructure.self A).induce true false U V).actLeft =
          (α_ A (U ⊗ A) V).inv ≫ ((α_ A U A).inv ≫ (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫
            U ◁ μ[A]) ▷ V ∧
        ((BimoduleStructure.self A).induce true false U V).actRight =
          (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ V A).hom ≫ (α_ (U ⊗ A) A V).inv ≫
            ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V) ∧
    sMatrix ℂ θ * Z = Z * sMatrix ℂ θ ∧
    twistMatrix ℂ θ * Z = Z * twistMatrix ℂ θ ∧
    (∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
      (D⁻¹ • sMatrix ℂ θ) * Z = Z * (D⁻¹ • sMatrix ℂ θ)) ∧
    (∀ c : ℂ, Complex.exp (2 * Real.pi * Complex.I * c / 8) =
        gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ) →
      (Complex.exp (-(2 * Real.pi * Complex.I * c / 24)) • twistMatrix ℂ θ) * Z =
        Z * (Complex.exp (-(2 * Real.pi * Complex.I * c / 24)) • twistMatrix ℂ θ)) ∧
    ∀ i : SimpleClass C, Nonempty (i.out ≅ 𝟙_ C) →
      inductionMultiplicity ℂ true false A i.out i.out =
        Module.finrank ℂ
          ((BimoduleStructure.self A).homSubmodule ℂ (BimoduleStructure.self A)) ∧
      (inductionMultiplicity ℂ true false A i.out i.out = 1 ↔
        (BimoduleStructure.self A).IsSimple) :=
  sorry

/-- Morita equivalent special symmetric Frobenius algebras `A` and `B` in a modular category over
`ℂ` have the same matrix `Z_{ij} = dim Hom_{A|A}(U_i ⊗ A ⊗ U_j, A)`, for either choice of the
crossing of the algebra with `U_i` and either choice of the crossing with `U_j`; in particular for
the left crossing `c_{A,U}` with the right crossing `c_{A,V}⁻¹`, and for `c_{U,A}⁻¹` with
`c_{A,V}⁻¹`.

Catalogue: qt-thm-w-morita-invariance-of-the-frs-torus-partition-fun
First proved or stated (we believe): Fuchs, Runkel, Schweigert (2001), Conformal correlation functions, Frobenius algebras and triangulations [stated, argument sketched]; Fuchs, Runkel, Schweigert (2002), TFT construction of RCFT correlators I: Partition functions [stated again]. -/
theorem inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : IsModularTensorCategory ℂ θ) (A B : C) [FrobeniusObj A] [FrobeniusObj B]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) (hB : IsSpecialSymmetricFrobenius ℂ θ B)
    (h : IsBimoduleMoritaEquivalent A B) (s t : Bool) (i j : SimpleClass C) :
    inductionMultiplicity ℂ s t A i.out j.out = inductionMultiplicity ℂ s t B i.out j.out :=
  sorry

end TensorCat
