import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.DualColour
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Morphisms of integral representations

The morphisms between two integral representations form a finite module over
`ℤ[T;T⁻¹]`, the endomorphisms of the unit are the scalars, and the combinations of meridians that
project pairs of colours on their invariants are combinations of loops in the sense of the skein
theory.

## Main statements

* `Canon.RepQFd.finite_hom`
* `Canon.RepQFd.scalar_bijective`
* `Canon.RepQFd.ColourFamily.exists_loopEndomorphisms`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.RepQFd

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {d : ℕ}

/-- A morphism as a linear map, linearly in the morphism. -/
def homToLinearMap (V W : RepQFd R d) :
    (V ⟶ W) →ₗ[ℤ[T;T⁻¹]] V.obj.space →ₗ[ℤ[T;T⁻¹]] W.obj.space where
  toFun f := f.hom.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Morphisms with the same linear map are equal. -/
theorem homToLinearMap_injective (V W : RepQFd R d) : Function.Injective (homToLinearMap V W) :=
  fun _ _ h => InducedCategory.hom_ext (WeightRepresentation.hom_ext h)

/-- The morphisms between two integral representations form a finite module. -/
theorem finite_hom (V W : RepQFd R d) : Module.Finite ℤ[T;T⁻¹] (V ⟶ W) := by
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  exact Module.Finite.of_injective _ (homToLinearMap_injective V W)

/-- The endomorphisms of the unit are the scalars. -/
theorem scalar_bijective :
    Function.Bijective fun c : ℤ[T;T⁻¹] => c • 𝟙 (𝟙_ (RepQFd R d)) := by
  constructor
  · intro a b h
    have := congrArg (fun g : 𝟙_ (RepQFd R d) ⟶ 𝟙_ (RepQFd R d) =>
      g.hom.toLinearMap (1 : ℤ[T;T⁻¹])) h
    change a * 1 = b * 1 at this
    simpa using this
  · intro f
    refine ⟨f.hom.toLinearMap (1 : ℤ[T;T⁻¹]), ?_⟩
    refine InducedCategory.hom_ext (WeightRepresentation.hom_ext (LinearMap.ext_ring ?_))
    exact mul_one (M := ℤ[T;T⁻¹]) _

section Loops

variable [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

variable [Module.Free ℤ X] [Module.Finite ℤ X] {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} (F : ColourFamily R d)

/-- A combination of loops of linearly bounded level projects pairs of colours on their
invariants, in the terms of the skein theory. -/
theorem ColourFamily.exists_loopEndomorphisms (hR : R.IsReductive) (hb : R.IsBraidingForm d b)
    (hbn : Function.Injective b) (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) :
    ∃ C : ℕ, ∀ N, ∃ (m : ℕ) (W : Fin m → RepQFd R d) (f : ∀ j, W j ⟶ W j)
      (w : Fin m → ℤ[T;T⁻¹]), (∀ j, level (W j) ≤ C * (N + 1)) ∧
      (∀ a ∈ F.colours N, ∀ a' ∈ F.colours N, a ≠ a' → (F.proj a ⊗ₘ (F.proj a')ᘁ) ≫
        (∑ j, w j • Skein.loopEndomorphism (F.obj a ⊗ (F.obj a')ᘁ) (f j)) = 0) ∧
      ∀ a ∈ F.colours N, ∃ z : ℤ[T;T⁻¹], z ≠ 0 ∧ (F.proj a ⊗ₘ (F.proj a)ᘁ) ≫
        (∑ j, w j • Skein.loopEndomorphism (F.obj a ⊗ (F.obj a)ᘁ) (f j)) =
        z • ((F.proj a ⊗ₘ (F.proj a)ᘁ) ≫ RibbonCategory.leftEvaluation (F.obj a) ≫
          η_ (F.obj a) (F.obj a)ᘁ ≫ (F.proj a ⊗ₘ (F.proj a)ᘁ)) := by
  simp only [Skein.loopEndomorphism_eq_meridian]
  exact F.exists_loops hR hb hbn hbr

end Loops

end Canon.RepQFd

end
