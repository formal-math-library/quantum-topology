import Canon.PrTensor.Presentation.Proofs.Duals.CentredTranslation
import Canon.PrTensor.Presentation.Proofs.Duals.Normalise
import Canon.PrTensor.Presentation.Proofs.Duals.NormaliseTarget
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Sides

/-!
# Equivalent restricted identities

If the identity of `Y` restricted along `G₁` is equivalent to that restricted along `G₂`, on
either side, then a braided autoequivalence of `Y` takes the values of `G₁` to those of `G₂`.

* `BraidedDualizability.BrTensModel.Duals.isEquivalence_of_centred`
* `BraidedDualizability.BrTensModel.Duals.exists_equivalence_of_restrictSource`
* `BraidedDualizability.BrTensModel.Duals.exists_equivalence_of_restrictTarget`
-/

universe u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.BrTensModel.Duals

open Canon BraidedDualizability.Objects

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

section Core

universe w v v₀ u₀

variable {k : Type w} [CommRing k] {C : Canon.TensorCat.{w, v, u} k}
  {M N : TensorCatBimodule C C}
  {T₁ : BimoduleBalancedFunctor k C.carrier C.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k C.carrier C.carrier C.carrier N.carrier M.carrier C.carrier}
  {E : Type u₀} [Category.{v₀} E] [MonoidalCategory E]

/-- Functors carried to each other by an invertible bimodule and its inverse, along a fully
faithful monoidal functor to the centre that reflects isomorphy of underlying objects, are
equivalences. -/
theorem isEquivalence_of_centred (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (K : E ⥤ DrinfeldCenter C.carrier) [K.Monoidal] [K.Full] [K.Faithful]
    (hK : ∀ a b, ((K.obj a).1 ≅ (K.obj b).1) → Nonempty (a ≅ b))
    {χ χ' : E ⥤ E} [χ.Monoidal] [χ'.Monoidal]
    (η : CenteredStructure k K (χ ⋙ K) M.carrier)
    (η' : CenteredStructure k K (χ' ⋙ K) N.carrier) : χ.IsEquivalence := by
  obtain ⟨θ, -⟩ := exists_inverseCentring η hT₁ hT₂
  obtain ⟨θ', -⟩ := exists_inverseCentring η' hT₂ hT₁
  have hb : ∀ a b : E, Function.Bijective fun f : a ⟶ b => χ.map f := fun a b =>
    (Function.Bijective.of_comp_iff' (f := fun f : χ.obj a ⟶ χ.obj b => K.map f)
      ⟨K.map_injective, K.map_surjective⟩ _).1
      (bijective_map_of_centred θ hT₂ hT₁ ⟨K.map_injective, K.map_surjective⟩)
  have : χ.Faithful := ⟨fun {a b f g} h => (hb a b).1 h⟩
  have : χ.Full := ⟨fun {a b} f => (hb a b).2 f⟩
  have : χ.EssSurj := ⟨fun a => by
    obtain ⟨g⟩ := nonempty_iso_of_centred hT₁ hT₂ η θ' (a := χ'.obj a) (b := a) (Iso.refl _)
    exact ⟨χ'.obj a, hK _ _ g⟩⟩
  exact { }

end Core

variable {k : Type u} [Field k] {A Y : BraidedTensorCat.{u, u, u + 1} k}
  {G₁ G₂ : A.carrier ⥤ Y.carrier} [G₁.Braided] [G₂.Braided]

/-- Equivalent identities restricted on the first side differ by an autoequivalence. -/
theorem exists_equivalence_of_restrictSource (hG₁ : IsCocontinuousLinear k G₁)
    (hG₂ : IsCocontinuousLinear k G₂)
    (h : (Objects.restrictSource (CentralAlgebra.id Y) G₁ hG₁).AreEquivalent
      (Objects.restrictSource (CentralAlgebra.id Y) G₂ hG₂)) :
    ∃ (χ : Y.carrier ⥤ Y.carrier) (_ : χ.Braided) (_ : χ.IsEquivalence),
      ∀ a, Nonempty (χ.obj (G₁.obj a) ≅ G₂.obj a) := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  obtain ⟨χ, hχ, -, ⟨η⟩⟩ := exists_centred_ofBraided (Z := CentralAlgebra.id Y)
    (M := e.hom.toTensorCatBimodule) (N := e.inv.toTensorCatBimodule) (T₁ := T₁) (T₂ := T₂)
    hT₁ hT₂ e.hom.centeredRight
  obtain ⟨ρ, -⟩ := exists_inverseCentring (T := T₁) e.hom.centeredRight hT₁ hT₂
  obtain ⟨χ', hχ', -, ⟨η'⟩⟩ := exists_centred_ofBraided (Z := CentralAlgebra.id Y)
    (M := e.inv.toTensorCatBimodule) (N := e.hom.toTensorCatBimodule) (T₁ := T₂) (T₂ := T₁)
    hT₂ hT₁ ρ
  refine ⟨χ, hχ, @isEquivalence_of_centred k _ Y.toTensorCat _ _ _ _
    Y.carrier _ _ hT₁ hT₂ (DrinfeldCenter.ofBraided Y.carrier)
    inferInstance inferInstance inferInstance (fun _ _ g => ⟨g⟩) χ χ' hχ.toMonoidal hχ'.toMonoidal
    η η', fun a => ?_⟩
  exact nonempty_iso_of_centred hT₁ hT₂ η e.hom.centeredLeft (a := G₁.obj a) (b := a) (Iso.refl _)

/-- Equivalent identities restricted on the second side differ by an autoequivalence. -/
theorem exists_equivalence_of_restrictTarget (hG₁ : IsCocontinuousLinear k G₁)
    (hG₂ : IsCocontinuousLinear k G₂)
    (h : (Objects.restrictTarget (CentralAlgebra.id Y) G₁ hG₁).AreEquivalent
      (Objects.restrictTarget (CentralAlgebra.id Y) G₂ hG₂)) :
    ∃ (χ : Y.carrier ⥤ Y.carrier) (_ : χ.Braided) (_ : χ.IsEquivalence),
      ∀ a, Nonempty (χ.obj (G₁.obj a) ≅ G₂.obj a) := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  obtain ⟨χ, hχ, -, ⟨η⟩⟩ := exists_centred_ofBraidedInv (Z := CentralAlgebra.id Y)
    (M := e.hom.toTensorCatBimodule) (N := e.inv.toTensorCatBimodule) (T₁ := T₁) (T₂ := T₂)
    hT₁ hT₂ e.hom.centeredLeft
  obtain ⟨ρ, -⟩ := exists_inverseCentring (T := T₁) e.hom.centeredLeft hT₁ hT₂
  obtain ⟨χ', hχ', -, ⟨η'⟩⟩ := exists_centred_ofBraidedInv (Z := CentralAlgebra.id Y)
    (M := e.inv.toTensorCatBimodule) (N := e.hom.toTensorCatBimodule) (T₁ := T₂) (T₂ := T₁)
    hT₂ hT₁ ρ
  have : (DrinfeldCenter.ofBraidedInv Y.carrier).Full :=
    ⟨fun g => ⟨g.f, DrinfeldCenter.hom_ext rfl⟩⟩
  have : (DrinfeldCenter.ofBraidedInv Y.carrier).Faithful :=
    ⟨fun h => congrArg Center.Hom.f h⟩
  refine ⟨χ, hχ, @isEquivalence_of_centred k _ Y.toTensorCat _ _ _ _
    Y.carrier _ _ hT₁ hT₂ (DrinfeldCenter.ofBraidedInv Y.carrier)
    inferInstance inferInstance inferInstance (fun _ _ g => ⟨g⟩) χ χ' hχ.toMonoidal hχ'.toMonoidal
    η η', fun a => ?_⟩
  exact nonempty_iso_of_centred hT₁ hT₂ η e.hom.centeredRight (a := G₁.obj a) (b := a)
    (Iso.refl _)

end BraidedDualizability.BrTensModel.Duals
