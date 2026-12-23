import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.PrTensor.Presentation.Proofs.Duals.CentredAlong
import Canon.PrTensor.Presentation.Proofs.Duals.Invertible

/-!
# An algebra fixing the point is a restricted identity

Let the second central functor of an `A`-`Y`-central algebra be carried to the inverse braiding of
`Y` by an invertible bimodule. Then the first one is carried to the braiding of `Y` along a braided
cocontinuous linear functor `φ : A ⥤ Y`, so that in a presented BrTens the algebra labels the
identity of `Y` restricted along `φ`. In particular this holds if its label sends the point of
`A` to the point of `Y`.

* `BraidedDualizability.BrTensModel.Duals.exists_centred_ofBraided`
* `BraidedDualizability.BrTensModel.Duals.exists_hom_eq_restrictSource`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

section Algebra

open Canon

variable {k : Type u} [Field k] {A Y : BraidedTensorCat.{u, u, u + 1} k} {Z : CentralAlgebra A Y}
  {M : TensorCatBimodule Z.toTensorCat Y.toTensorCat}
  {N : TensorCatBimodule Y.toTensorCat Z.toTensorCat}
  {T₁ : BimoduleBalancedFunctor k Z.carrier Y.carrier Z.carrier M.carrier N.carrier Z.carrier}
  {T₂ : BimoduleBalancedFunctor k Y.carrier Z.carrier Y.carrier N.carrier M.carrier Y.carrier}

/-- If an invertible bimodule carries the second central functor to the inverse braiding, it
carries the first to the braiding along a braided cocontinuous linear functor. -/
theorem exists_centred_ofBraided
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η : CenteredStructure k Z.central.right (DrinfeldCenter.ofBraidedInv Y.carrier) M.carrier) :
    ∃ (φ : A.carrier ⥤ Y.carrier) (_ : φ.Braided) (_ : Canon.IsCocontinuousLinear k φ),
      Nonempty (CenteredStructure k Z.central.left (φ ⋙ DrinfeldCenter.ofBraided Y.carrier)
        M.carrier) := by
  obtain ⟨Φ, hΦ, ⟨ζ⟩⟩ := exists_centreFunctor hT₁ hT₂
  let := hΦ
  let L' := Z.central.left ⋙ Φ
  let θ : CenteredStructure k Z.central.left L' M.carrier := centredAlong ζ Z.central.left
  let φ : A.carrier ⥤ Y.carrier := L' ⋙ DrinfeldCenter.forget Y.carrier
  have hβ : ∀ (a : A.carrier) (y : Y.carrier),
      ((L'.obj a).2.β y).hom = (β_ (φ.obj a) y).hom := fun a y => by
    have h := monodromy_of_centred hT₂ θ η a y
      (congrArg (fun t => t.f) (Z.central.centralize a y))
    change ((L'.obj a).2.β y).hom ≫ (β_ (φ.obj a) y).inv = 𝟙 (φ.obj a ⊗ y) at h
    exact (cancel_mono (β_ (φ.obj a) y).inv).1 (h.trans (Iso.hom_inv_id _).symm)
  let hφb : φ.Braided :=
    { braided := fun a b => by
        have h := congrArg (fun t => t.f) (Functor.LaxBraided.braided (F := L') a b)
        refine Eq.trans ?_ (h.trans ?_)
        · exact congrArg (· ≫ (L'.map (β_ a b).hom).f) (Category.id_comp _)
        · exact (congrArg (· ≫ (μ L' b a).f) (hβ a (φ.obj b))).trans
            (congrArg ((β_ (φ.obj a) (φ.obj b)).hom ≫ ·) (Category.id_comp _).symm) }
  have hφ : Canon.IsCocontinuousLinear k φ := isCocontinuousLinear_of_centred hT₁ hT₂ θ
    ⟨Z.central.left_additive, Z.central.left_linear, Z.central.left_preservesColimits⟩
  let ψ : L' ≅ φ ⋙ DrinfeldCenter.ofBraided Y.carrier :=
    NatIso.ofComponents
      (fun a => @Center.isoMk Y.carrier _ _ (L'.obj a)
        ((φ ⋙ DrinfeldCenter.ofBraided Y.carrier).obj a)
        ⟨𝟙 (φ.obj a), fun y => by
          change 𝟙 (φ.obj a) ▷ y ≫ (β_ (φ.obj a) y).hom =
            ((L'.obj a).2.β y).hom ≫ y ◁ 𝟙 (φ.obj a)
          exact ((congrArg (· ≫ _) (id_whiskerRight (φ.obj a) y)).trans (Category.id_comp _)).trans
            ((hβ a y).symm.trans ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id y (φ.obj a)).symm)))⟩
        (IsIso.id (φ.obj a)))
      (fun f => DrinfeldCenter.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  have : NatTrans.IsMonoidal ψ.hom :=
    { unit := DrinfeldCenter.hom_ext (by
        change (ε L').f ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (ε L').f
        exact (Category.comp_id _).trans
          ((Category.id_comp _).trans (Category.id_comp _)).symm)
      tensor := fun a b => DrinfeldCenter.hom_ext (by
        change (μ L' a b).f ≫ 𝟙 _ =
          (𝟙 (φ.obj a) ⊗ₘ 𝟙 (φ.obj b)) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (μ L' a b).f
        exact (Category.comp_id _).trans ((congrArg
          (· ≫ 𝟙 (φ.obj a ⊗ φ.obj b) ≫ 𝟙 (φ.obj a ⊗ φ.obj b) ≫ (μ L' a b).f)
          (id_tensorHom_id (φ.obj a) (φ.obj b))).trans
          ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)))).symm) }
  exact ⟨φ, hφb, hφ, ⟨CenteredTransport.mapTarget ψ θ⟩⟩

end Algebra

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {X Y : BrTensCat k}

/-- An algebra which restricted to vector spaces on the first side is equivalent to the point
labels a restricted identity. -/
theorem exists_hom_eq_restrictSource (Z : Canon.CentralAlgebra (br X) (br Y))
    (h : (Objects.restrictSource Z (Objects.scalars X)
      (Objects.isCocontinuousLinear_scalars X)).AreEquivalent (Objects.point Y)) :
    ∃ (φ : (br X).carrier ⥤ (br Y).carrier) (_ : φ.Braided)
      (hφ : Canon.IsCocontinuousLinear k φ),
      hom P Z =
        hom P (Objects.restrictSource (Canon.CentralAlgebra.id (br Y)) φ hφ) := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  obtain ⟨φ, hφb, hφ, ⟨θ⟩⟩ := exists_centred_ofBraided (Z := Z) (M := e.hom.toTensorCatBimodule)
    (N := e.inv.toTensorCatBimodule) (T₁ := T₁) (T₂ := T₂) hT₁ hT₂ e.hom.centeredRight
  exact ⟨φ, hφb, hφ, hom_eq_of_inverse P
    (C := Z) (D := Objects.restrictSource (Canon.CentralAlgebra.id (br Y)) φ hφ)
    ⟨e.hom.toTensorCatBimodule, θ, e.hom.centeredRight⟩ hT₁ hT₂⟩

end BraidedDualizability.BrTensModel.Duals
