import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.PrTensor.Presentation.Proofs.Duals.CentredAlong
import Canon.PrTensor.Presentation.Proofs.Duals.Invertible

/-!
# An algebra fixing the copoint is a restricted identity

Let the first central functor of an `A`-`Y`-central algebra be carried to the braiding of `A` by
an invertible bimodule. Then the second one is carried to the inverse braiding of `A` along a
braided cocontinuous linear functor `ψ : Y ⥤ A`, so that in a presented BrTens the algebra
labels the identity of `A` restricted along `ψ`. In particular this holds if its label sends the
copoint of `Y` to the copoint of `A`.

* `BraidedDualizability.BrTensModel.Duals.exists_centred_ofBraidedInv`
* `BraidedDualizability.BrTensModel.Duals.exists_hom_eq_restrictTarget`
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
  {M : TensorCatBimodule Z.toTensorCat A.toTensorCat}
  {N : TensorCatBimodule A.toTensorCat Z.toTensorCat}
  {T₁ : BimoduleBalancedFunctor k Z.carrier A.carrier Z.carrier M.carrier N.carrier Z.carrier}
  {T₂ : BimoduleBalancedFunctor k A.carrier Z.carrier A.carrier N.carrier M.carrier A.carrier}

/-- If an invertible bimodule carries the first central functor to the braiding, it carries the
second to the inverse braiding along a braided cocontinuous linear functor. -/
theorem exists_centred_ofBraidedInv
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η : CenteredStructure k Z.central.left (DrinfeldCenter.ofBraided A.carrier) M.carrier) :
    ∃ (ψ : Y.carrier ⥤ A.carrier) (_ : ψ.Braided) (_ : Canon.IsCocontinuousLinear k ψ),
      Nonempty (CenteredStructure k Z.central.right (ψ ⋙ DrinfeldCenter.ofBraidedInv A.carrier)
        M.carrier) := by
  obtain ⟨Φ, hΦ, ⟨ζ⟩⟩ := exists_centreFunctor hT₁ hT₂
  let := hΦ
  let R' := Z.central.right ⋙ Φ
  let θ : CenteredStructure k Z.central.right R' M.carrier := centredAlong ζ Z.central.right
  let ψ : Y.carrier ⥤ A.carrier := R' ⋙ DrinfeldCenter.forget A.carrier
  have hβ : ∀ (b : Y.carrier) (a : A.carrier),
      ((R'.obj b).2.β a).hom = (β_ a (ψ.obj b)).inv := fun b a => by
    have h := monodromy_of_centred hT₂ η θ a b
      (congrArg (fun t => t.f) (Z.central.centralize a b))
    change (β_ a (ψ.obj b)).hom ≫ ((R'.obj b).2.β a).hom = 𝟙 (a ⊗ ψ.obj b) at h
    exact (cancel_epi (β_ a (ψ.obj b)).hom).1 (h.trans (Iso.hom_inv_id _).symm)
  let hψb : ψ.Braided :=
    { braided := fun a b => by
        have h : μ R' b a ≫ R'.map (β_ a b).inv = (β_ (R'.obj b) (R'.obj a)).hom ≫ μ R' a b := by
          simp only [R', Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.comp_obj,
            Category.assoc, ← Φ.map_comp, Z.central.right_braided b a]
          rw [Φ.map_comp, ← Category.assoc, Functor.LaxBraided.braided, Category.assoc]
        have h₂ : μ ψ b a ≫ ψ.map (β_ a b).inv =
            (β_ (ψ.obj a) (ψ.obj b)).inv ≫ μ ψ a b := by
          refine Eq.trans ?_ ((congrArg Center.Hom.f h).trans ?_)
          · exact congrArg (· ≫ (R'.map (β_ a b).inv).f) (Category.id_comp _)
          · exact (congrArg (· ≫ (μ R' a b).f) (hβ b (ψ.obj a))).trans
              (congrArg ((β_ (ψ.obj a) (ψ.obj b)).inv ≫ ·) (Category.id_comp _).symm)
        rw [← cancel_epi (β_ (ψ.obj a) (ψ.obj b)).inv, Iso.inv_hom_id_assoc,
          ← Category.assoc, ← h₂, Category.assoc, ← ψ.map_comp, Iso.inv_hom_id, ψ.map_id,
          Category.comp_id] }
  have hψ : Canon.IsCocontinuousLinear k ψ := isCocontinuousLinear_of_centred hT₁ hT₂ θ
    ⟨Z.central.right_additive, Z.central.right_linear, Z.central.right_preservesColimits⟩
  let χ : R' ≅ ψ ⋙ DrinfeldCenter.ofBraidedInv A.carrier :=
    NatIso.ofComponents
      (fun b => @Center.isoMk A.carrier _ _ (R'.obj b)
        ((ψ ⋙ DrinfeldCenter.ofBraidedInv A.carrier).obj b)
        ⟨𝟙 (ψ.obj b), fun a => by
          change 𝟙 (ψ.obj b) ▷ a ≫ (β_ a (ψ.obj b)).inv =
            ((R'.obj b).2.β a).hom ≫ a ◁ 𝟙 (ψ.obj b)
          exact ((congrArg (· ≫ _) (id_whiskerRight (ψ.obj b) a)).trans (Category.id_comp _)).trans
            ((hβ b a).symm.trans ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id a (ψ.obj b)).symm)))⟩
        (IsIso.id (ψ.obj b)))
      (fun f => DrinfeldCenter.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  have : NatTrans.IsMonoidal χ.hom :=
    { unit := DrinfeldCenter.hom_ext (by
        change (ε R').f ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (ε R').f
        exact (Category.comp_id _).trans
          ((Category.id_comp _).trans (Category.id_comp _)).symm)
      tensor := fun a b => DrinfeldCenter.hom_ext (by
        change (μ R' a b).f ≫ 𝟙 _ =
          (𝟙 (ψ.obj a) ⊗ₘ 𝟙 (ψ.obj b)) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (μ R' a b).f
        exact (Category.comp_id _).trans ((congrArg
          (· ≫ 𝟙 (ψ.obj a ⊗ ψ.obj b) ≫ 𝟙 (ψ.obj a ⊗ ψ.obj b) ≫ (μ R' a b).f)
          (id_tensorHom_id (ψ.obj a) (ψ.obj b))).trans
          ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)))).symm) }
  exact ⟨ψ, hψb, hψ, ⟨CenteredTransport.mapTarget χ θ⟩⟩

end Algebra

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {X Y : BrTensCat k}

/-- An algebra which restricted to vector spaces on the second side is equivalent to the copoint
labels a restricted identity. -/
theorem exists_hom_eq_restrictTarget (Z : Canon.CentralAlgebra (br X) (br Y))
    (h : (Objects.restrictTarget Z (Objects.scalars Y)
      (Objects.isCocontinuousLinear_scalars Y)).AreEquivalent (Objects.copoint X)) :
    ∃ (ψ : (br Y).carrier ⥤ (br X).carrier) (_ : ψ.Braided)
      (hψ : Canon.IsCocontinuousLinear k ψ),
      hom P Z =
        hom P (Objects.restrictTarget (Canon.CentralAlgebra.id (br X)) ψ hψ) := by
  obtain ⟨e⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  obtain ⟨ψ, hψb, hψ, ⟨θ⟩⟩ := exists_centred_ofBraidedInv (Z := Z)
    (M := e.hom.toTensorCatBimodule) (N := e.inv.toTensorCatBimodule) (T₁ := T₁) (T₂ := T₂)
    hT₁ hT₂ e.hom.centeredLeft
  exact ⟨ψ, hψb, hψ, hom_eq_of_inverse P
    (C := Z) (D := Objects.restrictTarget (Canon.CentralAlgebra.id (br X)) ψ hψ)
    ⟨e.hom.toTensorCatBimodule, e.hom.centeredLeft, θ⟩ hT₁ hT₂⟩

end BraidedDualizability.BrTensModel.Duals
