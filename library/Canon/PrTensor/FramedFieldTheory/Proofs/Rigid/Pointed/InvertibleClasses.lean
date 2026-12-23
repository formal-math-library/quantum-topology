/-
Invertible 2-morphisms of a presented space and invertible bimodule categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.RestrictedComposites
import Canon.PrTensor.Presentation.Proofs.Duals.Invertible

/-!
# Invertible 2-morphisms and invertible bimodule categories

The class of a centered bimodule category is invertible exactly when the underlying bimodule
category has an inverse: the inverse then carries inverse centred structures.

* `BraidedDualizability.RigidField.exists_inverse_of_isIso`: the inverse bimodule category.
* `BraidedDualizability.RigidField.isIso_twoClass_of_inverse`: the invertible class.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne BrTensModel.Duals

attribute [local instance] bimoduleCategory brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  MonoidalCategory.selfLeftAction
  MonoidalCategory.selRightfAction Canon.BimoduleCategory.regular

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- A centred bimodule with an inverse bimodule has an inverse centred bimodule. -/
theorem exists_centred_inverse {X Y : Canon.BraidedTensorCat.{u, u, u + 1} k}
    {C D : Canon.CentralAlgebra X Y} (M : Canon.CenteredBimodule C D)
    {N : Canon.TensorCatBimodule D.toTensorCat C.toTensorCat}
    {T₁ : Canon.BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier
      C.carrier}
    {T₂ : Canon.BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier
      D.carrier}
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    ∃ (N' : Canon.CenteredBimodule D C) (M' : Canon.CenteredBimodule C D),
      M.IsComposite N' C.identityBimodule ∧ N'.IsComposite M' D.identityBimodule := by
  obtain ⟨ζ, hζ⟩ := exists_inverseCentring (M := M.toTensorCatBimodule) M.centeredLeft hT₁ hT₂
  obtain ⟨ξ, hξ⟩ := exists_inverseCentring (M := M.toTensorCatBimodule) M.centeredRight hT₁ hT₂
  obtain ⟨ζ', hζ'⟩ := exists_inverseCentring (M := N) ζ hT₂ hT₁
  obtain ⟨ξ', hξ'⟩ := exists_inverseCentring (M := N) ξ hT₂ hT₁
  exact ⟨⟨N, ζ, ξ⟩, ⟨M.toTensorCatBimodule, ζ', ξ'⟩, ⟨T₁, hT₁, hζ, hξ⟩, ⟨T₂, hT₂, hζ', hξ'⟩⟩

section Classes

variable {U V : (⊤ : SubBrTens k).Obj} {C D : (⊤ : SubBrTens k).One U V}

/-- An invertible class has a bimodule category with an inverse. -/
theorem exists_inverse_of_isIso (M : (⊤ : SubBrTens k).Two C D) [IsIso (twoClass P M)] :
    ∃ N : BimodCatB D.1.toTensCat C.1.toTensCat,
      Nonempty (BimodCatB.Composite M.1.toBimodCatB N (BimodCatB.regular C.1.toTensCat)) ∧
        Nonempty (BimodCatB.Composite N M.1.toBimodCatB (BimodCatB.regular D.1.toTensCat)) := by
  obtain ⟨N, hN⟩ := exists_twoClass_eq P (inv (twoClass P M))
  let r : ∀ E : (⊤ : SubBrTens k).One U V, (⊤ : SubBrTens k).Two E E := fun E =>
    ⟨CenteredBimod.regular E.1, trivial⟩
  have h₁ : twoClass P (r C) = twoClass P (twoComposite M N).1.2.2 := by
    rw [← twoClass_composite P (twoComposite M N).2]
    exact (twoClass_regular P C).trans ((IsIso.hom_inv_id _).symm.trans (by rw [← hN]; rfl))
  have h₂ : twoClass P (r D) = twoClass P (twoComposite N M).1.2.2 := by
    rw [← twoClass_composite P (twoComposite N M).2]
    exact (twoClass_regular P D).trans ((IsIso.inv_hom_id _).symm.trans (by rw [← hN]; rfl))
  obtain ⟨e₁⟩ := exists_equivalence_of_twoClass_eq P h₁
  obtain ⟨e₂⟩ := exists_equivalence_of_twoClass_eq P h₂
  have := isEquivalence_toFunctor e₁
  have := isEquivalence_toFunctor e₂
  obtain ⟨f₁⟩ := BraidedDualizability.nonempty_equivalence_of_isEquivalence e₁.hom.toHom
  obtain ⟨f₂⟩ := BraidedDualizability.nonempty_equivalence_of_isEquivalence e₂.hom.toHom
  exact ⟨N.1.toBimodCatB, nonempty_composite_of_equivalence (twoComposite M N).2.toComposite f₁,
    nonempty_composite_of_equivalence (twoComposite N M).2.toComposite f₂⟩

/-- A centered bimodule category with an inverse bimodule category gives an invertible class. -/
theorem isIso_twoClass_of_inverse (M : (⊤ : SubBrTens k).Two C D)
    {N : BimodCatB D.1.toTensCat C.1.toTensCat}
    (c₁ : BimodCatB.Composite M.1.toBimodCatB N (BimodCatB.regular C.1.toTensCat))
    (c₂ : BimodCatB.Composite N M.1.toBimodCatB (BimodCatB.regular D.1.toTensCat)) :
    IsIso (twoClass P M) := by
  obtain ⟨N', M', h, h'⟩ := exists_centred_inverse (centered M.1) (N := bimod N)
    (T₁ := bimodComposite c₁) (T₂ := bimodComposite c₂)
    (isBalancedDeligneKellyProduct_bimodComposite c₁)
    (isBalancedDeligneKellyProduct_bimodComposite c₂)
  obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack h
  obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack h'
  rw [centeredBack_identityBimodule] at p q
  rw [centeredBack_centered] at p
  let b : (⊤ : SubBrTens k).Two D C := ⟨centeredBack N', trivial⟩
  let a' : (⊤ : SubBrTens k).Two C D := ⟨centeredBack M', trivial⟩
  have hab : twoClass P M ≫ twoClass P b = 𝟙 _ := by
    rw [twoClass_composite P (M := M) (N := b) (Q := ⟨CenteredBimod.regular C.1, trivial⟩) p,
      twoClass_regular]
  have hba' : twoClass P b ≫ twoClass P a' = 𝟙 _ := by
    rw [twoClass_composite P (M := b) (N := a') (Q := ⟨CenteredBimod.regular D.1, trivial⟩) q,
      twoClass_regular]
  have ha : twoClass P M = twoClass P a' := by
    rw [← Category.comp_id (twoClass P M), ← hba', reassoc_of% hab]
  exact ⟨twoClass P b, hab, ha ▸ hba'⟩

end Classes

end BraidedDualizability.RigidField

end
