/-
Labels into the vector spaces on which their source acts freely.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.FreeAlgebra
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Forget
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.InvertibleClasses

/-!
# Left free labels into the vector spaces

A centred bimodule category with a generator on both sides gives an invertible labelled
2-morphism. A label from `X` to the vector spaces whose category `X` acts on freely receives from
the product algebra of `X` and the vector spaces such a bimodule category, so any two such labels
are isomorphic; the copoint is one.

* `BraidedDualizability.RigidField.isIso_twoMor_of_generators`: the invertible 2-morphism.
* `BraidedDualizability.RigidField.nonempty_iso_of_isEquivalence_left`: the uniqueness.
* `BraidedDualizability.RigidField.isEquivalence_left_copoint`: the copoint is left free.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.RigidField

open Reading LevelOne AdjointOne TensBridge

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}

/-- A centred bimodule category free of rank one on both sides on one object gives an invertible
2-morphism. -/
theorem isIso_twoMor_of_generators
    (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g)) (m : M.1.carrier)
    (hl : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence)
    (hr : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence) : IsIso (twoMor P C₀ M) := by
  have : IsIso (forgetTwo (f := f) (f' := g) M.1.toBimodCatB) :=
    @isIso_forgetTwo_of_generators k _ A P B _ C₀ i j f i j g M.1.toBimodCatB m hr hl
  obtain ⟨N, hN⟩ := exists_loopHom_eq (fun _ => trivial) (inv (forgetTwo (f := f) (f' := g)
    M.1.toBimodCatB))
  obtain ⟨Q, ⟨p⟩⟩ := exists_bimodComposite M.1.toBimodCatB N
  obtain ⟨Q', ⟨p'⟩⟩ := exists_bimodComposite N M.1.toBimodCatB
  have e₁ : forgetTwo (f := f) (f' := g) M.1.toBimodCatB ≫ loopHom (fun _ => trivial) N =
      𝟙 (forgetObj f) := (congrArg (_ ≫ ·) hN).trans (IsIso.hom_inv_id _)
  have e₂ : loopHom (fun _ => trivial) N ≫ forgetTwo (f := f) (f' := g) M.1.toBimodCatB =
      𝟙 (forgetObj g) := (congrArg (· ≫ _) hN).trans (IsIso.inv_hom_id _)
  obtain ⟨u⟩ := (loopHom_eq_iff (fun _ => trivial) (fun _ => trivial) (f := forgetObj f)
    (g := forgetObj f) (BimodCatB.regular _) Q).1
      (((loopHom_regular _ _).trans e₁.symm).trans
        (loopHom_composite _ (f := forgetObj f) (g := forgetObj g) (h := forgetObj f) p))
  obtain ⟨u'⟩ := (loopHom_eq_iff (fun _ => trivial) (fun _ => trivial) (f := forgetObj g)
    (g := forgetObj g) (BimodCatB.regular _) Q').1
      (((loopHom_regular _ _).trans e₂.symm).trans
        (loopHom_composite _ (f := forgetObj g) (g := forgetObj f) (h := forgetObj g) p'))
  obtain ⟨c₁⟩ := nonempty_composite_of_equivalence p u
  obtain ⟨c₂⟩ := nonempty_composite_of_equivalence p' u'
  obtain ⟨ψ, h₁, h₂⟩ := (isIso_twoClass_of_inverse P M c₁ c₂).out
  exact ⟨(oneLabels P).cell C₀ ψ, (oneLabels P).cellHom_injective C₀ h₁,
    (oneLabels P).cellHom_injective C₀ h₂⟩

/-- A label into the vector spaces on whose category its source acts freely is isomorphic to the
product algebra of the source and the vector spaces. -/
theorem nonempty_iso_productAlg_of_isEquivalence_left {W : BrTensCat k}
    (π : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W) {q L : j ⟶ vectObj P C₀}
    (hq : ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π)
    (hL : (((oneLabels P).label C₀ L).1.left ⋙
      Center.forget ((oneLabels P).label C₀ L).1.carrier).IsEquivalence) :
    Nonempty (q ≅ L) := by
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π ((oneLabels P).label C₀ L).1
  let F := TwoCells.underlying e
  have h₀ := isEquivalence_left_productAlg π
  have h₁ : (((TwoCells.productAlg π).left ⋙ Center.forget W.carrier) ⋙ F).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerLeft (Prod.sectL j.val.1.carrier (𝟙_ (BrTensCat.vect k).bop.carrier))
        (Functor.isoWhiskerRight e.iso (Center.forget _))).symm hL
  have : F.IsEquivalence := @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ h₀ h₁
  let p : j ⟶ vectObj P C₀ := (⟨TwoCells.productAlg π, trivial⟩ :
    (⊤ : SubBrTens k).One j.val (vectObj P C₀).val)
  obtain rfl : q = p := Subtype.ext hq
  have := isIso_twoMor_of_generators (f := p) (g := L)
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular ((oneLabels P).label C₀ L).1), trivial⟩
    (𝟙_ ((oneLabels P).label C₀ L).1.carrier)
    (@Functor.isEquivalence_of_iso _ _ _ _
      (F ⋙ tensorUnitRight ((oneLabels P).label C₀ L).1.carrier) _ (Iso.refl _)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ F _ ‹_›
        (@Functor.isEquivalence_of_iso _ _ _ _ _ _
          (rightUnitorNatIso ((oneLabels P).label C₀ L).1.carrier).symm
          CategoryTheory.Equivalence.refl.isEquivalence_functor)))
    (isFreeOfType_regular ((oneLabels P).label C₀ L).1.toTensCat).generator
  exact ⟨asIso (twoMor P C₀ (f := p) (g := L)
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular ((oneLabels P).label C₀ L).1), trivial⟩)⟩

/-- Two labels into the vector spaces on whose categories the source acts freely are
isomorphic. -/
theorem nonempty_iso_of_isEquivalence_left {L L' : j ⟶ vectObj P C₀}
    (hL : (((oneLabels P).label C₀ L).1.left ⋙
      Center.forget ((oneLabels P).label C₀ L).1.carrier).IsEquivalence)
    (hL' : (((oneLabels P).label C₀ L').1.left ⋙
      Center.forget ((oneLabels P).label C₀ L').1.carrier).IsEquivalence) :
    Nonempty (L ≅ L') := by
  obtain ⟨W, ⟨π⟩⟩ := exists_brProduct j.val.1 (BrTensCat.vect k).bop
  let q : j ⟶ vectObj P C₀ := (⟨TwoCells.productAlg π, trivial⟩ :
    (⊤ : SubBrTens k).One j.val (vectObj P C₀).val)
  obtain ⟨a⟩ := nonempty_iso_productAlg_of_isEquivalence_left π (q := q) rfl hL
  obtain ⟨b⟩ := nonempty_iso_productAlg_of_isEquivalence_left π (q := q) rfl hL'
  exact ⟨a.symm ≪≫ b⟩

/-- The copoint of an object is left free. -/
theorem isEquivalence_left_copoint (Y : BrTensCat k) :
    ((algBack (Objects.copoint Y)).left ⋙
      Center.forget (algBack (Objects.copoint Y)).carrier).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 Y.carrier)
    (algBackIso (Objects.copoint Y)).leftForget.symm

end BraidedDualizability.RigidField

end
