/-
The unit of a pairing out of the vector spaces is universal, from its restrictions.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.MateComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.BraidedDualizability.Invertible.Proofs.Morita
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Reflection
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.RestrictionMap
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.RestrictionUnique
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.LoopCentral
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.LoopClass

/-!
# Universality of a unit from restrictions

Let `f` be a 1-morphism out of the vector spaces, paired with `g`, and `V` a cell from the identity
to `f ≫ g`. If every right module category over `f ≫ g'` restricts to a cell from `g` to `g'`, and
every such cell restricts the composite of `V` with its whiskering by `f`, then `t ↦ V ≫ f ◁ t` is
onto, and only the identity fixes `V`.

* `BraidedDualizability.AdjointOne.universal_unit_of_restrictions`: the universality.
* `BraidedDualizability.AdjointOne.exists_rightRestriction_label`: restrictions exist.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.AdjointOne

open Reading LevelOne

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (f : M ⟶ N),
    S.three f)
  {j : (oneLabels P).Bicat C₀} {f : vectObj P C₀ ⟶ j} {g : j ⟶ vectObj P C₀}
  (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
    (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence]
  (V : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
    ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))) ((oneLabels P).label C₀ (f ≫ g)))

include h₂ h₃

/-- A cell out of the identity of the vector spaces whose restrictions exist and are read by
whiskering is a universal unit. -/
theorem universal_unit_of_restrictions
    (hR1 : ∀ (g' : j ⟶ vectObj P C₀)
      (N : CenteredBimod ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1 (labelProduct f g').1),
      ∃ J : Canon.CenteredBimodule (alg ((oneLabels P).label C₀ g).1)
          (alg ((oneLabels P).label C₀ g').1),
        Nonempty (RightRestriction h (algComposition (labelComposite f g')) J
          (centered N).carrier))
    (hR2 : ∀ (g' : j ⟶ vectObj P C₀)
      (T : S.Two (X := j.val) (Y := (vectObj P C₀).val) ((oneLabels P).label C₀ g)
        ((oneLabels P).label C₀ g'))
      (Q : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        (labelProduct f g) (labelProduct f g'))
      (N : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))) (labelProduct f g')),
      CenteredBimod.HComposite (regularTwo P C₀ f).1 T.1 (labelComposite f g) (labelComposite f g')
          Q.1 →
        CenteredBimod.Composite V.1 Q.1 N.1 →
          Nonempty (RightRestriction h (algComposition (labelComposite f g')) (centered T.1)
            (centered N.1).carrier)) :
    (∀ g', Function.Surjective fun t : g ⟶ g' => twoMor P C₀ (g := f ≫ g) V ≫ f ◁ t) ∧
      ∀ t : g ⟶ g, twoMor P C₀ (g := f ≫ g) V ≫ f ◁ t = twoMor P C₀ (g := f ≫ g) V → t = 𝟙 g := by
  have hN : ∀ {g' : j ⟶ vectObj P C₀}
      (N : CenteredBimod ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1 (labelProduct f g').1)
      (n : (centered N).carrier),
      Canon.IsCocontinuousLinear k (MonoidalRightAction.actionLeft
        (alg (labelProduct f g').1).carrier n) := fun N n =>
    ⟨((centered N).bimodule.right_actionLeft n).additive,
      ((centered N).bimodule.right_actionLeft n).linear,
      (centered N).preservesColimits_right' n⟩
  -- the composite of `V` with the whiskering by `f`, and its restriction
  have key : ∀ (g' : j ⟶ vectObj P C₀) (T : S.Two (X := j.val) (Y := (vectObj P C₀).val)
      ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g')),
      ∃ N : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))) (labelProduct f g'),
        twoMor P C₀ (g := f ≫ g) V ≫ f ◁ twoMor P C₀ T = twoMor P C₀ (g := f ≫ g') N ∧
          Nonempty (RightRestriction h (algComposition (labelComposite f g')) (centered T.1)
            (centered N.1).carrier) := by
    intro g' T
    obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ f T
    obtain ⟨N, hN', ⟨d⟩⟩ := Closure.exists_two_composite S V.1 Q.1 V.2 Q.2
    refine ⟨⟨N, hN'⟩, ?_, hR2 g' T Q ⟨N, hN'⟩ c d⟩
    rw [hQ]
    exact twoMor_comp P (M := V) (N := Q) (Q := ⟨N, hN'⟩) d
  refine ⟨fun g' s => ?_, fun t ht => ?_⟩
  · obtain ⟨N, rfl⟩ := exists_twoMor_eq P (C₀ := C₀) (g := f ≫ g') s
    obtain ⟨J, ⟨r⟩⟩ := hR1 g' N.1
    obtain ⟨N', hN', ⟨r'⟩⟩ := key g' ⟨centeredBack J, h₂ _⟩
    refine ⟨twoMor P C₀ ⟨centeredBack J, h₂ _⟩, hN'.trans (congrArg ((oneLabels P).cell C₀) ?_)⟩
    obtain ⟨r''⟩ := (congrArg (fun J' => Nonempty (RightRestriction h
      (algComposition (labelComposite f g')) J' (centered N'.1).carrier))
        (centered_centeredBack J)).mp ⟨r'⟩
    have := (centered N.1).isLocallyPresentable
    obtain ⟨Ψ, hΨe, hΨ, ⟨l⟩⟩ := exists_rightLinear_of_rightRestriction r'' r (hN N'.1) (hN N.1)
    exact @twoClass_eq_of_rightLinear k _ S A P h₃ S.obj_vect _ _ N' N Ψ hΨe l
      (isCocontinuousLinear_iff.2 hΨ)
  · obtain ⟨T, rfl⟩ := exists_twoMor_eq P (C₀ := C₀) t
    obtain ⟨N, hTN, ⟨r⟩⟩ := key g T
    obtain ⟨N₁, hN₁, ⟨r₁⟩⟩ := key g (regularTwo P C₀ g)
    have hreg : twoMor P C₀ (regularTwo P C₀ g) = 𝟙 g := twoMor_regular P
    rw [hreg, Bicategory.whiskerLeft_id, Category.comp_id] at hN₁
    have e : twoClass P N₁ = twoClass P N :=
      congrArg ((oneLabels P).cellHom C₀) ((hTN.symm.trans ht).trans hN₁).symm
    obtain ⟨e, -, -⟩ := Objects.isEquivalentTwo_of_twoClass_eq P e
    obtain ⟨F, hF⟩ := Invertible.areEquivalent_centered e
    let _ := (centered N.1).bimodule
    let _ := (centered N₁.1).bimodule
    let Φ := F.functor.toFunctor
    have : Φ.IsEquivalence := hF
    have hΦ : Canon.IsCocontinuousLinear k Φ := F.isCocontinuousLinear
    let _ : Φ.RightLinear (alg (labelProduct f g).1).carrier := F.functor.rightLinear
    refine hreg ▸ congrArg ((oneLabels P).cell C₀) ?_
    refine twoClass_eq_of_areEquivalent P h₃ T (regularTwo P C₀ g) ?_
    exact areEquivalent_of_rightRestriction
      (fun hG _ _ h => natTrans_ext_at_tensorUnit (isCocontinuousLinear_iff.2 hG) h)
      (r.map Φ hΦ) r₁


omit h₂ h₃ [h.functor.IsEquivalence] in
/-- Every right module category over a loop `f ≫ g'` restricts to a cell from `g` to `g'`. -/
theorem exists_rightRestriction_label (g' : j ⟶ vectObj P C₀)
    (N : CenteredBimod ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1 (labelProduct f g').1) :
    ∃ J : Canon.CenteredBimodule (alg ((oneLabels P).label C₀ g).1)
        (alg ((oneLabels P).label C₀ g').1),
      Nonempty (RightRestriction h (algComposition (labelComposite f g')) J
        (centered N).carrier) := by
  obtain ⟨e, he⟩ := exists_loopCentralIso (k := k) (labelProduct f g').1
  let M := centered N
  let N' : Canon.PresentableLinearCategory.{u, u, u + 1} k :=
    { carrier := M.carrier
      isLocallyPresentable := M.isLocallyPresentable }
  let _ : MonoidalRightAction (alg (labelProduct f g').1).carrier N'.carrier := M.rightAction
  exact @exists_rightRestriction _ _ _ _ _ _ _ _ h (algComposition (labelComposite f g')) N' _
    vect_symmetry e he
    (fun t => ⟨(M.bimodule.right_actionRight t).additive, (M.bimodule.right_actionRight t).linear,
      M.preservesColimits_right t⟩)
    (fun n => ⟨(M.bimodule.right_actionLeft n).additive, (M.bimodule.right_actionLeft n).linear,
      M.preservesColimits_right' n⟩)

end BraidedDualizability.AdjointOne

end
