/-
The counit of a pairing into the vector spaces is universal, from its restrictions.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.MateComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Assembly
import Canon.BraidedDualizability.Invertible.Proofs.Morita
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Reflection
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.RestrictionMap
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.RestrictionUnique
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.LoopClass

/-!
# Universality of a counit from restrictions

Let `f` be a 1-morphism into the vector spaces, paired with `g`, and `V` a cell from `g ≫ f` to the
identity. If every left module category over `g ≫ f'` restricts to a cell from `f'` to `f`, and
every such cell restricts the composite of its whiskering by `g` with `V`, then `t ↦ g ◁ t ≫ V` is
onto, and only the identity fixes `V`.

* `BraidedDualizability.AdjointOne.universal_counit_of_restrictions`: the universality.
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
  {i : (oneLabels P).Bicat C₀} {f : i ⟶ vectObj P C₀} {g : vectObj P C₀ ⟶ i}
  (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
    (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence]
  (V : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
    ((oneLabels P).label C₀ (g ≫ f)) ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))))

include h₂ h₃

/-- A cell into the identity of the vector spaces whose restrictions exist and are read by
whiskering is a universal counit. -/
theorem universal_counit_of_restrictions
    (hR1 : ∀ (f' : i ⟶ vectObj P C₀)
      (N : CenteredBimod (labelProduct g f').1
        ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1),
      ∃ J : Canon.CenteredBimodule (alg ((oneLabels P).label C₀ f').1)
          (alg ((oneLabels P).label C₀ f).1),
        Nonempty (Restriction h (algComposition (labelComposite g f')) J (centered N).carrier))
    (hR2 : ∀ (f' : i ⟶ vectObj P C₀)
      (T : S.Two (X := i.val) (Y := (vectObj P C₀).val) ((oneLabels P).label C₀ f')
        ((oneLabels P).label C₀ f))
      (Q : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        (labelProduct g f') (labelProduct g f))
      (N : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        (labelProduct g f') ((oneLabels P).label C₀ (𝟙 (vectObj P C₀)))),
      CenteredBimod.HComposite (regularTwo P C₀ g).1 T.1 (labelComposite g f') (labelComposite g f)
          Q.1 →
        CenteredBimod.Composite Q.1 V.1 N.1 →
          Nonempty (Restriction h (algComposition (labelComposite g f')) (centered T.1)
            (centered N.1).carrier)) :
    (∀ f', Function.Surjective fun t : f' ⟶ f => g ◁ t ≫ twoMor P C₀ (f := g ≫ f) V) ∧
      ∀ t : f ⟶ f, g ◁ t ≫ twoMor P C₀ (f := g ≫ f) V = twoMor P C₀ (f := g ≫ f) V → t = 𝟙 f := by
  have hN : ∀ {f' : i ⟶ vectObj P C₀}
      (N : CenteredBimod (labelProduct g f').1
        ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1) (n : (centered N).carrier),
      Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight
        (alg (labelProduct g f').1).carrier n) := fun N n =>
    ⟨((centered N).bimodule.left_actionRight n).additive,
      ((centered N).bimodule.left_actionRight n).linear,
      (centered N).preservesColimits_left' n⟩
  -- the composite of the whiskering by `g` with `V`, and its restriction
  have key : ∀ (f' : i ⟶ vectObj P C₀) (T : S.Two (X := i.val) (Y := (vectObj P C₀).val)
      ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ f)),
      ∃ N : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
        (labelProduct g f') ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))),
        g ◁ twoMor P C₀ T ≫ twoMor P C₀ (f := g ≫ f) V = twoMor P C₀ (f := g ≫ f') N ∧
          Nonempty (Restriction h (algComposition (labelComposite g f')) (centered T.1)
            (centered N.1).carrier) := by
    intro f' T
    obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ g T
    obtain ⟨N, hN', ⟨d⟩⟩ := Closure.exists_two_composite S Q.1 V.1 Q.2 V.2
    refine ⟨⟨N, hN'⟩, ?_, hR2 f' T Q ⟨N, hN'⟩ c d⟩
    rw [hQ]
    exact twoMor_comp P (M := Q) (N := V) (Q := ⟨N, hN'⟩) d
  refine ⟨fun f' s => ?_, fun t ht => ?_⟩
  · obtain ⟨N, rfl⟩ := exists_twoMor_eq P (C₀ := C₀) (f := g ≫ f') s
    obtain ⟨J, ⟨r⟩⟩ := hR1 f' N.1
    obtain ⟨N', hN', ⟨r'⟩⟩ := key f' ⟨centeredBack J, h₂ _⟩
    refine ⟨twoMor P C₀ ⟨centeredBack J, h₂ _⟩, hN'.trans (congrArg ((oneLabels P).cell C₀) ?_)⟩
    obtain ⟨r''⟩ := (congrArg (fun J' => Nonempty (Restriction h
      (algComposition (labelComposite g f')) J' (centered N'.1).carrier))
        (centered_centeredBack J)).mp ⟨r'⟩
    have := (centered N.1).isLocallyPresentable
    obtain ⟨Ψ, hΨe, hΨ, ⟨l⟩⟩ := exists_leftLinear_of_restriction r'' r (hN N'.1) (hN N.1)
    exact @twoClass_eq_of_leftLinear k _ S A P h₃ S.obj_vect _ _ N' N Ψ hΨe l
      (isCocontinuousLinear_iff.2 hΨ)
  · obtain ⟨T, rfl⟩ := exists_twoMor_eq P (C₀ := C₀) t
    obtain ⟨N, hTN, ⟨r⟩⟩ := key f T
    obtain ⟨N₁, hN₁, ⟨r₁⟩⟩ := key f (regularTwo P C₀ f)
    have hreg : twoMor P C₀ (regularTwo P C₀ f) = 𝟙 f := twoMor_regular P
    rw [hreg, Bicategory.whiskerLeft_id, Category.id_comp] at hN₁
    have e : twoClass P N₁ = twoClass P N :=
      congrArg ((oneLabels P).cellHom C₀) ((hTN.symm.trans ht).trans hN₁).symm
    obtain ⟨e, -, -⟩ := Objects.isEquivalentTwo_of_twoClass_eq P e
    obtain ⟨F, hF⟩ := Invertible.areEquivalent_centered e
    let _ := (centered N.1).bimodule
    let _ := (centered N₁.1).bimodule
    let Φ := F.functor.toFunctor
    have : Φ.IsEquivalence := hF
    have hΦ : Canon.IsCocontinuousLinear k Φ := F.isCocontinuousLinear
    let _ : Φ.LeftLinear (alg (labelProduct g f).1).carrier := F.functor.leftLinear
    refine hreg ▸ congrArg ((oneLabels P).cell C₀) ?_
    refine twoClass_eq_of_areEquivalent P h₃ T (regularTwo P C₀ f) ?_
    exact areEquivalent_of_restriction
      (fun hG _ _ h => natTrans_ext_at_tensorUnit (isCocontinuousLinear_iff.2 hG) h)
      (r.map Φ hΦ) r₁

end BraidedDualizability.AdjointOne

end
