/-
The counit of paired central algebras in a presented space has a section after whiskering.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitRestrictions
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.PrTensor.Presentation.Proofs.AdjointOne.CompositeTransport

/-!
# A section of the whiskered counit of a pairing

Let `F` and `G` be 1-morphisms of a sub-4-category with all centred bimodule categories, paired by
an equivalence `h`. The category of `F` is a counit from the chosen composite of `G` and `F`, free
along both factors. The triangle identity of `BrTens` holds for presented composites of centred
bimodule categories, and horizontal composites at other presentations are carried to each other,
so the counit whiskered by `F` has a section, whatever the associator of the presented space is.

* `BraidedDualizability.AdjointOne.exists_counit_leftTriangle`: the counit and its triangle.
* `BraidedDualizability.AdjointOne.exists_counit_section`: the section.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] endofunctorMonoidalCategory CentralAlg.leftAction
  CentralAlg.rightAction

namespace BraidedDualizability.AdjointOne

variable {k : Type u} [Field k]

/-- A counit of paired central algebras at a given composite is free on the unit object along
both factors and, whiskered on the left, is the second leg of a triangle equal to the identity. -/
theorem exists_counit_leftTriangle {X Y : BrTensCat k} {F : CentralAlg X Y} {G : CentralAlg Y X}
    (h : Canon.CentralAlgebra.MopPairing (alg F) (alg G)) [h.functor.IsEquivalence]
    {Q : CentralAlg Y Y} (cQ : CentralAlg.Composite G F Q) :
    ∃ (V : CenteredBimod Q (CentralAlg.regular Y)) (m : V.carrier) (T : CentralAlg X Y)
      (cT : CentralAlg.Composite F Q T) (r : CentralAlg.Composite F (CentralAlg.regular Y) F)
      (P : CenteredBimod F T) (R : CenteredBimod T F),
      (cQ.balanced.functor.flip.obj (𝟙_ F.carrier) ⋙
          (MonoidalLeftAction.curriedAction Q.carrier V.carrier).flip.obj m).IsEquivalence ∧
        (cQ.balanced.functor.obj (𝟙_ G.carrier) ⋙
          (MonoidalLeftAction.curriedAction Q.carrier V.carrier).flip.obj m).IsEquivalence ∧
        Nonempty (CenteredBimod.HComposite (CenteredBimod.regular F) V cT r R) ∧
          Nonempty (CenteredBimod.Composite P R (CenteredBimod.regular F)) := by
  obtain ⟨P₁, -, ⟨cP⟩⟩ := Closure.exists_one_composite (⊤ : SubBrTens k) F G trivial trivial
  obtain ⟨T, -, ⟨cT⟩⟩ := Closure.exists_one_composite (⊤ : SubBrTens k) P₁ F trivial trivial
  obtain ⟨γ', hT⟩ := Canon.CentralAlgebraComposition.exists_areAssociated
    (algComposition cP) (algComposition cT) (algComposition cQ)
  obtain ⟨G₁, _, α₁, _, hG₁, hmid⟩ := h.exists_rightExtension (algComposition cP)
  obtain ⟨E, _, α, _, hE, hmid'⟩ := h.exists_leftExtension (algComposition cQ)
  obtain ⟨UC, ⟨nU⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    (Canon.CentralAlgebraComposition.leftUnit (alg F)) (algComposition cT) (h.unit G₁ α₁ hG₁)
    (alg F).identityBimodule
  obtain ⟨CV, ⟨nV⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition
    γ' (Canon.CentralAlgebraComposition.rightUnit (alg F)) (alg F).identityBimodule
    (h.counit E α hE)
  have hC := nonempty_centeredComposite_centeredBack
    (h.isComposite_leftWhiskerings G₁ α₁ hG₁ E α hE hmid hmid' hT
      (Canon.CentralAlgebraComposition.isLeftUnitor_leftUnit (alg F))
      (Canon.CentralAlgebraComposition.isRightUnitor_rightUnit (alg F)) nU nV)
  let eY := regularIso Y
  have pV := hcompBack (cC := compositeBack γ')
    (cD := compositeBack (C := F) (D := CentralAlg.regular Y) (T := F)
      (eY.compositionSnd (Canon.CentralAlgebraComposition.rightUnit (alg F))))
    (algComposition_compositeBack _) (algComposition_compositeBack _)
    (eY.horizontalTargetSnd nV)
  simp only [centeredBack_identityBimodule] at pV hC
  let a : G.carrier × F.carrier ⥤ (alg F).carrier :=
    (algComposition cQ).proj ⋙ E ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _ ⋙
      (evaluation (alg F).carrier (alg F).carrier).obj (𝟙_ (alg F).carrier)
  let i : a ≅ LevelOne.copairValue h :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _
  have := (MonoidalOpposite.unmopEquiv (alg F).carrier).isEquivalence_functor
  have : (h.functor ⋙ unmopFunctor (alg F).carrier).IsEquivalence :=
    inferInstanceAs
      (h.functor ⋙ (MonoidalOpposite.unmopEquiv (alg F).carrier).functor).IsEquivalence
  refine ⟨centeredBack (C := Q) (D := CentralAlg.regular Y) (eY.target (h.counit E α hE)),
    𝟙_ (alg F).carrier, T, _, _, _, _, ?_, ?_, ⟨pV⟩, hC⟩
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((LevelOne.copairValueFst h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (LevelOne.sectLUncurryIso cQ.balanced.functor _) _)
      this
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      ((LevelOne.copairValueSnd h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (LevelOne.sectRUncurryIso cQ.balanced.functor _) _)
      CategoryTheory.Equivalence.refl.isEquivalence_functor

open Reading LevelOne

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀}

/-- When `S` has every 1-morphism and every centred bimodule category, paired 1-morphisms have a
counit free along both factors whose whiskering on the left has a section. -/
theorem exists_counit_section
    (h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), S.one C)
    (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
    {f : i ⟶ j} {g : j ⟶ i}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    ∃ ε : g ≫ f ⟶ 𝟙 j, FreeOutOfFst ε ∧ FreeOutOfSnd ε ∧
      ∃ s : f ⟶ f ≫ g ≫ f, s ≫ f ◁ ε ≫ (Bicategory.rightUnitor f).hom = 𝟙 f := by
  obtain ⟨V, m, T, cT, r, U, R, hm₁, hm₂, ⟨pR⟩, ⟨cR⟩⟩ :=
    exists_counit_leftTriangle h (labelComposite g f)
  let V' : S.Two (X := j.val) (Y := j.val) ((oneLabels P).label C₀ (g ≫ f))
      ((oneLabels P).label C₀ (𝟙 j)) := ⟨V, h₂ V⟩
  let T' : S.One i.val j.val := ⟨T, h₁ T⟩
  let U' : S.Two ((oneLabels P).label C₀ f) T' := ⟨U, h₂ U⟩
  let R' : S.Two T' ((oneLabels P).label C₀ f) := ⟨R, h₂ R⟩
  have : IsSplitEpi (twoClass P R') := IsSplitEpi.mk'
    ⟨twoClass P U', (twoClass_composite P (M := U') (N := R')
      (Q := regularTwo P C₀ f) cR).trans (twoClass_regular P _)⟩
  obtain ⟨Q, ⟨pQ⟩, hQ⟩ := exists_whiskerLeft P C₀ f V'
  have hQe : IsSplitEpi (twoClass P Q) := isSplitEpi_twoClass_hcomposite P
    (C := (oneLabels P).label C₀ f) (D := (oneLabels P).label C₀ (g ≫ f))
    (E := T') (c := cT) (C' := (oneLabels P).label C₀ f)
    (D' := (oneLabels P).label C₀ (𝟙 j)) (E' := (oneLabels P).label C₀ f) (c' := r)
    (regularTwo P C₀ f) V' R' Q pR pQ
  have hs : twoMor P C₀ (f := f ≫ g ≫ f) (g := f ≫ 𝟙 j) Q = f ◁ twoMor P C₀ V' := hQ.symm
  have : IsSplitEpi (f ◁ twoMor P C₀ V') := by
    rw [← hs]
    obtain ⟨σ, hσ⟩ := hQe.exists_splitEpi.some
    exact IsSplitEpi.mk' ⟨(oneLabels P).cell C₀ σ, InducedCategory.Hom.ext hσ⟩
  exact ⟨twoMor P C₀ (f := g ≫ f) (g := 𝟙 j) V', ⟨V', m, rfl, hm₁⟩, ⟨V', m, rfl, hm₂⟩,
    (Bicategory.rightUnitor f).inv ≫ section_ (f ◁ twoMor P C₀ V'), by simp⟩

end BraidedDualizability.AdjointOne

end
