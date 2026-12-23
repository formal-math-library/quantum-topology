import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifferenceNatural
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanLoops

/-!
# Naturality of the classes given by loops

The class of a span given by loops on the boundary is natural in the target: composing the loops
with the loops of a class of maps of targets is composing the class with the constant spans of
that class.

## Main results

* `Canon.StableHomotopy.loopSpanClass_comp`: naturality in the target.
* `Canon.StableHomotopy.loopSpanClass_difference`: the class of a difference of loops is the
  difference of the classes.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum PositivitySpan

variable {X : RestrictionData} {E F T T' : Spectrum}

/-- The collapse of the loops to the span of paths is natural in the spectrum. -/
theorem loopsToPathSpan_naturality (φ : E ⟶ F) :
    boundaryOnly.map (gammaTwistFunctor.map (loopMap φ)) ≫ loopsToPathSpan F =
      loopsToPathSpan E ≫ pathSpan.map φ :=
  PositivitySpan.hom_ext ((Category.id_comp _).trans (trivialBorelMap_comp _ _).symm)
    ((gammaTwistFunctor.map_comp _ _).symm.trans ((congrArg gammaTwistFunctor.map
      (Spectrum.Hom.ext rfl : loopMap φ ≫ fibreBoundary (𝟙 F) ≫ fibreNullPath (𝟙 F) =
        (fibreBoundary (𝟙 E) ≫ fibreNullPath (𝟙 E)) ≫ pathsMap φ)).trans
      (gammaTwistFunctor.map_comp _ _)))
    ((Category.id_comp _).trans (trivialMap_comp_hom φ _).symm)

/-- The constant paths are natural in the spectrum. -/
theorem constantToPathSpan_naturality (φ : E ⟶ F) :
    (constantFunctor gammaTwistFunctor).map φ ≫ constantToPathSpan F =
      constantToPathSpan E ≫ pathSpan.map φ :=
  PositivitySpan.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((gammaTwistFunctor.map_comp _ _).symm.trans ((congrArg gammaTwistFunctor.map
      (Spectrum.Hom.ext rfl : φ ≫ F.constPaths = E.constPaths ≫ pathsMap φ)).trans
      (gammaTwistFunctor.map_comp _ _)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The class of loops is natural in the target. -/
theorem loopSpanClass_comp (h : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop))
    (w : HomotopyClasses T T') :
    loopSpanClass (h ≫ loopTwistClasses.map w) =
      loopSpanClass h ≫ constantClasses.map w := by
  let Q := spanEquivalences.Q
  let L := loopTwistClasses ⋙ boundaryOnlyClasses
  let μ : ∀ E : Spectrum, L.obj (stableEquivalences.Q.obj E) ⟶
      constantClasses.obj (stableEquivalences.Q.obj E) := fun E =>
    Q.map (loopsToPathSpan E) ≫
      (Localization.Construction.wIso (constantToPathSpan E) (constantToPathSpan_mem E)).inv
  have hL : ∀ {E F : Spectrum} (φ : E ⟶ F), L.map (stableEquivalences.Q.map φ) =
      Q.map (boundaryOnly.map (gammaTwistFunctor.map (loopMap φ))) := fun φ =>
    (congrArg boundaryOnlyClasses.map
      (show loopTwistClasses.map (stableEquivalences.Q.map φ) = (borelEquivalences TwoGroup).Q.map
        (gammaTwistFunctor.map (loopMap φ)) from Category.id_comp _)).trans (Category.id_comp _)
  let τ : L ⟶ constantClasses :=
    Localization.Construction.natTransExtension
      { app := μ
        naturality := fun E F φ => by
          change L.map (stableEquivalences.Q.map φ) ≫ μ F =
            μ E ≫ constantClasses.map (stableEquivalences.Q.map φ)
          rw [hL, show constantClasses.map (stableEquivalences.Q.map φ) =
            Q.map ((constantFunctor gammaTwistFunctor).map φ) from Category.id_comp _]
          let iE := Localization.Construction.wIso (constantToPathSpan E) (constantToPathSpan_mem E)
          let iF := Localization.Construction.wIso (constantToPathSpan F) (constantToPathSpan_mem F)
          have h₁ := (Q.map_comp _ _).symm.trans
            ((congrArg Q.map (loopsToPathSpan_naturality φ)).trans (Q.map_comp _ _))
          have h₂ : Q.map ((constantFunctor gammaTwistFunctor).map φ) ≫ iF.hom =
              iE.hom ≫ Q.map (pathSpan.map φ) := (Q.map_comp _ _).symm.trans
            ((congrArg Q.map (constantToPathSpan_naturality φ)).trans (Q.map_comp _ _))
          show Q.map _ ≫ Q.map (loopsToPathSpan F) ≫ iF.inv =
            (Q.map (loopsToPathSpan E) ≫ iE.inv) ≫ Q.map _
          rw [reassoc_of% h₁, Category.assoc]
          refine congrArg (_ ≫ ·) ?_
          exact (Iso.comp_inv_eq iF).2 (((Category.assoc _ _ _).trans
            ((congrArg (iE.inv ≫ ·) h₂).trans (Iso.inv_hom_id_assoc iE _))).symm) }
  have hτ : ∀ E, τ.app (stableEquivalences.Q.obj E) = μ E :=
    fun E => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) E
  have nat := τ.naturality w
  erw [hτ, hτ] at nat
  refine (congrArg (fun u => Q.map (toBoundaryOnly X) ≫ u ≫ μ T')
    (boundaryOnlyClasses.map_comp h _)).trans ?_
  refine (congrArg (Q.map (toBoundaryOnly X) ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (boundaryOnlyClasses.map h ≫ ·) nat).trans (Category.assoc _ _ _).symm))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The class of a difference of loops is the difference of the classes. -/
theorem loopSpanClass_imageDifference
    (h h' : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop)) :
    loopSpanClass (imageDifference (U := (borelEquivalences TwoGroup).Q.obj X.boundary)
        keepsSquaresLoopTwist h h') =
      spanDifference (loopSpanClass h) (loopSpanClass h') := by
  let u := imagePair (U := (borelEquivalences TwoGroup).Q.obj X.boundary) keepsSquaresLoopTwist h h'
  refine (loopSpanClass_comp (T := T.prod T) (T' := T) u (classDelta T)).trans ?_
  refine congrArg (· ≫ _) (image_ext keepsSquaresConstant ?_ ?_)
  · exact ((loopSpanClass_comp (T := T.prod T) (T' := T) u _).symm.trans
      (congrArg loopSpanClass (imagePair_fst keepsSquaresLoopTwist h h'))).trans
        (imagePair_fst keepsSquaresConstant _ _).symm
  · exact ((loopSpanClass_comp (T := T.prod T) (T' := T) u _).symm.trans
      (congrArg loopSpanClass (imagePair_snd keepsSquaresLoopTwist h h'))).trans
        (imagePair_snd keepsSquaresConstant _ _).symm

/-- The class of the difference of two classes of maps to the twist of the loops is the difference
of their classes. -/
theorem loopSpanClass_difference
    (h h' : BorelHomotopyClasses X.boundary (gammaTwistFunctor.obj T.loop)) :
    loopSpanClass (twistDifference h h') = spanDifference (loopSpanClass h) (loopSpanClass h') :=
  (congrArg loopSpanClass (twistDifference_loop h h')).trans (loopSpanClass_imageDifference h h')

end StableHomotopy

end Canon

end
