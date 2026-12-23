import Canon.TangleGeneral.Assembly.Proofs.RegularOrigin
import Canon.TangleGeneral.Glued.Proofs.Twisted.Evaluation

/-!
# The fibre of the values at the label of the origin

The value of a section at a vertex is that of its pullback along a map of bases at a vertex over
it.  So the value at the label of the origin of the section of a theory is, in the fibre there,
the section of its restriction to that label; when the reading at the label is a weak equivalence,
so is this map from the theories at the label to the fibre.

## Main definitions

* `TangleGeneral.Glued.fibreMap`: the map of fibres of a pullback.
* `TangleGeneral.regularToFibre C x`: theories at the label of the origin, in the fibre there.

## Main results

* `TangleGeneral.Glued.sectionSpaceRestrict_eval`: values of pulled back sections.
* `TangleGeneral.Glued.isIso_sectionEval`: over a point sections are the fibre.
* `TangleGeneral.regularReading_sectionEval`, `TangleGeneral.isWeakEquivalence_regularToFibre`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Slices (SlicedLabel labelPlane pointLabel)

noncomputable section

namespace TangleGeneral.Glued

variable {W W' S T : SSet.{0}} {π : W ⟶ T} {π' : W' ⟶ S} {b : W' ⟶ W} {a : S ⟶ T}

/-- The fibres of a pull back map to those of the map. -/
abbrev fibreMap (sq : IsPullback π' b a π) (y : S _⦋0⦌) :
    pullback π' (SSet.const (X := Δ[0]) y) ⟶ pullback π (SSet.const (X := Δ[0]) (a.app _ y)) :=
  pullback.map _ _ _ _ b (𝟙 _) a sq.w (by rw [Category.id_comp, SSet.const_comp])

/-- The fibres of a pull back are those of the map. -/
theorem isIso_fibreMap (sq : IsPullback π' b a π) (y : S _⦋0⦌) : IsIso (fibreMap sq y) := by
  have h := (IsPullback.of_hasPullback π' (SSet.const (X := Δ[0]) y)).paste_horiz sq.flip
  rw [SSet.const_comp] at h
  have e : fibreMap sq y = h.isoPullback.hom :=
    pullback.hom_ext (by simp [fibreMap, pullback.map, pullback.lift_fst])
      (by simp [fibreMap, pullback.map, pullback.lift_snd])
  rw [e]
  infer_instance

/-- **The value of a pulled back section** is the value of the section at the image. -/
theorem sectionSpaceRestrict_eval (sq : IsPullback π' b a π) (y : S _⦋0⦌) :
    sectionSpaceRestrict sq ≫ sectionEval π' y ≫ fibreMap sq y =
      sectionEval π (a.app _ y) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [fibreMap, pullback.map, Category.assoc, pullback.lift_fst, sectionEval,
    pullback.lift_fst_assoc]
  rw [← Category.assoc, ← Category.assoc, comp_evalAt, comp_evalAt, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, Category.assoc, sectionSpaceRestrict_ι,
    MonoidalClosed.uncurry_pre_app, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

/-- **Over a point sections are the fibre.** -/
theorem isIso_sectionEval (h : IsTerminal S) (π' : W' ⟶ S) (y : S _⦋0⦌) :
    IsIso (sectionEval π' y) := by
  obtain ⟨g, hg⟩ := exists_section_of_family π'
    (snd S (pullback π' (SSet.const (X := Δ[0]) y)) ≫ pullback.fst _ _) (h.hom_ext _ _)
  refine ⟨g, ?_, ?_⟩
  · refine (cancel_mono (sectionSpaceι π')).1 (MonoidalClosed.uncurry_injective ?_)
    have e : snd S (sectionSpace π') ≫ lift (SSet.const y) (𝟙 (sectionSpace π')) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (h.hom_ext _ _) (by simp)
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hg, whiskerLeft_snd_assoc,
      Category.id_comp, ← Category.id_comp (MonoidalClosed.uncurry (sectionSpaceι π')), ← e,
      Category.assoc]
    exact congrArg (snd S (sectionSpace π') ≫ ·)
      ((Category.id_comp _).symm.trans ((comp_sectionEval_fst π' y (𝟙 _)).trans
        (by rw [Category.id_comp])))
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, comp_sectionEval_fst, hg, lift_snd_assoc, Category.id_comp]

end TangleGeneral.Glued

namespace TangleGeneral

variable {k n : ℕ} (C : Local.Diagram (k + n + 1)) (x : HigherCat.NUpleSimplicialSpace.Obj C)

variable (k n) in
/-- The vertex of the label of the origin. -/
abbrev originVertex : (Descent.singularSpace (SlicedLabel 0 k n)) _⦋0⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const PUnit (pointLabel 0 k n)))).app (op ⦋0⦌)
    (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit))

/-- **Theories at the label of the origin, in the fibre of the values there.** -/
def regularToFibre : Descent.theories (truncatedBase C x) (originPlanes k n) ⟶
    pullback (pullback.snd (Descent.proj 0 (truncatedBase C x))
      (Descent.singPlanes (labelPlane 0 k n))) (SSet.const (X := Δ[0]) (originVertex k n)) :=
  Descent.reading _ _ ≫ Glued.sectionEval _ _ ≫
    Glued.fibreMap (Descent.isPullback_valueMap (π := originPlanes k n) (π' := labelPlane 0 k n)
      (truncatedBase C x) (ContinuousMap.const PUnit (pointLabel 0 k n)) fun _ ↦ rfl)
      (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit))

/-- **The value at the origin of the section of a theory** is that of its restriction. -/
theorem regularReading_sectionEval :
    Descent.reading (truncatedBase C x) (labelPlane 0 k n) ≫
        Glued.sectionEval _ (originVertex k n) = regularToPoint C x ≫ regularToFibre C x := by
  refine ((congrArg (Descent.reading _ _ ≫ ·) (Glued.sectionSpaceRestrict_eval
    (Descent.isPullback_valueMap (π := originPlanes k n) (π' := labelPlane 0 k n)
      (truncatedBase C x) (ContinuousMap.const PUnit (pointLabel 0 k n))
      fun _ ↦ rfl) _).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Descent.reading_restrictSections (truncatedBase C x) _ fun _ ↦ rfl).symm).trans
      (Category.assoc _ _ _))

/-- It is a weak equivalence when the reading at the point is one. -/
theorem isWeakEquivalence_regularToFibre
    (h : Canon.IsWeakEquivalence (Descent.reading (truncatedBase C x) (originPlanes k n))) :
    Canon.IsWeakEquivalence (regularToFibre C x) := by
  have hT : IsTerminal (Descent.singularSpace PUnit) :=
    IsTerminal.ofUniqueHom
      (fun A ↦ SSet.const (X := A) (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm
        (ContinuousMap.const _ PUnit.unit)))
      fun A m ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦
        ((TopCat.of PUnit).toSSetObjEquiv l).injective (ContinuousMap.ext fun _ ↦ rfl)
  have := Glued.isIso_fibreMap (Descent.isPullback_valueMap (π := originPlanes k n)
    (π' := labelPlane 0 k n) (truncatedBase C x) (ContinuousMap.const PUnit (pointLabel 0 k n))
      fun _ ↦ rfl)
      (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit))
  have := Glued.isIso_sectionEval hT
    (pullback.snd (Descent.proj 0 (truncatedBase C x)) (Descent.singPlanes (originPlanes k n)))
      (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit))
  exact h.comp ((Canon.IsWeakEquivalence.of_isIso _).comp (.of_isIso _))

end TangleGeneral
