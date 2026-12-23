import Canon.TangleGeneral.Labels.Proofs.Invariance
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Labels of slices with a path of planes before them

A label of a slice is a plane with a path to the base plane in one more coordinate.  A path of
planes ending at the plane of a label may be put before the label.  So the labels and the pairs of
a label and a path ending at its plane are homotopy equivalent over the Grassmannian, and sliced
tangles are levelwise weakly equivalent to tangles with labels in these pairs.

## Main definitions

* `TangleGeneral.Slices.withPath`: a label with the constant path at its plane.
* `TangleGeneral.Slices.absorbPath`: the label with the path before it.

## Main results

* `TangleGeneral.Slices.isWeakEquivalence_absorbPath`: it acts as a levelwise weak equivalence.
-/

open CategoryTheory Opposite HigherTangle unitInterval

noncomputable section

namespace TangleGeneral.Slices

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}
  (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E)

/-- A label with the constant path at its plane. -/
def withPath : C(SlicedLabels ι B, Labels.PathSpace (slicedPlane ι B)) where
  toFun z := ⟨(z, ContinuousMap.const I (slicedPlane ι B z)), rfl⟩
  continuous_toFun := (continuous_id.prodMk
    (ContinuousMap.continuous_const'.comp (slicedPlane ι B).continuous)).subtype_mk _

/-- The constant path starts at the plane. -/
theorem pathStart_withPath (z : SlicedLabels ι B) :
    Labels.pathStart (slicedPlane ι B) (withPath ι B z) = slicedPlane ι B z :=
  rfl

/-- The paths before labels, in the larger space. -/
def includedTrack : C(Labels.PathSpace (slicedPlane ι B) × I, RealGrassmannian d E) :=
  (includePlane ι).comp ⟨fun w => w.1.1.2 w.2,
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd⟩

/-- The paths of the labels of pairs. -/
def innerPath : C(Labels.PathSpace (slicedPlane ι B) × I, RealGrassmannian d E) :=
  (labelPath ι B).comp ⟨fun w => (w.1.1.1, w.2),
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd⟩

/-- A path before a label ends where the path of the label starts. -/
theorem includedTrack_one (x : Labels.PathSpace (slicedPlane ι B)) :
    includedTrack ι B (x, 1) = innerPath ι B (x, 0) :=
  (congrArg (includePlane ι) x.2).trans x.1.1.2.1.symm

/-- A part of a path before a label, from a time on, followed by the path of the label. -/
def absorbFrom : C(I × Labels.PathSpace (slicedPlane ι B), SlicedLabels ι B) where
  toFun w := ⟨(w.2.1.2 w.1,
      (prependTrack (innerPath ι B) (includedTrack ι B) (includedTrack_one ι B)).curry
        (σ w.1, w.2)),
    (prependTrack_start (includedTrack_one ι B) _ _).trans
      (congrArg (fun t => includePlane ι (w.2.1.2 t)) (symm_symm w.1)),
    (prependTrack_end (includedTrack_one ι B) _ _).trans w.2.1.1.2.2⟩
  continuous_toFun := continuous_induced_rng.2
    (((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).eval continuous_fst).prodMk
      ((prependTrack (innerPath ι B) (includedTrack ι B)
        (includedTrack_one ι B)).curry.continuous.comp
          ((continuous_symm.comp continuous_fst).prodMk continuous_snd)))

/-- **The label with the whole path before it.** -/
def absorbPath : C(Labels.PathSpace (slicedPlane ι B), SlicedLabels ι B) :=
  (absorbFrom ι B).comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))

/-- The label with the path before it lies over the start of the path. -/
theorem slicedPlane_absorbPath (x : Labels.PathSpace (slicedPlane ι B)) :
    slicedPlane ι B (absorbPath ι B x) = Labels.pathStart (slicedPlane ι B) x :=
  rfl

/-- A constant path before a label makes the label wait. -/
theorem absorbPath_withPath (z : SlicedLabels ι B) :
    absorbPath ι B (withPath ι B z) = delayLabel ι B (0, z) := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  change prependTrack (innerPath ι B) (includedTrack ι B) (includedTrack_one ι B)
      ((σ 0, withPath ι B z), t) =
    prependTrack (labelPath ι B) (waitTrack ι B) (waitTrack_one ι B) ((σ 0, z), t)
  change (if _ then _ else _) = (if _ then _ else _)
  split_ifs
  · exact z.2.1.symm
  · rfl

/-- From a label with the whole path before it and a constant path to the pair itself, keeping the
start of the path: at a time the part of the path up to it is kept and the rest is put before the
label. -/
def absorbHomotopy :
    C(I × Labels.PathSpace (slicedPlane ι B), Labels.PathSpace (slicedPlane ι B)) where
  toFun w := ⟨(absorbFrom ι B w, ⟨fun t => w.2.1.2 (w.1 * t),
      w.2.1.2.continuous.comp (continuous_const.mul continuous_id)⟩), by
    change w.2.1.2 (w.1 * 1) = w.2.1.2 w.1
    rw [mul_one]⟩
  continuous_toFun := continuous_induced_rng.2 ((absorbFrom ι B).continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).eval
        ((continuous_fst.comp continuous_fst).mul continuous_snd))))

/-- The homotopy keeps the start of the path. -/
theorem pathStart_absorbHomotopy (v : I) (x : Labels.PathSpace (slicedPlane ι B)) :
    Labels.pathStart (slicedPlane ι B) (absorbHomotopy ι B (v, x)) =
      Labels.pathStart (slicedPlane ι B) x :=
  congrArg x.1.2 (mul_zero v)

/-- At the start of the homotopy the whole path is before the label. -/
theorem absorbHomotopy_zero (x : Labels.PathSpace (slicedPlane ι B)) :
    absorbHomotopy ι B (0, x) = withPath ι B (absorbPath ι B x) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => congrArg x.1.2 (zero_mul t)))

/-- At the end of the homotopy nothing is. -/
theorem absorbHomotopy_one (x : Labels.PathSpace (slicedPlane ι B)) :
    absorbHomotopy ι B (1, x) = x := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext x.2 (ContinuousMap.ext fun t => ?_)))
    (ContinuousMap.ext fun t => congrArg x.1.2 (one_mul t)))
  change prependTrack (innerPath ι B) (includedTrack ι B) (includedTrack_one ι B) ((σ 1, x), t) = _
  rw [symm_one, prependTrack_zero]
  rfl

variable {r e n : ℕ}

/-- **Putting paths before labels acts as a levelwise weak equivalence.** -/
theorem isWeakEquivalence_absorbPath (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labels.Labelled.map (a := Labels.pathStart (labelPlane r e n))
      (a' := labelPlane r e n)
      (absorbPath (inclTime r (e + n)) (basePoint r e (n + 1)))
      (slicedPlane_absorbPath _ _)).app K) :=
  Labels.Labelled.isWeakEquivalence_map_app _ _ (withPath _ _) (pathStart_withPath _ _)
    (absorbHomotopy _ _) (pathStart_absorbHomotopy _ _) (absorbHomotopy_zero _ _)
    (absorbHomotopy_one _ _)
    (delayLabel _ _) (fun v z => slicedPlane_delayLabel v z)
    (fun z => (absorbPath_withPath _ _ z).symm) delayLabel_one K

end TangleGeneral.Slices
