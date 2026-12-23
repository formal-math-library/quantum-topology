import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedLabel

/-!
# Labels of a saddle over paths of frames from its planes

Paths of frames starting at the frames of the planes of a saddle give labels of its graphs: the
planes of the paths pushed by the shears onto the tangent planes, fading along the paths, with
given marks.  They are natural in the simplex.

## Main definitions

* `TangleGeneral.Higher.markedTurn w x`: a mark with the planes of a path of frames, as a label.
* `TangleGeneral.Higher.SaddleGraph.planeShift`: the shears onto the tangent planes.
* `TangleGeneral.Higher.SaddleGraph.planeLabel w x`: **the labels.**

## Main results

* `TangleGeneral.Higher.SaddleGraph.toSubmodule_planeLabel`: they lie over the normal planes.
* `TangleGeneral.Higher.SaddleGraph.planeLabel_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Labels (PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ}

/-- A mark with the planes of a path of frames, as a label. -/
def markedTurn (w : C(ExtSimplex l, Mark k n)) (x : C(ExtSimplex l, CapFrames k n)) :
    C(ExtSimplex l, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))) :=
  ⟨fun s ↦ ⟨((PUnit.unit, w s), (CapFrames.plane (x s)).1),
      (CapFrames.plane (x s)).2.2.trans (TangleGeneral.Labels.eq_basePoint toSubmodule_baseGrass)⟩,
    ((continuous_const.prodMk w.continuous).prodMk
      (continuous_subtype_val.comp (CapFrames.plane.continuous.comp x.continuous))).subtype_mk _⟩

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l)

/-- The shear from the plane onto the tangent plane at a point, less the identity. -/
def planeShift (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  euclidShift ((Γ.restSlope v s).comp (leftInverse (Γ.frame s)))

/-- The shears fading along the paths. -/
def planePush (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ⟨fun t ↦ 1 + (1 - (t : ℝ)) • Γ.planeShift v s, by fun_prop⟩

/-- They are injective. -/
theorem planePush_injective (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : I)
    (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (hx : Γ.planePush v s t x = 0) : x = 0 :=
  injective_shear (euclidShift_mul_self fun w ↦ by simp [Γ.leftInverse_restSlope]) _
    (hx.trans (map_zero _).symm)

/-- They end at the identity. -/
theorem planePush_one (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Γ.planePush v s 1 = 1 := by
  simp [planePush]

variable {q : Fin (k + (n + 1)) → ℕ} {J : ∀ i, IntSimplex (q i) l}

/-- The coordinates of a point. -/
def pointCoord (p : Γ.toGraph.Points J) : Fin (n + 1) → ℝ :=
  Γ.coord (fun i ↦ p.1.1 (Sum.inr i)) p.1.2

/-- They move continuously with the parameter. -/
theorem continuous_pointCoord :
    Continuous fun p : Γ.toGraph.Points J ↦ (Γ.pointCoord p, p.1.2.1) := by
  have hy : Continuous fun p : Γ.toGraph.Points J ↦ p.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.prodMk ?_ hy
  refine (Γ.contDiff_coord.continuous.comp
    ((continuous_pi fun i ↦ ((EuclideanSpace.proj (Sum.inr i) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk hy)).congr fun p ↦ ?_
  simp [pointCoord, toSimplex_val]

variable (w : C(ExtSimplex l, Mark k n)) (x : C(ExtSimplex l, CapFrames k n))

/-- **The labels.** -/
def planeLabel : C(Γ.toGraph.Points J,
    PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))) where
  toFun p := pushLabel (Γ.planePush (Γ.pointCoord p) p.1.2)
    (Γ.planePush_injective _ _) (Γ.planePush_one _ _) (markedTurn w x p.1.2)
  continuous_toFun := by
    have hs : Continuous fun p : Γ.toGraph.Points J ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hy : Continuous fun p : Γ.toGraph.Points J ↦ p.1.2.1 :=
      continuous_subtype_val.comp hs
    refine continuous_pushLabel ((markedTurn w x).continuous.comp hs) ?_
      (fun p ↦ Γ.planePush_injective _ _) fun p ↦ Γ.planePush_one _ _
    have hli : Continuous fun p : Γ.toGraph.Points J ↦ leftInverse (Γ.frame p.1.2) :=
      (Γ.contDiff_leftInverse_frame.continuous.comp hy).congr fun p ↦ by simp [toSimplex_val]
    have hR : Continuous fun p : Γ.toGraph.Points J ↦ Γ.restSlope (Γ.pointCoord p) p.1.2 :=
      (Γ.contDiff_restSlope.continuous.comp Γ.continuous_pointCoord).congr fun p ↦ by
        simp [toSimplex_val]
    have hN : Continuous fun p : Γ.toGraph.Points J ↦ Γ.planeShift (Γ.pointCoord p) p.1.2 :=
      continuous_const.clm_comp ((hR.clm_comp hli).clm_comp continuous_const)
    exact continuous_const.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hN.comp continuous_fst))

/-- **They lie over the normal planes** of the graphs. -/
theorem toSubmodule_planeLabel (hx : ∀ s, (x s).1 0 = Γ.frame s) (p : Γ.toGraph.Points J) :
    (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (Γ.planeLabel w x p)).toSubmodule =
      ((euclidVectorL (k + (n + 1))).comp (Γ.toGraph.tangentAt p)).rangeᗮ := by
  show (pushPlane (Γ.planePush (Γ.pointCoord p) p.1.2 0) (normalPlaneOf ((x p.1.2).2.1 0))
    fun v _ ↦ Γ.planePush_injective _ _ 0 v).toSubmodule = _
  rw [toSubmodule_pushPlane, toSubmodule_normalPlaneOf, Submodule.orthogonal_orthogonal,
    Graph.tangentAt, show Γ.toGraph.tangentMap _ = _ from
      Γ.tangentMap_toGraph (fun i ↦ p.1.1 (Sum.inr i)) p.1.2]
  congr 1
  have key : ∀ u, Γ.planePush (Γ.pointCoord p) p.1.2 0 (euclidVectorL _ ((x p.1.2).1 0 u)) =
      euclidVectorL _ (Γ.frame p.1.2 u + Γ.restSlope (Γ.pointCoord p) p.1.2 u) := fun u ↦ by
    simp [planePush, planeShift, hx, euclidShift_euclidVectorL,
      leftInverse_apply (Γ.injective_frame p.1.2)]
  ext y
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (key u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, key u⟩

/-- **Its path** is that of the frames, pushed by the shears. -/
theorem path_planeLabel (p : Γ.toGraph.Points J) (t : I) :
    (Γ.planeLabel w x p).1.2 t = pushPlane (Γ.planePush (Γ.pointCoord p) p.1.2 t)
      ((CapFrames.plane (x p.1.2)).1 t) fun v _ ↦ Γ.planePush_injective _ _ t v :=
  rfl

/-- At an untilted centre it is that of the frames. -/
theorem path_planeLabel_centre (p : Γ.toGraph.Points J)
    (hp : (fun i ↦ p.1.1 (Sum.inr i)) = Γ.centre p.1.2) (hT : Γ.restSlope 0 p.1.2 = 0) (t : I) :
    (Γ.planeLabel w x p).1.2 t = (CapFrames.plane (x p.1.2)).1 t := by
  have e : Γ.pointCoord p = 0 := by simp [pointCoord, hp, coord]
  refine (Γ.path_planeLabel w x p t).trans ?_
  refine pushPlane_of_fixed _ (fun v _ ↦ Γ.planePush_injective _ _ t v) fun v _ ↦ ?_
  simp [planePush, planeShift, e, hT, euclidShift]

/-- **The labels pull back.** -/
theorem planeLabel_spatial (f : Fin (m + 1) → Fin (l + 1)) {J' : ∀ i, IntSimplex (q i) m}
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (s : ExtSimplex m)
    (hv : v ∈ HigherTangle.fibre (Γ.toGraph.carrierIn J) (ExtSimplex.map f s))
    (hv' : v ∈ HigherTangle.fibre ((Γ.spatial f).toGraph.carrierIn J') s) :
    Γ.planeLabel w x ⟨(v, ExtSimplex.map f s), hv⟩ =
      (Γ.spatial f).planeLabel (w.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩)
        (x.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) ⟨(v, s), hv'⟩ := by
  have hcoord : Γ.pointCoord (J := J) ⟨(v, ExtSimplex.map f s), hv⟩ =
      (Γ.spatial f).pointCoord (J := J') ⟨(v, s), hv'⟩ := rfl
  have hpush : ∀ u, Γ.planePush u (ExtSimplex.map f s) = (Γ.spatial f).planePush u s :=
    fun u ↦ rfl
  exact pushLabel_congr ((hpush _).trans (by rw [hcoord]))
    (hA := Γ.planePush_injective _ _) (hA' := (Γ.spatial f).planePush_injective _ _)
    (h₁ := Γ.planePush_one _ _) (h₁' := (Γ.spatial f).planePush_one _ _) (Subtype.ext rfl)

end SaddleGraph

end TangleGeneral.Higher

end
