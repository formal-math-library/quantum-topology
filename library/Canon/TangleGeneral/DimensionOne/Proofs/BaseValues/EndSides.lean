import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.Labels.Proofs.CurveLabels
import Canon.TangleGeneral.Labels.Proofs.Poles

/-!
# The ends of a minimum on the two sides

The label of an end of a minimum, read as a path of unit vectors, follows the meridian from the
pole of that end to the start of the turn and then the turn. So on each side of the glued labels
moving the start to the pole gives a map to the labels of slices, which on the middle, the turns,
is exactly the label of the end. Maps out of the labels of slices into a Kan complex are the pairs
of maps out of the two sides.

## Main definitions

* `TangleGeneral.DimensionOne.endStart`: the pole of an end.
* `TangleGeneral.DimensionOne.turnsIso`: the turns are the middle of the glued labels.
* `TangleGeneral.DimensionOne.sideLabel b`: a side as labels of slices.

## Main results

* `TangleGeneral.DimensionOne.middle_sideLabel`: on the turns it is the label of the end.
* `TangleGeneral.DimensionOne.sideLabel_baseVertex`: the constant path is the label of the point.
* `TangleGeneral.DimensionOne.isWeakEquivalence_lift_pre_sideLabel`: pairs of maps on the sides.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed HigherCat
  CobordismLow Opposite
open Metric Module unitInterval HigherTangle TangleGeneral.Labels TangleGeneral.PathsTo
open TangleGeneral.Generation (Turn upward finrank_curveSpace)
open TangleGeneral.Generation.Curve (normalPlane toSubmodule_normalPlane)
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The pole of an end: upward on the side of the start of the turn, downward on the other. -/
def endStart (b : Bool) : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1 :=
  if b then upward 0 k else -upward 0 k

/-- The pole of an end is the vector of its turning. -/
theorem coe_endStart (b : Bool) :
    ((endStart b : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) = endSign b := by
  cases b <;> simp [endStart, endSign]

/-- The unit vectors of the turning at an end. -/
def endUnit : C((Turn 0 k × Bool) × I, sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :=
  ⟨fun q ↦ ⟨‖endLine q‖⁻¹ • endLine q,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (endLine_ne_zero q))⟩,
    ((continuous_endLine.norm.inv₀ fun q ↦ norm_ne_zero_iff.2 (endLine_ne_zero q)).smul
      continuous_endLine).subtype_mk _⟩

/-- The value of the unit vectors of the turning. -/
theorem coe_endUnit (q : (Turn 0 k × Bool) × I) :
    (endUnit q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) = ‖endLine q‖⁻¹ • endLine q :=
  rfl

/-- The turning ends upward. -/
theorem endUnit_one (p : Turn 0 k × Bool) : endUnit (p, 1) = upward 0 k := by
  refine Subtype.ext ?_
  rw [coe_endUnit, endLine_one]
  simp

/-- The hyperplanes of the turning are orthogonal to its unit vectors. -/
theorem orthHyperplane_endUnit (q : (Turn 0 k × Bool) × I) :
    orthHyperplane (finrank_curveSpace 0 k) (endUnit q) = normalPlane (endLine_ne_zero q) := by
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (orthHyperplane (finrank_curveSpace 0 k) (endUnit q)).2.1
    (normalPlane (endLine_ne_zero q)).2.1).2 ?_)
  refine (toSubmodule_orthHyperplane (finrank_curveSpace 0 k) (endUnit q)).trans
    (Eq.trans ?_ (toSubmodule_normalPlane (endLine_ne_zero q)).symm)
  rw [coe_endUnit, Submodule.span_singleton_smul_eq
    (Ne.isUnit (inv_ne_zero (norm_ne_zero_iff.2 (endLine_ne_zero q))))]

/-- The path of unit vectors of an end. -/
def endPath (p : Turn 0 k × Bool) : PathsTo (upward 0 k) :=
  ⟨⟨fun t ↦ endUnit (p, t), endUnit.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    endUnit_one p⟩

/-- **The label of an end, as a path of unit vectors.** -/
theorem slicedLabelsEquiv_endLabel (p : Turn 0 k × Bool) :
    (slicedLabelsEquiv 0 k (endLabel p)).1 = endPath p := by
  refine (Homeomorph.eq_symm_apply _).1 ?_
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  exact (endLabel_path p t).trans (orthHyperplane_endUnit (p, t)).symm

/-- The side of an end is inside the glued labels. -/
theorem startsIn_hemisphere_endStart_le (b : Bool) :
    startsIn (upward 0 k) (Sides.hemisphere (endStart b)) ≤ Sides.sidesUnion (upward 0 k) := by
  cases b
  · exact le_sup_right
  · exact le_sup_left

/-- The pole of an end is one of the two poles. -/
theorem singleton_endStart_subset (b : Bool) :
    ({endStart b} : Set (sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)) ⊆
      {upward 0 k, -upward 0 k} := by
  cases b <;> simp [endStart]

/-- The side of an end. -/
abbrev endSidePart (b : Bool) : (Sides.sidesSpace (upward 0 k)).Subcomplex :=
  Sides.side (upward 0 k) (endStart b)

/-- The middle is in the side of each end. -/
theorem middle_le_endSidePart (b : Bool) :
    Sides.middle (upward 0 k) ≤ endSidePart b := by
  cases b
  · exact Sides.middle_le_right _
  · exact Sides.middle_le_left _

/-- **The turns are the middle of the glued labels.** -/
def turnsIso : extComplex (Turn 0 k) ≅ (Sides.middle (upward 0 k) : SSet.{0}) :=
  { hom := extSing.map ⟨turnEquiv 0 k, (turnEquiv 0 k).continuous⟩
    inv := extSing.map ⟨(turnEquiv 0 k).symm, (turnEquiv 0 k).symm.continuous⟩
    hom_inv_id := by ext c x; exact ContinuousMap.ext fun s => (turnEquiv 0 k).symm_apply_apply _
    inv_hom_id := by ext c x; exact ContinuousMap.ext fun s => (turnEquiv 0 k).apply_symm_apply _ }
  ≪≫ Sides.partIso (upward 0 k) (Sides.startsIn_equator_le _)

/-- The paths starting at a pole of an end, as labels of slices. -/
def poleLabel : C(StartsAt (upward 0 k) {upward 0 k, -upward 0 k}, Slices.SlicedLabel 0 k 0) :=
  ⟨(slicedLabelsEquiv 0 k).symm, (slicedLabelsEquiv 0 k).symm.continuous⟩

/-- **A side as labels of slices**: the start moved to the pole of the side. -/
def sideLabel (b : Bool) :
    (endSidePart (k := k) b : SSet.{0}) ⟶ extComplex (Slices.SlicedLabel 0 k 0) :=
  (Sides.partIso (upward 0 k) (startsIn_hemisphere_endStart_le b)).inv ≫
    extSing.map (Sides.toPole (endStart b) (upward 0 k)) ≫
      extSing.map (startsAtIncl (singleton_endStart_subset b)) ≫ extSing.map poleLabel

/-- Moving the start of a turn to a pole gives the path of the end. -/
theorem toPole_turn (b : Bool) (γ : Turn 0 k)
    (h : (turnEquiv 0 k γ).1.start ∈ Sides.hemisphere (endStart b)) :
    (Sides.toPole (endStart b) (upward 0 k) ⟨(turnEquiv 0 k γ).1, h⟩).1 = endPath (γ, b) := by
  refine Subtype.ext (ContinuousMap.ext fun t => Subtype.ext ?_)
  have ht : -((1 : I) : ℝ) + (1 + (1 : I)) * (t : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Set.Icc.coe_one]
    ring
  change ((if _ then _ else _ : sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) = endUnit ((γ, b), t)
  rw [ht]
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · rw [if_pos (by linarith), Sides.meridianTrack, Sides.segmentTrack_apply,
      ContinuousMap.const_apply, coe_endStart, coe_endUnit, endLine, if_pos hle,
      Set.projIcc_of_mem zero_le_one (x := -(2 * (t : ℝ) - 1))
        ⟨by linarith, by linarith [t.2.1]⟩]
    refine congrArg (fun z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) => ‖z‖⁻¹ • z)
      ((add_comm _ _).trans (congrArg₂ (· + ·) (congrArg (· • _) ?_) ?_))
    · change -(2 * (t : ℝ) - 1) = 1 - 2 * t
      ring
    · refine congrArg₂ (· • ·) ?_ rfl
      change 1 - -(2 * (t : ℝ) - 1) = 2 * t
      ring
  · rw [if_neg (by linarith), coe_endUnit, endLine, if_neg hle, norm_eq_of_mem_sphere, inv_one,
      one_smul]
    rfl

/-- **On the turns a side is labelled as its end.** -/
theorem middle_sideLabel (b : Bool) :
    SSet.Subcomplex.homOfLE (middle_le_endSidePart (k := k) b) ≫ sideLabel b =
      turnsIso.inv ≫ extSing.map (endLabel.comp ((ContinuousMap.id (Turn 0 k)).prodMk
        (ContinuousMap.const _ b))) := by
  rw [← cancel_epi turnsIso.hom, Iso.hom_inv_id_assoc]
  refine SSet.hom_ext fun c => ConcreteCategory.hom_ext _ _ fun ρ =>
    ContinuousMap.ext fun s => ?_
  refine (slicedLabelsEquiv 0 k).symm_apply_eq.2 (Subtype.ext ?_)
  exact (toPole_turn b _ _).trans (slicedLabelsEquiv_endLabel (_, b)).symm

/-- **The constant path is the label of the framed point.** -/
theorem sideLabel_baseVertex :
    (sideLabel (k := k) true).app (op (SimplexCategory.mk 0)) (Sides.baseVertex (upward 0 k)) =
      ContinuousMap.const _ (Slices.pointLabel 0 k 0) := by
  refine ContinuousMap.ext fun s => (slicedLabelsEquiv 0 k).symm_apply_eq.2 (Subtype.ext ?_)
  have h : (slicedLabelsEquiv 0 k (Slices.pointLabel 0 k 0)).1 = PathsTo.refl (upward 0 k) := by
    refine (Homeomorph.eq_symm_apply _).1 ?_
    exact Subtype.ext (ContinuousMap.ext fun t => (orthHyperplane_upward 0 k).symm)
  refine Eq.trans ?_ h.symm
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  change (if _ then _ else _) = upward 0 k
  split_ifs
  · refine Subtype.ext ?_
    rw [Sides.meridianTrack, Sides.segmentTrack_apply, ContinuousMap.const_apply]
    change ‖(1 - _) • (upward 0 k : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) +
      _ • (upward 0 k : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))‖⁻¹ •
        ((1 - _) • (upward 0 k : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) +
          _ • (upward 0 k : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) = _
    rw [← add_smul, sub_add_cancel, one_smul, norm_eq_of_mem_sphere, inv_one, one_smul]
  · rfl

/-- **Maps out of the labels of slices are pairs of maps on the two sides.** -/
theorem isWeakEquivalence_lift_pre_sideLabel (E : SSet.{0}) [SSet.KanComplex E] :
    Canon.IsWeakEquivalence (lift ((pre (sideLabel (k := k) true)).app E)
      ((pre (sideLabel (k := k) false)).app E)) := by
  have hw : ∀ b, HigherCat.IsWeakEquivalence ((Sides.partIso (upward 0 k)
      (startsIn_hemisphere_endStart_le b)).inv ≫
        extSing.map (Sides.toPole (endStart b) (upward 0 k))) := fun b =>
    (isWeakEquivalence_of_isIso _).comp (Sides.isWeakEquivalence_toPole _ _)
  have h := Sides.isWeakEquivalence_lift_pre_poles (upward 0 k) (upward 0 k) (E := E)
    (hw true) (hw false) (singleton_endStart_subset true) (singleton_endStart_subset false)
  have e : IsIso (extSing.map (poleLabel (k := k))) :=
    ⟨extSing.map ⟨slicedLabelsEquiv 0 k, (slicedLabelsEquiv 0 k).continuous⟩,
      by ext c x; exact ContinuousMap.ext fun s => (slicedLabelsEquiv 0 k).apply_symm_apply _,
      by ext c x; exact ContinuousMap.ext fun s => (slicedLabelsEquiv 0 k).symm_apply_apply _⟩
  rw [show lift ((pre (sideLabel (k := k) true)).app E) ((pre (sideLabel (k := k) false)).app E) =
      (pre (extSing.map (poleLabel (k := k)))).app E ≫ lift _ _ from ?_]
  · exact ((Canon.IsWeakEquivalence.of_isIso _).pre_app).comp h
  · rw [comp_lift]
    simp only [← NatTrans.comp_app, ← pre_map, sideLabel]
    rfl

end TangleGeneral.DimensionOne
