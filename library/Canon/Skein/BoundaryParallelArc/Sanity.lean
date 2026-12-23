/-
Tests for the boundary-parallel-arc submodule of the skein module of a marked surface.
-/
import Canon.Skein.BoundaryParallelArc
import Canon.Lemmas.Skein.BoundaryParallel
import Canon.Lemmas.Skein.MarkedClasp
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.SlitHalfPlane
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the boundary-parallel-arc submodule

* Link with `Skein.boundaryParallelSubmodule`: the two submodules are equal.
* The form of the page: the submodule is the span of the classes of the links with an arc
  parallel to the boundary; it contains these classes and is the least submodule that does.
* First properties: it is a two-sided ideal of the skein algebra; it is zero without marked
  points; when `A ^ 4 = -1` it does not contain the unit, the class of the empty link.
* In the thickened half-plane with the marked points `(0, -1)` and `(0, 1)`: the class of the
  arc joining the two marked points belongs to the submodule, and it is not zero over the field
  with seven elements, so the submodule is not zero there; over the field with seventeen
  elements the unit is not in it.  With the four marked points `(0, ±1)`, `(0, ±2)`, the arc
  joining `(0, -2)` and `(0, 2)` belongs to it: the arc of the boundary under it passes through
  marked points.
* Arcs which are not parallel to the boundary.  An arc with a closed band clasped around it is
  in the submodule when taken alone, and the link with the clasp has no arc parallel to the
  boundary: the disc may not meet the rest of the link.  In the half-plane slit along a segment
  of its boundary line, the arc joining the two rays of the boundary is not parallel to the
  boundary, and when `A + A⁻¹ = 1` its class is not in the submodule: the submodule is smaller
  than the span of the classes of the links with an arc.
-/

namespace Skein.BoundaryParallelArcSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The link with `Skein.boundaryParallelSubmodule` and the form of the page -/

/-- **Link with `Skein.boundaryParallelSubmodule`.**  The boundary-parallel-arc submodule is
the submodule of the skein algebra of that name. -/
theorem eq_boundaryParallelSubmodule :
    boundaryParallelArcSubmodule o B R A = boundaryParallelSubmodule o B R A :=
  rfl

/-- **The form of the page.**  The boundary-parallel-arc submodule is the linear span of the
classes of the links that have an arc parallel to the boundary. -/
theorem eq_span_image :
    boundaryParallelArcSubmodule o B R A =
      Submodule.span R (MarkedSkeinModule.mk o R A ''
        {L : MarkedLink I B | L.HasBoundaryParallelArc}) := by
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨L, hL, rfl⟩
    exact ⟨L, hL, rfl⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨L, hL, rfl⟩

/-- The class of a link with an arc parallel to the boundary belongs to the submodule. -/
theorem mk_mem {L : MarkedLink I B} (h : L.HasBoundaryParallelArc) :
    MarkedSkeinModule.mk o R A L ∈ boundaryParallelArcSubmodule o B R A :=
  Submodule.subset_span ⟨L, h, rfl⟩

/-- The submodule is the least one that contains the classes of the links with an arc parallel
to the boundary. -/
theorem le_of_forall_mk_mem {N : Submodule R (MarkedSkeinModule o B R A)}
    (h : ∀ L : MarkedLink I B, L.HasBoundaryParallelArc → MarkedSkeinModule.mk o R A L ∈ N) :
    boundaryParallelArcSubmodule o B R A ≤ N := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨L, hL, rfl⟩
  exact h L hL

/-! ### First properties -/

/-- The submodule is a two-sided ideal of the skein algebra: the product of one of its elements
with any element of the algebra, on either side, belongs to it. -/
theorem mul_mem {x : MarkedSkeinModule o B R A} (hx : x ∈ boundaryParallelArcSubmodule o B R A)
    (y : MarkedSkeinModule o B R A) :
    y * x ∈ boundaryParallelArcSubmodule o B R A ∧
      x * y ∈ boundaryParallelArcSubmodule o B R A :=
  ⟨mul_mem_boundaryParallelSubmodule_left o R A y hx,
    mul_mem_boundaryParallelSubmodule_right o R A hx y⟩

/-- Without marked points the links have no arcs, and the submodule is zero. -/
theorem eq_bot_of_empty : boundaryParallelArcSubmodule o (∅ : Set F) R A = ⊥ :=
  boundaryParallelSubmodule_empty o R A

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the unit of the skein algebra, the
class of the empty link, does not belong to the submodule. -/
theorem one_notMem [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    (1 : MarkedSkeinModule o B R A) ∉ boundaryParallelArcSubmodule o B R A :=
  one_notMem_boundaryParallelSubmodule o R hA

end General

section HalfPlane

/-! ### The half-plane with marked points -/

/-- The semicircular band of scale `1` at height `z` in the half-plane with the two marked
points `(0, -1)` and `(0, 1)`, an arc that joins the two marked points, is parallel to the
boundary: the half-disc under the band lies between it and the boundary line. -/
theorem hasBoundaryParallelArc_arc (z : ℝ)
    (h : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => z) '' bandRect)) :
    MarkedLink.HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair) :=
  ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => z,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm, 0, -1, halfDisc 1 z, by simp,
    continuousOn_halfDisc one_pos z, injOn_halfDisc one_pos z, fun t _ => halfDisc_zero 1 z t,
    fun p _ hp => halfDisc_mem_boundary 1 z hp, image_halfDisc_inter one_pos z⟩

/-- **An arc joining two marked points.**  Over the field with seven elements, when
`A + A⁻¹ = 1` (as for `A = 3`), the class of the arc that joins the two marked points of the
half-plane belongs to the submodule and is not zero. -/
theorem mk_arc_mem_and_ne_zero (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) (z : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A
        (⟨_, isMarkedLink_arcBand_markedPair z⟩ : MarkedLink (𝓡∂ 2) markedPair) ∈
      boundaryParallelArcSubmodule halfPlaneOrientation markedPair (ZMod 7) A ∧
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A
      (⟨_, isMarkedLink_arcBand_markedPair z⟩ : MarkedLink (𝓡∂ 2) markedPair) ≠ 0 :=
  haveI : Fact (1 < 7) := ⟨by norm_num⟩
  ⟨mk_mem halfPlaneOrientation (ZMod 7) A (hasBoundaryParallelArc_arc z _),
    MarkedSkeinModule.mk_ne_zero halfPlaneOrientation (ZMod 7) hA _⟩

/-- Over the field with seven elements, when `A + A⁻¹ = 1`, the submodule of the half-plane
with two marked points is not zero. -/
theorem ne_bot_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    boundaryParallelArcSubmodule halfPlaneOrientation markedPair (ZMod 7) A ≠ ⊥ := fun hb => by
  obtain ⟨hm, hne⟩ := mk_arc_mem_and_ne_zero A hA 0
  rw [hb, Submodule.mem_bot] at hm
  exact hne hm

/-- Over the field with seventeen elements, when `A ^ 4 = -1` (as for `A = 2`), the unit of the
skein algebra of the half-plane with two marked points does not belong to the submodule. -/
theorem one_notMem_zmod_seventeen (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1) :
    (1 : MarkedSkeinModule halfPlaneOrientation markedPair (ZMod 17) A) ∉
      boundaryParallelArcSubmodule halfPlaneOrientation markedPair (ZMod 17) A :=
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  one_notMem halfPlaneOrientation (ZMod 17) A hA

/-- The hypotheses on `A` are met: `A = 3` satisfies `A + A⁻¹ = 1` in the field with seven
elements, and `A = 2` satisfies `A ^ 4 = -1` in the field with seventeen elements. -/
theorem exists_units :
    (∃ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) ∧
      ∃ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 :=
  ⟨⟨Units.mkOfMulEqOne 3 5 (by decide), by decide⟩,
    ⟨Units.mkOfMulEqOne 2 9 (by decide), by decide⟩⟩

/-- **The arc of the boundary may pass through marked points.**  In the half-plane with the
four marked points `(0, ±1)` and `(0, ±2)`, the semicircular band of scale `2`, an arc that
joins `(0, -2)` and `(0, 2)`, is parallel to the boundary, and its class belongs to the
submodule: the arc of the boundary line under it passes through `(0, -1)` and `(0, 1)`. -/
theorem mk_arc_two_mem (A : ℤˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation ℤ A
        (⟨_, isMarkedLink_arcBand_two_markedFour 0⟩ : MarkedLink (𝓡∂ 2) markedFour) ∈
      boundaryParallelArcSubmodule halfPlaneOrientation markedFour ℤ A :=
  mk_mem halfPlaneOrientation ℤ A
    ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => 0,
      ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
        fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
      (bandSystemSet_single _).symm, 0, -1, halfDisc 2 0, by simp,
      continuousOn_halfDisc two_pos 0, injOn_halfDisc two_pos 0, fun t _ => halfDisc_zero 2 0 t,
      fun p _ hp => halfDisc_mem_boundary 2 0 hp, image_halfDisc_inter two_pos 0⟩

/-! ### Arcs which are not parallel to the boundary -/

/-- **The disc may not meet the rest of the link.**  The descending band of the half-plane with
two marked points, an arc from height `1 / 2` over `(0, -1)` to height `-1 / 2` over `(0, 1)`:
alone it is parallel to the boundary and its class belongs to the submodule.  With a closed
band clasped around it, the link has no arc parallel to the boundary, although the two ends of
its arc lie on the boundary line: every disc between the arc and the boundary meets the closed
band. -/
theorem mk_descent_mem_and_not_hasBoundaryParallelArc_clasp (A : ℤˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation ℤ A
        (⟨_, isMarkedLink_arcBand_descent⟩ : MarkedLink (𝓡∂ 2) markedPair) ∈
        boundaryParallelArcSubmodule halfPlaneOrientation markedPair ℤ A ∧
      ¬ MarkedLink.HasBoundaryParallelArc
        (⟨_, isMarkedLink_arcBand_descent_union⟩ : MarkedLink (𝓡∂ 2) markedPair) :=
  ⟨mk_mem halfPlaneOrientation ℤ A
    ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun p => 1 / 2 - p.1,
      isMarkedLinkParam_arcBand_descent, (bandSystemSet_single _).symm, 0, -1,
      slopedHalfDisc fun t => 1 / 2 - t, by simp,
      continuousOn_slopedHalfDisc (continuous_const.sub continuous_id), injOn_slopedHalfDisc _,
      fun t _ => slopedHalfDisc_zero _ t, fun p _ hp => slopedHalfDisc_mem_boundary _ hp,
      image_slopedHalfDisc_inter _⟩,
    not_hasBoundaryParallelArc_arcBand_descent_union _⟩

open SlitHalfPlane in
/-- **An arc which is not parallel to the boundary.**  The half-plane slit along the segment of
its boundary line between `(0, -1/2)` and `(0, 1/2)` has two rays as boundary, with the marked
point `(0, -1)` on one and `(0, 1)` on the other.  The half-annulus around the slit is an arc
with an end over each marked point.  No disc lies between it and the boundary, and when
`A + A⁻¹ = 1` and the ground ring is not trivial (as for `A = 3` in the field with seven
elements), its class is not in the submodule: the submodule is smaller than the span of the
classes of the links with an arc. -/
theorem mk_spanLink_notMem {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (z : ℝ) :
    (∀ b ∈ marks, (b, z) ∈ (spanLink z).1) ∧ ¬ (spanLink z).HasBoundaryParallelArc ∧
      MarkedSkeinModule.mk SlitHalfPlane.orientation R A (spanLink z) ∉
        boundaryParallelArcSubmodule SlitHalfPlane.orientation marks R A :=
  ⟨fun _ hb => mk_mem_spanLink z hb, not_hasBoundaryParallelArc_spanLink z,
    SlitHalfPlane.mk_spanLink_notMem hA z⟩

end HalfPlane

end Skein.BoundaryParallelArcSanity
