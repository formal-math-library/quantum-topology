/-
Tests for links with an arc parallel to the boundary and for the reduction map.
-/
import Canon.Published2.MarkedSkein.Reduced
import Canon.Skein.MarkedSkein.Sanity
import Canon.Skein.ReducedSkein.Sanity

/-!
# Tests for links with an arc parallel to the boundary and for the reduction map

* Arcs parallel to the boundary: the half-circle over the boundary line of the half-plane is one,
  also when it passes over other marked points; the empty link, a closed link, an arc clasped by a
  closed band and an arc between two different boundary lines have none; stacking keeps them.
* The reduction map: it is the universal homomorphism that kills the links with such an arc; it is
  onto, with the span of these links as its kernel; it is a bijection when no point is marked, and
  it is neither injective nor zero in the examples.
-/

namespace Published2.MarkedSkeinReducedSanity

open scoped Manifold ContDiff
open Set Skein MarkedSkein HalfPlaneBand

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- The notion is the one by which the library defines its reduced skein algebra. -/
theorem hasBoundaryParallelArc_iff (L : MarkedLink I B) :
    HasBoundaryParallelArc L ↔ L.HasBoundaryParallelArc :=
  Iff.rfl

/-- A link with an arc parallel to the boundary has ends: it meets the boundary of the thickened
surface. -/
theorem inter_boundary_nonempty {L : MarkedLink I B} (h : HasBoundaryParallelArc L) :
    (L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)).Nonempty :=
  MarkedSkeinSanity.inter_boundary_nonempty_of_hasBoundaryParallelArc h

/-- The empty link has no arc parallel to the boundary, and without marked points no link has. -/
theorem not_hasBoundaryParallelArc :
    ¬HasBoundaryParallelArc (MarkedLink.empty I B) ∧
      ∀ L : MarkedLink I (∅ : Set F), ¬HasBoundaryParallelArc L :=
  ⟨MarkedSkeinSanity.not_hasBoundaryParallelArc_empty,
    MarkedSkeinSanity.not_hasBoundaryParallelArc_of_empty⟩

/-- An arc parallel to the boundary stays one when another link is put above it or below it. -/
theorem hasBoundaryParallelArc_stack {L : MarkedLink I B} (h : HasBoundaryParallelArc L)
    (K : MarkedLink I B) :
    HasBoundaryParallelArc (L.stack K) ∧ HasBoundaryParallelArc (K.stack L) :=
  MarkedSkeinSanity.hasBoundaryParallelArc_stack h K

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (B)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The reduction map is onto. -/
theorem reduction_surjective : Function.Surjective (reduction o B R A) :=
  ReducedSkeinSanity.proj_surjective o B R A

/-- The elements that the reduction map kills are the combinations of links with an arc parallel
to the boundary. -/
theorem reduction_eq_zero_iff (x : MarkedSkeinModule o B R A) :
    reduction o B R A x = 0 ↔
      x ∈ Submodule.span R
        {y | ∃ L : MarkedLink I B, HasBoundaryParallelArc L ∧ y = MarkedSkeinModule.mk o R A L} :=
  ReducedSkeinSanity.proj_eq_zero_iff o B R A x

/-- **Universal property**: a homomorphism of algebras that kills the links with an arc parallel
to the boundary factors through the reduction map, in one way only. -/
theorem existsUnique_comp_reduction {C : Type*} [Ring C] [Algebra R C]
    (f : MarkedSkeinModule o B R A →ₐ[R] C)
    (hf : ∀ L : MarkedLink I B, HasBoundaryParallelArc L → f (MarkedSkeinModule.mk o R A L) = 0) :
    ∃! g : ReducedSkeinAlgebra o B R A →ₐ[R] C, g.comp (reduction o B R A) = f := by
  have hker : ∀ x ∈ boundaryParallelIdeal o B R A, f x = 0 := fun x hx => by
    have hle : boundaryParallelSubmodule o B R A ≤ LinearMap.ker f.toLinearMap :=
      Submodule.span_le.2 fun _ ⟨L, hL, hy⟩ => hy ▸ hf L hL
    exact hle hx
  refine ⟨Ideal.Quotient.liftₐ (boundaryParallelIdeal o B R A) f hker,
    Ideal.Quotient.liftₐ_comp (boundaryParallelIdeal o B R A) f hker, fun g hg => ?_⟩
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := reduction_surjective B o R A y
  exact DFunLike.congr_fun hg x

/-- When no point is marked the reduction map is a bijection. -/
theorem reduction_bijective_of_empty : Function.Bijective (reduction o (∅ : Set F) R A) :=
  ReducedSkeinSanity.proj_bijective_of_empty o R A

/-- The reduction map sends the class of the empty link to `1`, and the class of a stack of two
links to the product of their classes, the lower link first. -/
theorem reduction_mk_stack (L₁ L₂ : MarkedLink I B) :
    reduction o B R A (MarkedSkeinModule.mk o R A (MarkedLink.empty I B)) = 1 ∧
      reduction o B R A (MarkedSkeinModule.mk o R A (L₁.stack L₂)) =
        reduction o B R A (MarkedSkeinModule.mk o R A L₁) *
          reduction o B R A (MarkedSkeinModule.mk o R A L₂) :=
  ⟨rfl, (ReducedSkeinSanity.proj_mk_mul_proj_mk o B R A L₁ L₂).symm⟩

end General

section HalfPlane

/-- In the half-plane with the marked points `(0, ±1)` the half-circle between them is parallel to
the boundary line. -/
theorem hasBoundaryParallelArc_halfCircle (z : ℝ) :
    HasBoundaryParallelArc (MarkedSkeinSanity.arcLink z) :=
  MarkedSkeinSanity.hasBoundaryParallelArc_arcLink z

/-- With four marked points `(0, ±1)`, `(0, ±2)` the half-circle between the outer two is parallel
to the boundary line, although two marked points lie between its ends. -/
theorem hasBoundaryParallelArc_outer
    (h : IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect)) :
    HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedFour) :=
  (MarkedSkeinSanity.mk_arcBand_two_mem 1 h).1

/-- A closed band is not an arc: it has no arc parallel to the boundary. -/
theorem not_hasBoundaryParallelArc_loop : ¬HasBoundaryParallelArc MarkedSkeinSanity.loopLink :=
  MarkedSkeinSanity.not_hasBoundaryParallelArc_loopLink

/-- The descending half-circle is parallel to the boundary line when it is alone. -/
theorem hasBoundaryParallelArc_hook : HasBoundaryParallelArc MarkedSkeinSanity.hookLink :=
  (MarkedSkeinSanity.not_hasBoundaryParallelArc_claspLink ℤ 1).1

/-- The rest of the link can be in the way: the descending half-circle is no longer parallel to the
boundary line when a closed band is clasped around it. -/
theorem not_hasBoundaryParallelArc_clasped
    (h : IsMarkedLink (𝓡∂ 2) markedPair
      ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪ halfPlaneBall '' standardAnnulus)) :
    ¬HasBoundaryParallelArc (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair) :=
  not_hasBoundaryParallelArc_arcBand_descent_union h

/-- The reduction map is not injective: over the field with seven elements the half-circle is not
zero in the skein algebra when `A + A⁻¹ = 1`, but it is zero in the reduced one. -/
theorem reduction_halfCircle (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A (MarkedSkeinSanity.arcLink 0) ≠ 0 ∧
      reduction halfPlaneOrientation markedPair (ZMod 7) A
        (MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A (MarkedSkeinSanity.arcLink 0)) = 0 :=
  ⟨(MarkedSkeinSanity.boundaryParallelSubmodule_ne_bot A hA).1,
    ReducedSkeinSanity.proj_mk_eq_zero _ _ _ _ (hasBoundaryParallelArc_halfCircle 0)⟩

end HalfPlane

section Slit

open SlitHalfPlane

/-- An arc that is not parallel to the boundary: the half-plane is slit along a segment of its
boundary line, and the arc joins the two rays that are left. -/
theorem not_hasBoundaryParallelArc_spanLink (z : ℝ) : ¬HasBoundaryParallelArc (spanLink z) :=
  SlitHalfPlane.not_hasBoundaryParallelArc_spanLink z

/-- The reduction map keeps this arc, over the field with seven elements when `A + A⁻¹ = 1`. -/
theorem reduction_spanLink_ne_zero (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) (z : ℝ) :
    reduction SlitHalfPlane.orientation marks (ZMod 7) A
      (MarkedSkeinModule.mk SlitHalfPlane.orientation (ZMod 7) A (spanLink z)) ≠ 0 :=
  have : Fact (1 < 7) := ⟨by norm_num⟩
  (ReducedSkeinSanity.proj_mk_spanLink_ne_zero hA z).1

end Slit

end Published2.MarkedSkeinReducedSanity
