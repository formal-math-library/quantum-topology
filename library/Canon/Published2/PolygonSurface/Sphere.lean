import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The closed surface of genus zero is the sphere

The polygon surface `ClosedSurface 0` is the closed unit disc of the complex plane with its boundary
circle collapsed to one point.  This file gives its homeomorphism with the sphere `ℂ ∪ {∞}`.

## Main definitions

* `Published2.PolygonSurface.sphereHomeomorph`: the homeomorphism of `ClosedSurface 0` onto
  `OnePoint ℂ`.
-/

namespace Published2.PolygonSurface

open Set Topology

/-- In genus `0` two points of the closed disc are glued exactly when they are equal or both lie on
the boundary circle. -/
private theorem mk_eq_mk_iff (x y : Canon.Skein.Disc) :
    Quotient.mk (ClosedSurface.gluing 0) x = Quotient.mk (ClosedSurface.gluing 0) y ↔
      x = y ∨ ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1 := by
  have h : ∀ x : Canon.Skein.Disc, ¬ ‖(x : ℂ)‖ < 1 ↔ ‖(x : ℂ)‖ = 1 := fun x =>
    ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 x.2) (not_lt.1 h), fun h => by simp [h]⟩
  have e : ∀ z : ℂ, Canon.Skein.polygonEdgeCode 0 z = none := fun z => by
    simp [Canon.Skein.polygonEdgeCode]
  rw [Quotient.eq, Setoid.ker_def, Canon.Skein.polygonCode, Canon.Skein.polygonCode, e, e, ← h,
    ← h]
  split_ifs with hx hy hy
  · simp [hx, Subtype.ext_iff]
  · simp only [hx, not_true_eq_false, false_and, or_false, false_iff]
    rintro rfl
    exact hy hx
  · simp only [hy, not_true_eq_false, and_false, or_false, false_iff]
    rintro rfl
    exact hx hy
  · simp [hx, hy]

/-- In genus `0` a point of the open disc is glued to no other point. -/
private theorem mk_ball_eq_mk_iff (z : Metric.ball (0 : ℂ) 1) (x : Canon.Skein.Disc) :
    Quotient.mk (ClosedSurface.gluing 0) ⟨z, Metric.ball_subset_closedBall z.2⟩ =
      Quotient.mk (ClosedSurface.gluing 0) x ↔ (z : ℂ) = x := by
  rw [mk_eq_mk_iff, Subtype.ext_iff]
  exact or_iff_left fun h => (mem_ball_zero_iff.1 z.2).ne h.1

/-- The open disc is an open subset of the closed surface of genus `0`. -/
private theorem isOpenEmbedding_mk : IsOpenEmbedding fun z : Metric.ball (0 : ℂ) 1 =>
    Quotient.mk (ClosedSurface.gluing 0) ⟨z, Metric.ball_subset_closedBall z.2⟩ := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _))
    (fun z w h => Subtype.ext ((mk_ball_eq_mk_iff z _).1 h)) fun U hU => ?_
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  convert (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap U hU).preimage
    (continuous_subtype_val (p := (· ∈ Metric.closedBall (0 : ℂ) 1)))
  ext x
  exact exists_congr fun z => and_congr_right fun _ => mk_ball_eq_mk_iff z x

/-- The open disc is the complement of one point in the closed surface of genus `0`. -/
private theorem range_mk : range (fun z : Metric.ball (0 : ℂ) 1 =>
    Quotient.mk (ClosedSurface.gluing 0) ⟨z, Metric.ball_subset_closedBall z.2⟩) =
      {Quotient.mk _ ⟨1, by simp⟩}ᶜ := by
  ext p
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  constructor
  · rintro ⟨z, hz⟩ h
    have h1 := mem_ball_zero_iff.1 z.2
    rw [(mk_ball_eq_mk_iff z _).1 (hz.trans h), norm_one] at h1
    exact lt_irrefl 1 h1
  · intro h
    have hx : ‖(x : ℂ)‖ ≠ 1 := fun hx => h ((mk_eq_mk_iff _ _).2 (Or.inr ⟨hx, norm_one⟩))
    exact ⟨⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 x.2).lt_of_ne hx)⟩, rfl⟩

/-- The closed surface of genus `0` is the sphere `ℂ ∪ {∞}`: in this homeomorphism the boundary
circle of the disc, which is glued to one point, corresponds to `∞`, and the point
`z / √(1 + |z|²)` of the open disc corresponds to the point `z` of the plane.

See more: standard textbooks
Convention: among the radial homeomorphisms of the open disc onto the plane, the one of Mathlib, `Homeomorph.unitBall`, is used. -/
noncomputable def sphereHomeomorph : ClosedSurface 0 ≃ₜ OnePoint ℂ :=
  have : T2Space (ClosedSurface 0) := Canon.Skein.ClosedSurface.t2Space 0
  have : CompactSpace (ClosedSurface 0) := Quotient.compactSpace
  (OnePoint.equivOfIsEmbeddingOfRangeEq (Quotient.mk _ ⟨1, by simp⟩)
    (fun z => Quotient.mk _ ⟨Homeomorph.unitBall z, Metric.ball_subset_closedBall
      (Homeomorph.unitBall z).2⟩)
    (isOpenEmbedding_mk.isEmbedding.comp Homeomorph.unitBall.isEmbedding)
    ((Homeomorph.unitBall.surjective.range_comp _).trans range_mk)).symm

end Published2.PolygonSurface
