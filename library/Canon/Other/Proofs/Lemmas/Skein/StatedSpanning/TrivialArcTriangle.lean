import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.PlaneTangle
import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.SideChart
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcValue
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Arcs that return to the same side of an ideal triangle

On a punctured bordered surface a vertically framed embedded arc over a half plane chart has the
value of a small arc if its higher end comes later along the edge and `-A³` times this value,
`A = u²`, if it comes earlier. The punctured ideal triangle, and every surface diffeomorphic to it,
has such a chart around each arc with both ends on one side.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.mk_returningArc_of_precedes`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open BigonSkeinAlgebra (capValue)
open SmoothDisc

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- A single vertically framed embedded arc of a marked surface is an upright arc. -/
lemma Tangle.IsVerticalArc.isUprightArc {α : Tangle S.punctured} (h : α.IsVerticalArc) :
    α.IsUprightArc :=
  ⟨h.1, h.2.1, fun i => (h.2.2 i).2, fun i => (h.2.2 i).1⟩

namespace StatedSkeinAlgebra

variable {ψ : EuclideanHalfSpace 2 → S.punctured} {α : StatedTangle S.punctured} {p q : α.End}

/-- An arc over a chart whose higher end is `p` has the value of a small arc if `p` follows `q` on
the edge, and `-u⁶` times this value otherwise. -/
lemma mk_verticalArc (hS : S.IsPuncturedBordered)
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) (hα : α.IsVerticalArc)
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range ψ)
    (hpq : (α.endPoint q).height < (α.endPoint p).height) :
    (S.BoundaryPrecedes ((α.endPoint q).proj.1 : S.carrier) (α.endPoint p).proj.1 →
      mk S.puncturedOrientation u α = capValue u (α.state p) (α.state q) • 1) ∧
    (S.BoundaryPrecedes ((α.endPoint p).proj.1 : S.carrier) (α.endPoint q).proj.1 →
      mk S.puncturedOrientation u α =
        (-(u : R) ^ 6 * capValue u (α.state p) (α.state q)) • 1) := by
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary p.1 p.2)
    (hr p.1 _ (endTime_mem p.2))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint (α.isTangleBand.end_boundary q.1 q.2)
    (hr q.1 _ (endTime_mem q.2))
  have hm : ∀ z, HasMarkedCircle (ψ (edgePoint z)) := fun z => hS.2 _
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 (hψ.isBoundaryPoint_edgePoint z))
  have hmk := mk_uprightArc (u := u) hψ hα.isUprightArc hr hpq hv hw
  simp only [edgePoint_val] at hmk
  have hv' : (α.endPoint p).proj.1 = ψ (edgePoint v) := hv.symm
  have hw' : (α.endPoint q).proj.1 = ψ (edgePoint w) := hw.symm
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hv', hw', hψ.boundaryPrecedes_iff (hm _)] at h
  · rw [hmk, if_pos (by simpa using h)]
  · rw [hmk, if_neg (by simpa using h.le)]

end StatedSkeinAlgebra

namespace DiscTangle

/-- The boundary edge of a point of the punctured triangle lies in one of the sides. -/
lemma exists_triangleSide_of_sameBoundaryEdge {z : (discSurface trianglePoints).punctured}
    (hz : (𝓡∂ 2).IsBoundaryPoint z) :
    ∃ k, ∀ e, SameBoundaryEdge z e → e.1 ∈ triangleSide k := by
  set E := connectedComponentIn ((𝓡∂ 2).boundary (discSurface trianglePoints).punctured) z
  have hc : ∀ i : Fin 2, ContinuousOn
      (fun e : (discSurface trianglePoints).punctured => SmoothDisc.val e.1 i) E :=
    fun i => ((PiLp.continuous_apply 2 _ i).comp continuous_val_coe).continuousOn
  have hnorm : ∀ e ∈ E, SmoothDisc.val e.1 0 ^ 2 + SmoothDisc.val e.1 1 ^ 2 = 1 := fun e he =>
    (SmoothDisc.norm_eq_one_iff _).1 (isBoundaryPoint_iff.1
      (connectedComponentIn_subset ((𝓡∂ 2).boundary (discSurface trianglePoints).punctured) z he))
  have hzE : z ∈ E := mem_connectedComponentIn hz
  have key : ∀ (i : Fin 2) (A : Set _), A ⊆ E → IsPreconnected A → z ∈ A →
      (∀ e ∈ A, SmoothDisc.val e.1 i ≠ 0) → ∀ e ∈ A,
        (SmoothDisc.val z.1 i < 0 ↔ SmoothDisc.val e.1 i < 0) := fun i A hA hAp hzA h0 e he => by
    have hmid : ∀ a ∈ A, ∀ b ∈ A, SmoothDisc.val a.1 i < 0 → SmoothDisc.val b.1 i < 0 :=
      fun a ha b hb hn => by
        by_contra hb'
        obtain ⟨c, hcA, hc0⟩ := hAp.intermediate_value ha hb ((hc i).mono hA)
          ⟨hn.le, not_lt.1 hb'⟩
        exact h0 c hcA hc0
    exact ⟨hmid z hzA e he, hmid e he z hzA⟩
  have hy : ∀ e ∈ E, SmoothDisc.val e.1 1 ≠ 0 := fun e he h => by
    have h1 : SmoothDisc.val e.1 0 ^ 2 = 1 := by simpa [h] using hnorm e he
    refine e.2 (mem_trianglePoints.2 ?_)
    rcases sq_eq_one_iff.1 h1 with h0 | h0
    · exact .inr (.inl (plane_ext (by simpa using h0) (by simpa using h)))
    · exact .inl (plane_ext (by simpa using h0) (by simpa using h))
  have hsy := key 1 E subset_rfl isPreconnected_connectedComponentIn hzE hy
  rcases lt_or_ge (SmoothDisc.val z.1 1) 0 with hn | hn
  · exact ⟨0, fun e he => ⟨hnorm e he, (hsy e he).1 hn⟩⟩
  have hpos : ∀ e ∈ E, 0 < SmoothDisc.val e.1 1 := fun e he =>
    lt_of_le_of_ne (not_lt.1 fun h => hn.not_gt ((hsy e he).2 h)) (hy e he).symm
  have hx : ∀ e ∈ E, SmoothDisc.val e.1 0 ≠ 0 := fun e he h => by
    have h1 : SmoothDisc.val e.1 1 ^ 2 = 1 := by simpa [h] using hnorm e he
    refine e.2 (mem_trianglePoints.2 (.inr (.inr (plane_ext (by simpa using h) ?_))))
    rcases sq_eq_one_iff.1 h1 with h0 | h0
    · simpa using h0
    · linarith [hpos e he]
  have hsx := key 0 E subset_rfl isPreconnected_connectedComponentIn hzE hx
  rcases lt_or_ge (SmoothDisc.val z.1 0) 0 with hn' | hn'
  · exact ⟨2, fun e he => ⟨hnorm e he, (hsx e he).1 hn', hpos e he⟩⟩
  · exact ⟨1, fun e he => ⟨hnorm e he,
      lt_of_le_of_ne (not_lt.1 fun h => hn'.not_gt ((hsx e he).2 h)) (hx e he).symm, hpos e he⟩⟩

/-- A surface diffeomorphic to the punctured triangle has a chart that covers the interior and
the edge of a given boundary point. -/
lemma exists_chart_edge_of_triangle
    {Φ : (discSurface trianglePoints).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : IsOrientationPreserving (discSurface trianglePoints).puncturedOrientation
      S.puncturedOrientation Φ) {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧
      ∀ y, (𝓡∂ 2).IsInteriorPoint y ∨ SameBoundaryEdge x y → y ∈ range ψ := by
  obtain ⟨k, hk⟩ := exists_triangleSide_of_sameBoundaryEdge
    ((isBoundaryPoint_diffeomorph Φ.symm x).2 hx)
  obtain ⟨ψ, hψ, hrange⟩ := exists_chart_triangleSide k
  refine ⟨Φ ∘ ψ, hψ.map hΦ, fun y hy => ?_⟩
  have hlt : (𝓡∂ 2).IsInteriorPoint y → ‖SmoothDisc.val (Φ.symm y).1‖ < 1 := fun h =>
    lt_of_le_of_ne (SmoothDisc.norm_val_le _) fun e =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h
        ((isBoundaryPoint_diffeomorph Φ.symm y).1 (isBoundaryPoint_iff.2 e))
  obtain ⟨w, hw⟩ := hrange (Φ.symm y) (hy.imp hlt fun h => hk _ (h.map Φ.symm))
  exact ⟨w, by simp [hw]⟩

end DiscTangle

namespace StatedSkeinAlgebra

variable {Φ : (discSurface trianglePoints).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
  {α : StatedTangle S.punctured} {p q : α.End}

/-- In a surface diffeomorphic to the punctured triangle the shadow of an arc with ends on one
edge lies in the range of a chart. -/
private lemma exists_chart_of_precedes
    (hΦ : IsOrientationPreserving (discSurface trianglePoints).puncturedOrientation
      S.puncturedOrientation Φ) (hα : α.IsVerticalArc) (hne : p ≠ q)
    (h : SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1) :
    ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range ψ := by
  obtain ⟨ψ, hψ, hr⟩ := DiscTangle.exists_chart_edge_of_triangle hΦ
    (α.isTangleBand.end_boundary p.1 p.2)
  refine ⟨ψ, hψ, fun i t ht => hr _ ?_⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  iterate 2
    right
    obtain ⟨j, b⟩ := p
    obtain ⟨j', b'⟩ := q
    obtain rfl := hα.isUprightArc.arc_eq i j
    obtain rfl := hα.isUprightArc.arc_eq i j'
    have hi : SameBoundaryEdge (α.endPoint (i, b)).proj.1 (α.endPoint (i, b)).proj.1 :=
      mem_connectedComponentIn (α.isTangleBand.end_boundary i b)
    cases b <;> cases b' <;> first | exact absurd rfl hne | exact hi | exact h
  exact .inl (α.isTangleBand.arc_interior i t ht')

/-- A vertically framed embedded arc with both ends on one edge of a surface diffeomorphic to the
punctured triangle is `-u⁶` times a small arc with its signs if its higher end `p` comes first:
`0` for equal signs, `-u⁵` for `(+, -)` and `u` for `(-, +)`. -/
theorem mk_returningArc_of_precedes (hS : S.IsPuncturedBordered)
    (hΦ : IsOrientationPreserving (discSurface trianglePoints).puncturedOrientation
      S.puncturedOrientation Φ) (hα : α.IsVerticalArc)
    (hpq : (α.endPoint q).height < (α.endPoint p).height)
    (hb : S.BoundaryPrecedes ((α.endPoint p).proj.1 : S.carrier) (α.endPoint q).proj.1) :
    mk S.puncturedOrientation u α = (-(u : R) ^ 6 * capValue u (α.state p) (α.state q)) • 1 := by
  obtain ⟨ψ, hψ, hr⟩ := exists_chart_of_precedes hΦ hα (fun e => lt_irrefl _ (e ▸ hpq))
    (sameBoundaryEdge_of_boundaryPrecedes hb)
  exact (mk_verticalArc hS hψ hα hr hpq).2 hb

end StatedSkeinAlgebra

end Canon.Skein

end
