import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Square.Triangles
import Canon.Other.Proofs.Lemmas.Skein.StripModel.SquareCut
import Mathlib.Analysis.Convex.PathConnected

/-!
# The ends of inverse images under the diagonal cut of the square

The model triangle and square are connected and the triangle is an ideal triangle. The ends of an
inverse image at level `0` lie over the diagonal, each over one end of the other piece, and those
at level `1` lie over the ends of the tangle of the square.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Skein.StripModel

open SmoothDisc Bigon

/-- The models are connected. -/
lemma connectedSpace_surface (b : Bool) : ConnectedSpace (surface b).carrier :=
  haveI : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)
  toClosedBall.symm.surjective.connectedSpace toClosedBall.symm.continuous

/-- The model triangle is an ideal triangle. -/
lemma isIdealTriangle_surface : (surface false).IsIdealTriangle := by
  classical
  refine ⟨⟨toClosedBall⟩, fun z hz => ?_, ?_⟩
  · refine SmoothDisc.mem_boundary_iff.2 ?_
    rcases mem_trianglePoints.1 hz with h | h | h <;>
      simp [h, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · show trianglePoints.card = 3
    rw [trianglePoints, Finset.card_eq_three]
    refine ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;>
      have := congrArg (fun w : SmoothDisc => w.val 0) h <;> norm_num at this

variable {γ : Tangle (surface true).punctured} {β : Fin 2 → Tangle (surface false).punctured}

/-- The level of an end is `0` or `1`. -/
lemma level_endPoint {b : Bool} {T : Tangle (surface b).punctured} (p : T.End) :
    (coordAt b (T.endPoint p).proj).1 = 0 ∨ (coordAt b (T.endPoint p).proj).1 = 1 :=
  isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary p.1 p.2)

/-- The coordinates of the projection of an end. -/
lemma coordAt_thickProj (k : Fin 2) (q : (surface false).punctured × ℝ) :
    coordAt true (squareGluing.thickProj k q) = halfSpot k (coordAt false q) :=
  coordAt_squareProj k q

/-- Two points with the same image are equal if they lie in one piece. -/
lemma thickProj_injective (k : Fin 2) : Function.Injective (squareGluing.thickProj k) :=
  fun q q' h => coordAt_injective false (halfSpot_injective k
    ((coordAt_thickProj k q).symm.trans ((congrArg (coordAt true) h).trans
      (coordAt_thickProj k q'))))

/-- An end over the ends of the other piece has level `0`. -/
lemma level_eq_zero_of_thickProj_eq {k k' : Fin 2} (hk : k ≠ k')
    {q q' : (surface false).punctured × ℝ}
    (h : squareGluing.thickProj k q = squareGluing.thickProj k' q') :
    (coordAt false q).1 = 0 := by
  have e := congrArg Prod.fst ((coordAt_thickProj k q).symm.trans
    ((congrArg (coordAt true) h).trans (coordAt_thickProj k' q')))
  have h0 := (coordAt_mem (b := false) q).1.1
  have h0' := (coordAt_mem (b := false) q').1.1
  simp only [halfSpot] at e
  fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | (simp [halfSign] at e; linarith)

/-- An end at level `0` lies over an end of the other piece. -/
lemma exists_partner (hβ : squareGluing.IsPreimage γ β) {k k' : Fin 2} (hk : k ≠ k')
    (p : (β k).End) (h0 : (coordAt false ((β k).endPoint p).proj).1 = 0) :
    ∃ p' : (β k').End, squareGluing.thickProj k ((β k).endPoint p).proj =
      squareGluing.thickProj k' ((β k').endPoint p').proj := by
  obtain ⟨a, ha, hv⟩ := (isBand_bandOf (β k)).vertical p.1 p.2
  set c := frameCoord false ((β k).endPoint p) with hc
  have hc2 : c.2 = (0, 0, a) := hv
  have hmem := ((Set.ext_iff.1 (isPreimage_squareGluing_iff.1 hβ k) c).1
    (mem_image_of_mem _ ((β k).endPoint_mem_support p))).2
  set c' : Spot × Spot := ((0, -c.1.2.1, c.1.2.2), (0, 0, a))
  have hs : halfSign k' = -halfSign k := by
    fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | simp [halfSign]
  have hstrip : c'.1 ∈ stripSet false :=
    ⟨⟨le_rfl, zero_le_one⟩, fun e => absurd (show (0 : ℝ) = 1 from e) zero_ne_one,
      fun e => absurd e (by simp)⟩
  have hlev : c.1.1 = 0 := h0
  have e : halfCoord k' c' = halfCoord k c := by
    refine Prod.ext ?_ ?_
    · simp [halfCoord, halfSpot, c', hs, hlev]
    · show halfVec k' c'.2 = halfVec k c.2
      rw [hc2, halfVec_apply, halfVec_apply]
      simp [c']
  obtain ⟨f, hf, hfc⟩ := (Set.ext_iff.1 (isPreimage_squareGluing_iff.1 hβ k') c').2
    ⟨hstrip, e ▸ hmem⟩
  obtain ⟨p', rfl⟩ := (β k').exists_endPoint_of_mem_support hf
    (isBoundaryPoint_iff.2 (.inl (by
      show (frameCoord false f).1.1 = 0
      rw [hfc])))
  refine ⟨p', coordAt_injective true ?_⟩
  refine (coordAt_thickProj k _).trans (Eq.trans ?_ (coordAt_thickProj k' _).symm)
  exact (congrArg Prod.fst e).symm.trans
    (congrArg (fun q : Spot × Spot => halfSpot k' q.1) hfc.symm)

/-- An end at level `1` lies over an end of the tangle of the square. -/
lemma exists_outer_end (hβ : squareGluing.IsPreimage γ β) (k : Fin 2) (p : (β k).End)
    (h1 : (coordAt false ((β k).endPoint p).proj).1 = 1) :
    ∃ q : γ.End, squareGluing.thickProj k ((β k).endPoint p).proj = (γ.endPoint q).proj := by
  have hf : squareGluing.framedProj k ((β k).endPoint p) ∈ γ.support :=
    (hβ k).subset ((β k).endPoint_mem_support p)
  obtain ⟨q, hq⟩ := γ.exists_endPoint_of_mem_support hf (isBoundaryPoint_iff.2 (by
    show (coordAt true (squareGluing.thickProj k ((β k).endPoint p).proj)).1 = 0 ∨
      (coordAt true (squareGluing.thickProj k ((β k).endPoint p).proj)).1 = 1
    rw [coordAt_thickProj]
    show (1 + halfSign k * _) / 2 = 0 ∨ (1 + halfSign k * _) / 2 = 1
    rw [h1]
    fin_cases k <;> simp [halfSign]))
  exact ⟨q, (congrArg (·.proj) hq).symm⟩

end Canon.Skein.StripModel
