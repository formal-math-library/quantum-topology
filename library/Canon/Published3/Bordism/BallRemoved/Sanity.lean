/-
Tests for cutting a ball out of a bordism.
-/
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.Links3.Manifold.EmbeddedBall
import Canon.Published3.Bordism.BallRemoved

/-!
# Tests for cutting a ball out of a bordism

* Every embedded ball can be cut out, and the bordism is the composite of the ball and of what
  remains.
* What remains is unique up to equivalence; if the bordism is connected it does not depend on the
  ball either, and it is connected again.
* A ball can be cut out of the sphere.
* The bordism itself does not remain: the centre of the ball is missing.
* The identification preserves orientation: the disc is no domain of the plane with the opposite
  orientation.
-/

namespace Published3.BallRemovedSanity

open BordismB Set
open scoped Manifold ContDiff

variable {m : ℕ} {N : ClosedOrientedManifold m} {W : BordismB (ClosedOrientedManifold.empty m) N}
  {b b' : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
  {V V' : BordismB (ClosedOrientedManifold.sphere m) N} {ι : V.carrier → W.carrier}
  {ι' : V'.carrier → W.carrier}

/-- Every embedded ball `b` can be cut out: `W` is the composite of the closed ball `b(D)` and of
the bordism `V` that remains. -/
theorem exists_isBallCutOut (hm : 0 < m) (hb : IsEmbeddedBall W.orientation b) :
    ∃ (B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (V : BordismB (ClosedOrientedManifold.sphere m) N) (κ : B.carrier → W.carrier)
      (ι : V.carrier → W.carrier), IsBallCutOut W b V ι ∧ range κ = b '' Metric.closedBall 0 1 ∧
        IsGluing B V W κ ι := by
  obtain ⟨B, V, κ, ι, hG, hι, hκ, hr, hin, hout⟩ := exists_isGluing_ball hm ⟨hb.2.1, hb.1, hb.2.2⟩
  exact ⟨B, V, κ, ι, ⟨hb, ⟨hι, hr⟩, hin, hout⟩, hκ, hG⟩

/-- What remains of a bordism without a ball is unique up to equivalence. -/
theorem equiv_of_isBallCutOut (h : IsBallCutOut W b V ι) (h' : IsBallCutOut W b V' ι') :
    V.Equiv V' :=
  h.2.1.1.equiv h'.2.1.1 (h.2.1.2.trans h'.2.1.2.symm)
    (fun z => (h.2.2.1 z).trans (h'.2.2.1 z).symm) fun y => (h.2.2.2 y).trans (h'.2.2.2 y).symm

/-- What remains of a connected bordism does not depend on the ball that is cut out, up to
equivalence. -/
theorem equiv_of_isBallCutOut_of_connectedSpace [ConnectedSpace W.carrier]
    (h : IsBallCutOut W b V ι) (h' : IsBallCutOut W b' V' ι') : V.Equiv V' := by
  have hint : IsPreconnected ((𝓡∂ (m + 1)).interior W.carrier) := by
    have := Manifold.connectedSpace_interior (J := 𝓡∂ (m + 1)) (F := W.carrier)
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨⟨hb, hbd, hbo⟩, ⟨hV, hr⟩, hin, hout⟩ := h
  have hi : ∀ {c : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier},
      IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ c → ∀ v, (𝓡∂ (m + 1)).IsInteriorPoint (c v) :=
    fun hc v => ((hc v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  obtain ⟨g, hgo, ⟨K, -, hKW, hgK⟩, hgb⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected W.orientation
      (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hint (fun x hx => hx)
      hbd hb hbo (hi hbd) h'.1.2.1 h'.1.1 h'.1.2.2 (hi h'.1.2.1)
  have hgV := hV.comp_diffeomorph g (hgo _)
  refine hgV.equiv h'.2.1.1 ?_ (fun z => ?_) fun y => ?_
  · rw [h'.2.1.2, range_comp, hr]
    refine (image_compl_eq g.bijective).trans (congrArg compl ?_)
    rw [← image_comp]
    exact image_congr fun v hv => hgb v (Metric.ball_subset_closedBall hv)
  · exact (congrArg g (hin z)).trans
      ((hgb _ (Metric.sphere_subset_closedBall (Subtype.prop z))).trans (h'.2.2.1 z).symm)
  · refine (congrArg g (hout y)).trans ((hgK _ fun hK => ?_).trans (h'.2.2.2 y).symm)
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKW hK)
      (outEnd_mem_boundary W y)

/-- What remains of a connected bordism is connected. -/
theorem connectedSpace_of_isBallCutOut (hm : 0 < m) [ConnectedSpace W.carrier]
    (h : IsBallCutOut W b V ι) : ConnectedSpace V.carrier :=
  IsPuncture.connectedSpace (i := b) hm
    ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, ι, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- A ball can be cut out of the sphere. -/
theorem exists_isBallCutOut_sphere (hm : 0 < m) :
    ∃ (b : EuclideanSpace ℝ (Fin (m + 1)) → (BordismB.sphere m).carrier)
      (V : BordismB (ClosedOrientedManifold.sphere m) (ClosedOrientedManifold.empty m))
      (ι : V.carrier → (BordismB.sphere m).carrier), IsBallCutOut (BordismB.sphere m) b V ι := by
  obtain ⟨b, hb⟩ := exists_isEmbeddedBall m.succ_pos (BordismB.sphere m).orientation
    (x := Classical.arbitrary _)
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 fun h => by
      have h' : _ ∈ (𝓡∂ (m + 1)).boundary (BordismB.sphere m).carrier := h
      rw [(BordismB.sphere m).boundary_eq] at h'
      rcases h' with ⟨p, -⟩ | ⟨p, -⟩ <;> exact isEmptyElim p.2)
  obtain ⟨-, V, -, ι, h, -⟩ := exists_isBallCutOut hm hb
  exact ⟨b, V, ι, h⟩

/-- The bordism itself does not remain when a ball is cut out: the centre of the ball is missing. -/
theorem not_surjective (h : IsBallCutOut W b V ι) : ¬ Function.Surjective ι := fun hs => by
  have h1 : b 0 ∈ range ι := hs (b 0)
  rw [h.2.1.2] at h1
  exact h1 ⟨0, Metric.mem_ball_self one_pos, rfl⟩

/-- The unit disc is a domain of the plane with its orientation only. -/
theorem not_isDomain_neg : IsDomain (Manifold.Orientation.euclidean 2) roundDisc roundDiscVal ∧
    ¬ IsDomain (-Manifold.Orientation.euclidean 2) roundDisc roundDiscVal := by
  refine ⟨⟨isSmoothDomain_roundDiscVal.injective, isSmoothDomain_roundDiscVal.contMDiff,
    isSmoothDomain_roundDiscVal.lift, preserves_roundDiscVal⟩, fun ⟨_, _, _, h⟩ => ?_⟩
  obtain ⟨x, -⟩ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ range roundDiscVal := by
    rw [range_roundDiscVal]
    exact Metric.mem_closedBall_self zero_le_one
  obtain ⟨A, hA, hA'⟩ := preserves_roundDiscVal x
  obtain ⟨B, hB, hB'⟩ := h x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

end Published3.BallRemovedSanity
