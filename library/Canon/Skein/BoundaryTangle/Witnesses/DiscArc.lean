/-
Vertical bands over two arcs of the disc with the same ends are isotopic.
-/
import Canon.Lemmas.Skein.DiscArc.Convex
import Canon.Skein.BoundaryTangle.Witnesses.DiscBand

/-!
# Vertical bands over arcs of the disc with the same ends are isotopic

Two boundary tangles of the thickened closed disc, each made of one vertical band over an
embedded arc, are isotopic as soon as the two arcs have the same end points and, when these lie
in one component of the end locus, the heights of the ends are in the same order
(`Skein.DiscArc.class_eq`).

The isotopy class of the band of the thickened disc with given plane coordinates and heights is
constant along planar paths of bands of the open disc.  The open disc is convex, it lies on the
inner side of the tangent lines of the circle at the two end points, and the straight chord
between them leaves the first and reaches the second strictly inwards.  The statement is
therefore a case of the one for quantities of the planar bands of a convex region which are
invariant along planar paths, `Skein.DiscArc.IsPathInvariant.eq_of_vertical`.

## Main statements

* `Skein.DiscArc.isPathInvariant_bandClass`: the class of the bands of the thickened disc is
  invariant along planar paths of the open disc.
* `Skein.DiscArc.class_eq`: the theorem.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Manifold

noncomputable section

namespace Skein.DiscArc

variable {X : Set (ClosedBall 2)} {L : Type*} {P Q : EuclideanSpace ℝ (Fin 2)}

/-- The isotopy class of the band of the thickened disc between two points of the end locus on
the circle is invariant along planar paths of the open disc; the order of the heights of the
ends matters when the two points lie in one component of the end locus. -/
theorem isPathInvariant_bandClass (ε₁ ε₂ : L) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    (hPX : discPt P ∈ X) (hQX : discPt Q ∈ X) :
    IsPathInvariant (Metric.ball 0 1) P Q
      (connectedComponentIn X (discPt P) = connectedComponentIn X (discPt Q))
      (bandClass X ε₁ ε₂) :=
  ⟨fun hg hz => bandClass_congr ε₁ ε₂ hg hz,
    fun h => bandClass_eq_of_isPlanarPath h hP hQ hPX hQX ε₁ ε₂⟩

/-- **Vertical bands over two arcs of the disc with the same ends are isotopic.**  Let `a` and
`a'` be boundary tangles of the thickened closed disc, each made of one band which is vertical
over an embedded arc of the disc.  If the two arcs have the same end points and, when these lie
in one connected component of the end locus `X`, the heights of the two ends are in the same
order for `a` and for `a'`, then the two tangles, with the same labels at their ends, have the
same isotopy class. -/
theorem class_eq {a a' : ℝ × ℝ → ClosedBall 2 × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (ha' : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (hv : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hv' : ∀ p ∈ bandRect, (a' p).1 = (a' (p.1, 0)).1)
    (hi : InjOn (fun t => (a (t, 0)).1) (Icc 0 1))
    (hi' : InjOn (fun t => (a' (t, 0)).1) (Icc 0 1))
    (h0 : (a (0, 0)).1 = (a' (0, 0)).1) (h1 : (a (1, 0)).1 = (a' (1, 0)).1)
    (hord : connectedComponentIn X (a (0, 0)).1 = connectedComponentIn X (a (1, 0)).1 →
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((a' (0, 0)).2 - (a' (1, 0)).2)) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle ha ε₁ ε₂) : StatedTangle.Class (𝓡∂ 2) X L) =
      Quot.mk _ (arcTangle ha' ε₁ ε₂) := by
  have hz0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb := isPlanarBand_of_isTangleParam ha
  have hb' := isPlanarBand_of_isTangleParam ha'
  rw [← h0, ← h1] at hb'
  obtain ⟨hP, hQ⟩ := norm_val_end_of_isTangleParam ha
  have hPX : discPt (a (0, 0)).1.val ∈ X := by
    rw [discPt_val_self]
    exact (ha.2.1 0 0 (by simp) 0 hz0).1
  have hQX : discPt (a (1, 0)).1.val ∈ X := by
    rw [discPt_val_self]
    exact (ha.2.1 0 1 (by simp) 0 hz0).1
  have hvert : ∀ p ∈ bandRect, (a p).1.val = (a (p.1, 0)).1.val := fun p hp =>
    congrArg ClosedBall.val (hv p hp)
  have hvert' : ∀ p ∈ bandRect, (a' p).1.val = (a' (p.1, 0)).1.val := fun p hp =>
    congrArg ClosedBall.val (hv' p hp)
  have hinj : InjOn (fun t => (a (t, 0)).1.val) (Icc 0 1) := fun t ht t' ht' h =>
    hi ht ht' (ClosedBall.ext h)
  have hinj' : InjOn (fun t => (a' (t, 0)).1.val) (Icc 0 1) := fun t ht t' ht' h =>
    hi' ht ht' (ClosedBall.ext h)
  -- when the end points lie in one component, the heights of the two ends are different
  have hends : ∀ {b : ℝ × ℝ → ClosedBall 2 × ℝ},
      IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b) →
      InjOn (fun t => (b (t, 0)).1) (Icc 0 1) →
      connectedComponentIn X (b (0, 0)).1 = connectedComponentIn X (b (1, 0)).1 →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (b (0, s)).2 ≠ (b (1, s')).2 := by
    intro b hb hbi hc s hs s' hs' h
    have m0 : ((0 : ℝ), s) ∈ bandRect := ⟨hI0, hs⟩
    have m1 : ((1 : ℝ), s') ∈ bandRect := ⟨hI1, hs'⟩
    have e0 : (b (0, s)).1 = (b (0, 0)).1 := (hb.2.1 0 0 (by simp) s hs).2
    have e1 : (b (1, s')).1 = (b (1, 0)).1 := (hb.2.1 0 1 (by simp) s' hs').2
    have key := hb.2.2.2 (b (0, s))
      (by rw [HalfPlaneBand.bandSystemSet_single]; exact mem_image_of_mem _ m0) (b (1, s'))
      (by rw [HalfPlaneBand.bandSystemSet_single]; exact mem_image_of_mem _ m1)
      ((hb.1.2.2.2.2.1 0 _ m0).2 (Or.inl rfl)) ((hb.1.2.2.2.2.1 0 _ m1).2 (Or.inr rfl))
      (by rw [e0, e1]; exact hc) h
    have e2 : (b (0, 0)).1 = (b (1, 0)).1 := by rw [← e0, ← e1, key]
    have e3 := hbi hI0 hI1 e2
    norm_num at e3
  have hcomp : connectedComponentIn X (discPt (a (0, 0)).1.val) =
      connectedComponentIn X (discPt (a (1, 0)).1.val) →
      connectedComponentIn X (a (0, 0)).1 = connectedComponentIn X (a (1, 0)).1 := fun hc => by
    rwa [discPt_val_self, discPt_val_self] at hc
  -- the open disc is convex, and the chord is transversal to the circle at the two ends
  have hPb : (a (0, 0)).1.val ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hP]
    exact lt_irrefl 1
  have hQb : (a (1, 0)).1.val ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hQ]
    exact lt_irrefl 1
  have hPQ : (a (0, 0)).1.val ≠ (a (1, 0)).1.val := fun h => by
    have e := hinj hI0 hI1 h
    norm_num at e
  have key := (isPathInvariant_bandClass (X := X) ε₁ ε₂ hP hQ hPX hQX).eq_of_vertical
    Metric.isOpen_ball (convex_ball 0 1) hPb hQb (isArc_chordArc hP hQ hPQ)
    (e₀ := -(a (0, 0)).1.val) (e₁ := -(a (1, 0)).1.val)
    (fun x hx => inner_neg_sub_nonneg hP (mem_ball_zero_iff.1 hx).le)
    (inner_neg_sub_nonneg hP hQ.le)
    (fun x hx => inner_neg_sub_nonneg hQ (mem_ball_zero_iff.1 hx).le)
    (inner_neg_sub_nonneg hQ hP.le)
    (by
      rw [derivWithin_chordArc _ _ hI0]
      exact inner_neg_sub_pos hP hQ hPQ)
    (by
      rw [derivWithin_chordArc _ _ hI1, ← neg_sub, inner_neg_right]
      exact neg_neg_of_pos (inner_neg_sub_pos hQ hP hPQ.symm))
    hb hb' hvert hvert' hinj hinj' (fun hc => hends ha hi (hcomp hc))
    (fun hc => hends ha' hi' (h0 ▸ h1 ▸ hcomp hc)) fun hc => hord (hcomp hc)
  exact Option.some.inj ((bandClass_of_isTangleParam ha ε₁ ε₂).symm.trans
    (key.trans (bandClass_of_isTangleParam ha' ε₁ ε₂)))

end Skein.DiscArc
