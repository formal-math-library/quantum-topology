import Canon.Lemmas.Links3.Manifold3.GreatCircleComplement
import Canon.Published3.Manifold3.TorusEnd
import Canon.Published3.Manifold3.TorusEnds

/-!
# Tests for `Canon.Published3.Manifold3.TorusEnds`

* The halves `T² × [0, ∞)` of the thickened tori are torus ends in the sense of
  `Published3.Manifold3.IsTorusEnd`.
* An end leaves every compact set, and different ends are apart.
* The manifold is compact exactly when it has no ends.  In particular the solid torus around a knot
  in a closed manifold, less this knot, is no end.
* The closed oriented 3-manifolds are examples without ends.  The complement of a great circle in
  the 3-sphere, an open solid torus, is an example with one end, which converges to this circle.
-/

namespace Published3.TorusEndsSanity

open Set Filter
open scoped Manifold ContDiff NNReal Topology

universe u v

variable {ι : Type v} (M : TorusEndedManifold.{u} ι)

/-- Every end is an open embedding of the thickened torus. -/
theorem isOpenEmbedding_torusEnd (i : ι) : Topology.IsOpenEmbedding (M.torusEnd i) :=
  (M.isLocalDiffeomorph_torusEnd i).isLocalHomeomorph.isOpenEmbedding_of_injective
    fun p q h => (M.injective_torusEnd i i p q h).2

/-- The half `T² × [0, ∞)` of the thickened torus is a torus end. -/
theorem isTorusEnd_torusEnd (i : ι) :
    Manifold3.IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => M.torusEnd i (p.1, p.2) := by
  refine ⟨⟨(isOpenEmbedding_torusEnd M i).isEmbedding.comp
    (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal), ?_⟩, ?_⟩
  · refine (congrArg IsClosed (Set.ext fun x => ?_)).mpr (M.isClosed_image_torusEnd i)
    exact ⟨fun ⟨p, h⟩ => ⟨(p.1, p.2), p.2.2, h⟩, fun ⟨p, hp, h⟩ => ⟨(p.1, ⟨p.2, hp⟩), h⟩⟩
  · refine (congrArg IsOpen (Set.ext fun x => ?_)).mpr ((isOpenEmbedding_torusEnd M i).isOpenMap
      {p | 0 < p.2} (isOpen_lt continuous_const continuous_snd))
    exact ⟨fun ⟨p, hp, h⟩ => ⟨(p.1, p.2), hp, h⟩,
      fun ⟨p, hp, h⟩ => ⟨(p.1, ⟨p.2, le_of_lt hp⟩), hp, h⟩⟩

/-- Along the line, an end leaves every compact set. -/
theorem tendsto_torusEnd_cocompact (i : ι) (x : Circle × Circle) :
    Tendsto (fun t => M.torusEnd i (x, t)) atTop (cocompact M.carrier) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  have h : IsCompact (M.torusEnd i ⁻¹' (K ∩ M.torusEnd i '' {p | 0 ≤ p.2})) :=
    (isOpenEmbedding_torusEnd M i).isInducing.isCompact_preimage'
      (hK.inter_right (M.isClosed_image_torusEnd i))
      (inter_subset_right.trans (image_subset_range _ _))
  obtain ⟨b, hb⟩ := (h.image continuous_snd).bddAbove
  filter_upwards [eventually_gt_atTop b, eventually_ge_atTop 0] with t ht h0 hmem
  exact ht.not_ge (hb ⟨(x, t), ⟨hmem, (x, t), h0, rfl⟩, rfl⟩)

/-- A compact manifold has no torus ends. -/
theorem isEmpty_of_compactSpace [CompactSpace M.carrier] : IsEmpty ι :=
  ⟨fun i => by
    have h := tendsto_torusEnd_cocompact M i 1
    rw [cocompact_eq_bot] at h
    exact (h.neBot (f := fun t => M.torusEnd i (1, t))).ne rfl⟩

/-- A manifold without ends is compact. -/
theorem compactSpace_of_isEmpty [IsEmpty ι] : CompactSpace M.carrier :=
  ⟨by simpa using M.isCompact_compl⟩

/-- The manifold is compact exactly when it has no ends. -/
theorem compactSpace_iff : CompactSpace M.carrier ↔ IsEmpty ι :=
  ⟨fun _ => isEmpty_of_compactSpace M, fun _ => compactSpace_of_isEmpty M⟩

/-- Different ends are apart: if the union of the open halves is connected, there is at most one. -/
theorem subsingleton_of_isPreconnected
    (h : IsPreconnected (⋃ i, M.torusEnd i '' {p | 0 < p.2})) : Subsingleton ι := by
  refine ⟨fun i j => by_contra fun hij => ?_⟩
  have ho : ∀ k, IsOpen (M.torusEnd k '' {p | 0 < p.2}) := fun k =>
    (isOpenEmbedding_torusEnd M k).isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hp : ∀ k, M.torusEnd k (1, 1) ∈ M.torusEnd k '' {p | 0 < p.2} := fun k =>
    mem_image_of_mem _ (one_pos (α := ℝ))
  obtain ⟨x, -, ⟨p, -, hpx⟩, hx⟩ := h _ (⋃ k, ⋃ _ : k ≠ i, M.torusEnd k '' {p | 0 < p.2}) (ho i)
    (isOpen_iUnion fun k => isOpen_iUnion fun _ => ho k)
    (iUnion_subset fun k => by
      by_cases hk : k = i
      · exact hk ▸ subset_union_left
      · exact (subset_iUnion₂ (s := fun k (_ : k ≠ i) => M.torusEnd k '' {p | 0 < p.2}) k hk).trans
          subset_union_right)
    ⟨_, mem_iUnion.2 ⟨i, hp i⟩, hp i⟩
    ⟨_, mem_iUnion.2 ⟨j, hp j⟩, mem_iUnion₂.2 ⟨j, Ne.symm hij, hp j⟩⟩
  obtain ⟨k, hk, q, -, hqx⟩ := mem_iUnion₂.1 hx
  exact hk (M.injective_torusEnd k i q p (hqx.trans hpx.symm)).1

/-! ### Examples -/

/-- Every closed oriented 3-manifold is an example without ends. -/
theorem toOrientedManifold_ofClosed (N : Manifold.OrientedManifold.{u} (𝓡 3))
    [CompactSpace N.carrier] : (TorusEndedManifold.ofClosed N).toOrientedManifold = N :=
  rfl

/-- There are manifolds with one end, such as the complement of a great circle in the 3-sphere. -/
theorem nonempty_torusEndedManifold_unit : Nonempty (TorusEndedManifold.{0} Unit) :=
  ⟨greatCircleComplement⟩

/-- The complement of a great circle in the 3-sphere, with one end, is not compact. -/
theorem not_compactSpace_greatCircleComplement : ¬ CompactSpace greatCircleComplement.carrier :=
  fun h => ((compactSpace_iff _).1 h).elim ()

/-- Its end converges to the great circle. -/
theorem tendsto_greatCircleComplement (a : ℝ) (z : Circle) :
    Tendsto (fun t => (greatCircleComplement.torusEnd () ((Circle.exp a, z), t) :
      Knot.SphereTube.greatCircle.complement).1) atTop (𝓝 (Knot.SphereTube.greatCircle 0 a)) := by
  refine Tendsto.congr (fun t => (greatCirclePuncture_exp 0 a z t).symm) ?_
  rw [← (Knot.SphereTube.tube 0).core]
  refine (((Knot.SphereTube.tube 0).continuous 0).tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds ?_)
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (z : ℂ)

end Published3.TorusEndsSanity
