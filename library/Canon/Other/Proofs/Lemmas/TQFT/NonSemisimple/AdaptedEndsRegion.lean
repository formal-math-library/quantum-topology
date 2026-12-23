import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.SharedRegion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar

/-!
# Adapted collars and changes of a graph off the collar

A graph with ends at the marked points, with the picture of a graph with adapted ends off a set
that misses the collar, has adapted ends too.

## Main results

* `Canon.Bordism.HasAdaptedEnds.of_restrict_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold
open Skein (RibbonPicture)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
  {G₀ G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}

/-- **Adapted ends depend only on the picture on the collar**, for graphs with the given ends. -/
theorem HasAdaptedEnds.of_restrict_eq (h : B.HasAdaptedEnds G₀ P) (hG : B.HasGraphEnds G P)
    {K : Set B.carrier} (hK : Disjoint K (range B.outCollar))
    (hoff : (RibbonPicture.ofGraph G).restrict Kᶜ = (RibbonPicture.ofGraph G₀).restrict Kᶜ) :
    B.HasAdaptedEnds G P := by
  have hout : ∀ q, B.outCollar q ∈ Kᶜ := fun q hq => disjoint_left.1 hK hq ⟨q, rfl⟩
  have hstr : ∀ e t, t ∈ G.domain e → G.curve e t ∈ range B.outCollar →
      ∃ (e' : G₀.Strand) (t' : ℝ), t' ∈ G₀.domain e' ∧ G₀.band e' t' = G.band e t ∧
        G₀.curve e' t' = G.curve e t ∧ G₀.strandColour e' = G.strandColour e ∧
        ∃ c : ℝ, 0 < c ∧ (G.velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          c • G₀.velocity e' t' :=
    fun e t ht ⟨q, hq⟩ =>
      EmbeddedRibbonGraph.exists_strand_of_restrict_eq hoff e ht (hq ▸ hout q)
  have hline : ∀ j z, B.outCollar (P.point j, z) ∈ G.image := fun j z =>
    EmbeddedRibbonGraph.mem_image_of_restrict_eq hoff.symm (h.line_mem j z) (hout _)
  have hcpn : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p ∉ range B.outCollar :=
    fun k p hp ⟨q, hq⟩ => by
      obtain ⟨k', -, hk⟩ :=
        EmbeddedRibbonGraph.exists_coupon_of_restrict_eq hoff k hp (hq ▸ hout q)
      exact h.coupon_notMem k' p hp ⟨q, hq.trans (hk p hp).symm⟩
  -- the lines lie in arcs, as each holds a free end
  have hloop : ∀ l t, G.curve (Sum.inl l) t ∉ range B.outCollar := by
    intro l t hm
    obtain ⟨e', t', ht', -, hc', -⟩ := hstr (Sum.inl l) t (mem_univ t) hm
    obtain ⟨j, z, -, hjz, -⟩ := h.strand e' t' ht' (hc'.symm ▸ hm)
    set loops : Set B.carrier := ⋃ i, G.curve (Sum.inl i) '' Icc (0 : ℝ) 1
    set arcs : Set B.carrier := ⋃ i, G.curve (Sum.inr i) '' Icc (0 : ℝ) 1
    have hloops : ∀ i u, G.curve (Sum.inl i) u ∈ loops := fun i u => by
      have hp : Periodic (fun u => G.band (Sum.inl i) u) 1 := fun u => by
        simpa using G.band_inl_add_int i u 1
      obtain ⟨v, hv, hvu⟩ := hp.exists_mem_Ico₀ one_pos u
      exact mem_iUnion.2
        ⟨i, v, Ico_subset_Icc_self hv, (congrArg Bundle.TotalSpace.proj hvu).symm⟩
    have hcl : ∀ e : G.Strand, IsClosed (G.curve e '' Icc (0 : ℝ) 1) := fun e =>
      (isCompact_Icc.image_of_continuousOn ((G.contMDiffOn_curve e).continuousOn.mono <| by
        rcases e with i | i
        exacts [subset_univ _, subset_rfl])).isClosed
    let f : EuclideanHalfSpace 1 → B.carrier := fun z => B.outCollar (P.point j, z)
    have hf : Continuous f :=
      B.isOpenEmbedding_outCollar.continuous.comp (continuous_const.prodMk continuous_id)
    have hcov : ∀ z, f z ∈ loops ∪ arcs := fun z => by
      rcases hline j z with hz | hz
      · obtain ⟨e, u, hu, he⟩ := mem_iUnion.1 hz
        rcases e with i | i
        · exact .inl ((show G.curve (Sum.inl i) u = f z from he) ▸ hloops i u)
        · exact .inr (mem_iUnion.2 ⟨i, u, hu, he⟩)
      · obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 hz
        exact absurd ⟨_, he.symm⟩ (hcpn k p hp)
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      (Surjective.denseRange fun s => ⟨_, halfLineMk_coord s⟩).preconnectedSpace
        continuous_halfLineMk
    obtain ⟨z', -, hzl, hza⟩ : (univ ∩ (f ⁻¹' loops ∩ f ⁻¹' arcs)).Nonempty := by
      refine isPreconnected_closed_iff.1 isPreconnected_univ _ _
        ((isClosed_iUnion_of_finite fun i => hcl (Sum.inl i)).preimage hf)
        ((isClosed_iUnion_of_finite fun i => hcl (Sum.inr i)).preimage hf) (fun z _ => hcov z)
        ⟨z, mem_univ z, ?_⟩ ⟨0, mem_univ _, ?_⟩
      · show f z ∈ loops
        rw [show f z = G.curve (Sum.inl l) t from hjz.symm.trans hc']
        exact hloops l t
      · obtain ⟨i, b, e, he, -, hpos, -⟩ := hG.marked j
        refine mem_iUnion.2 ⟨i, ((b : ℕ) : ℝ), ?_, hpos⟩
        fin_cases b <;> simp
    obtain ⟨i, u, -, hu⟩ := mem_iUnion.1 hzl
    obtain ⟨i', u', hu', hu''⟩ := mem_iUnion.1 hza
    exact G.loop_ne_edge i i' u u' hu' (hu.trans hu''.symm)
  refine { toHasStraightEnds := ⟨h.isOpenEmbedding, h.isLocalDiffeomorph,
    h.isOrientationReversing, h.face, h.range_subset, hline, hcpn, hloop,
    fun e t ht hm => ?_⟩, framing := fun e t ht j z hz => ?_ }
  · obtain ⟨e', t', ht', -, hc', hcol, c, hc, hv⟩ := hstr e t ht hm
    obtain ⟨j, z, w, hjz, hcol', hvel, hw⟩ := h.strand e' t' ht' (hc'.symm ▸ hm)
    refine ⟨j, z, c • w, hc'.symm.trans hjz, hcol.symm.trans hcol', ?_, ?_⟩
    · refine hv.trans ?_
      rw [show ((0 : EuclideanSpace ℝ (Fin 2)), c • w) = c • ((0 : EuclideanSpace ℝ (Fin 2)), w)
        from Prod.ext (smul_zero c).symm rfl]
      exact (congrArg (c • ·) hvel).trans (map_smul _ c _).symm
    · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_pos hc hw
  · obtain ⟨e', t', ht', hb, hc', -⟩ := hstr e t ht ⟨_, hz.symm⟩
    rw [← hb]
    exact h.framing e' t' ht' j z (hc'.trans hz)

end Canon.Bordism

end
