import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ParallelEnds
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.TrivialLoops
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Vertical
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition

/-!
# Links with an arc parallel to the boundary in terms of multicurves

A link with an arc parallel to the boundary is brought into general position, vertically framed
and resolved away from the half disc of the arc. So its class is a combination of classes of
multicurves with an arc parallel to the boundary.

## Main results

* `Canon.MarkedSurface.exists_isRegular_isParallelArc`
* `Canon.MarkedSurface.mk_mem_span_parallelClasses`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.Skein.Tangle

variable {S : MarkedSurface} {T : Tangle S.punctured} {i : Fin T.numArcs}
  {f : Metric.closedBall (0 : ℂ) 1 → S.carrier}

/-- The only component over the half disc of a parallel arc is that arc. -/
lemma IsParallelArc.eq_arc (h : T.IsParallelArc i f) {k : Fin T.numLoops ⊕ Fin T.numArcs}
    {t : ℝ} (ht : t ∈ times k) (hD : (T.compPath k t).proj.1 ∈ overDisc f) : k = .inr i := by
  have hmem : (T.compPath k t).proj ∈ T.image := by
    rcases k with l | l
    exacts [⟨_, .inl (mem_iUnion.2 ⟨l, mem_range_self t⟩), rfl⟩,
      ⟨_, .inr (mem_iUnion.2 ⟨l, mem_image_of_mem _ ht⟩), rfl⟩]
  obtain ⟨u, hu, e⟩ := h.only _ hmem hD
  rcases k with l | l
  · exact absurd e.symm (T.isTangleBand.disjoint l i t u hu)
  · rw [(T.isTangleBand.injective i l u hu t ht e).1]

/-- No crossing lies over the half disc of a parallel arc. -/
lemma IsParallelArc.notMem_overDisc (h : T.IsParallelArc i f) {x : S.punctured}
    (hx : x ∈ T.shadowCrossings) : x ∉ overDisc f := fun hD => by
  obtain ⟨y, hy, z, hz, hne, rfl, e⟩ := hx
  obtain ⟨s, hs, es⟩ := h.only y hy hD
  obtain ⟨t, ht, et⟩ := h.only z hz (e.symm ▸ hD :)
  refine hne ?_
  rw [← es, ← et, h.injOn hs ht (congrArg Subtype.val ((congrArg Prod.fst es).trans
    (e.symm.trans (congrArg Prod.fst et).symm)))]

/-- The shadow of a parallel arc is immersed. -/
lemma IsParallelArc.shadowVelocity_ne_zero (h : T.IsParallelArc i f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0 := fun h0 => by
  obtain ⟨c, hc, e⟩ := h.vertical t ht
  have hi := T.isTangleBand.independent i t ht
  rw [e] at hi
  refine fst_ne_zero_of_linearIndependent hc.ne' hi ?_
  exact (arcVelocity_prodMk_fst ht
    ((T.contMDiffOn_arcShadow i t ht).mdifferentiableWithinAt (by simp))
    ((((contMDiff_snd (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))).comp (Bundle.contMDiff_proj _)).comp_contMDiffOn
      (T.isTangleBand.smooth i)) t ht |>.mdifferentiableWithinAt (by simp))).trans h0

/-- An open set about the half disc of a parallel arc has no other component over its closure. -/
lemma IsParallelArc.exists_zone (h : T.IsParallelArc i f) :
    ∃ N : Set S.punctured, IsOpen N ∧ overDisc f ⊆ N ∧
      ∀ k, ∀ t ∈ times k, (T.compPath k t).proj.1 ∈ closure N → k = .inr i := by
  classical
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  let K : Set S.punctured := (⋃ l, (fun u => (T.loop l u).proj.1) '' Icc 0 1) ∪
    ⋃ l, if l = i then ∅ else (fun u => (T.arc l u).proj.1) '' Icc 0 1
  have hK : IsCompact K := by
    refine (isCompact_iUnion fun l => isCompact_Icc.image
      (contMDiff_shadow.comp (T.isTangleBand.loops.smooth l)).continuous).union
        (isCompact_iUnion fun l => ?_)
    split_ifs
    exacts [isCompact_empty, isCompact_Icc.image_of_continuousOn
      (T.contMDiffOn_arcShadow l).continuousOn]
  have hKD : K ⊆ (overDisc f)ᶜ := by
    rintro _ (hz | hz) hD <;> obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    · obtain ⟨u, -, rfl⟩ := hl
      exact Sum.inl_ne_inr (h.eq_arc (k := .inl l) (t := u) trivial hD)
    · split_ifs at hl with e
      · exact hl
      obtain ⟨u, hu, rfl⟩ := hl
      exact e (Sum.inr.inj (h.eq_arc (k := .inr l) hu hD))
  obtain ⟨O, hO, hKO, hOD, hOc⟩ := exists_open_between_and_isCompact_closure hK
    (isClosed_overDisc h.isEmbedding).isOpen_compl hKD
  refine ⟨(closure O)ᶜ, isClosed_closure.isOpen_compl, fun z hz hc => hOD hc hz,
    fun k t ht hc => by_contra fun hne => ?_⟩
  refine closure_minimal (compl_subset_compl.2 subset_closure) hO.isClosed_compl hc (hKO ?_)
  rcases k with l | l
  · refine .inl (mem_iUnion.2 ⟨l, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)
    have hp := (T.isTangleBand.loops.periodic l).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at hp
    show (T.loop l (t - ⌊t⌋)).proj.1 = _
    rw [hp]
    rfl
  · refine .inr (mem_iUnion.2 ⟨l, ?_⟩)
    rw [if_neg fun e => hne (by rw [e])]
    exact mem_image_of_mem _ ht

end Canon.Skein.Tangle

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A positively ordered link with ends at distinct points and a parallel arc is isotopic, with the
same signed ends, to one with regular shadow and a parallel arc along the same half disc. -/
theorem exists_isRegular_isParallelArc {α : StatedTangle S.punctured}
    (hinj : Injective fun p : α.End => (α.endPoint p).proj.1) {i : Fin α.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : α.toTangle.IsParallelArc i f) :
    ∃ (β : StatedTangle S.punctured) (j : Fin β.numArcs), α.IsIsotopic β ∧
      β.toTangle.IsRegular ∧ β.statedEnds = α.statedEnds ∧ β.toTangle.IsParallelArc j f := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  obtain ⟨W, hWo, hWends, hWloop, hWimm, hWinj⟩ := α.toTangle.exists_endZone hinj
  obtain ⟨N, hNo, hDN, hN⟩ := h.exists_zone
  obtain ⟨b, hb, hbE, himm, hfin, htr, hbW⟩ := α.exists_isIsotopic_general_position_of_zone
    (W := W ∪ N) (hWo.union hNo) (fun p => .inl (hWends p))
    (fun l t hc => by
      rw [closure_union] at hc
      exact hc.elim (hWloop l t) fun hc => Sum.inl_ne_inr (hN (.inl l) t trivial hc))
    (fun l t ht hc => by
      rw [closure_union] at hc
      rcases hc with hc | hc
      · exact hWimm l t ht hc
      · obtain rfl := Sum.inr.inj (hN (.inr l) t ht hc)
        exact h.shadowVelocity_ne_zero ht)
    fun l m s hs t ht hc e => by
      rw [closure_union] at hc
      rcases hc with hc | hc
      · exact hWinj l m s hs t ht hc e
      · obtain rfl := Sum.inr.inj (hN (.inr l) s hs hc)
        obtain rfl := Sum.inr.inj (h.eq_arc (k := .inr m) ht (e ▸ h.mem_overDisc hs :))
        exact ⟨rfl, h.injOn hs ht (congrArg Subtype.val e)⟩
  obtain ⟨j, hj⟩ := h.exists_of_support_over_eq (T' := b.toTangle) fun z hz =>
    hbW z (.inr (hDN hz))
  obtain ⟨β, hβ, hreg, hβE, hβV⟩ := himm.exists_isRegular_isIsotopic_of_closed
    S.puncturedOrientation hfin htr b.state (Tangle.isClosed_overDisc h.isEmbedding)
    fun k t ht hD u hu => by
      obtain rfl := hj.eq_arc ht hD
      exact hj.vertical u hu
  obtain ⟨m, hm⟩ := hj.exists_of_image_over_eq hreg.isVertical hβV
  exact ⟨β, m, hb.trans _ _ _ hβ, hreg, hβE.trans hbE, hm⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

variable (S) in
/-- The classes of the multicurves with an arc parallel to the boundary. -/
def parallelClasses : Set (S.MarkedSkeinAlgebra R A) :=
  {x | ∃ (C : S.FlatMulticurve) (j : Fin C.link.numArcs)
    (f : Metric.closedBall (0 : ℂ) 1 → S.carrier), C.link.toTangle.IsParallelArc j f ∧
      x = MarkedSkeinAlgebra.mk R A C.link C.isLink}

/-- A positively ordered crossingless link with a parallel arc is a multiple of a multicurve with
one. -/
theorem mk_mem_span_parallelClasses_of_isEmbeddedDiagram {α : StatedTangle S.punctured}
    (hα : S.IsLink α) (hd : α.toTangle.IsEmbeddedDiagram) (hp : α.toTangle.IsPositivelyOrdered)
    {j : Fin α.numArcs} {f : Metric.closedBall (0 : ℂ) 1 → S.carrier}
    (h : α.toTangle.IsParallelArc j f) :
    MarkedSkeinAlgebra.mk R A α hα ∈ Submodule.span R (S.parallelClasses R A) := by
  induction hn : α.numLoops using Nat.strong_induction_on generalizing α j with
  | _ m ih =>
  by_cases ht : ∀ i, ¬α.toTangle.IsTrivialLoop i
  · exact Submodule.subset_span ⟨⟨α, hα, hd, ht, hp⟩, j, f, h, rfl⟩
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨c, β, hβ, hβd, hlt, hends, hsub, harcs, hval⟩ :=
    exists_trivialLoopRemoval R A hα hd hi
  obtain ⟨k, hk⟩ := h.exists_of_image_over_eq (T' := β.toTangle) ⟨hβd.1, hβd.2.1⟩
    fun y hy => ⟨fun hyβ => hsub hyβ, fun hyα => by
      obtain ⟨t, ht', rfl⟩ := h.only y hyα hy
      exact harcs j t ht'⟩
  rw [hval]
  exact Submodule.smul_mem _ _
    (ih _ (hn ▸ hlt) hβ hβd (isPositivelyOrdered_of_statedEnds_eq hp hends) hk rfl)

/-- A positively ordered link with regular shadow and a parallel arc is a combination of
multicurves with a parallel arc. -/
theorem mk_mem_span_parallelClasses_of_isRegular {α : StatedTangle S.punctured}
    (hr : α.toTangle.IsRegular) (hα : S.IsLink α) (hp : α.toTangle.IsPositivelyOrdered)
    {j : Fin α.numArcs} {f : Metric.closedBall (0 : ℂ) 1 → S.carrier}
    (h : α.toTangle.IsParallelArc j f) :
    MarkedSkeinAlgebra.mk R A α hα ∈ Submodule.span R (S.parallelClasses R A) := by
  induction hn : α.toTangle.shadowCrossings.ncard using Nat.strong_induction_on
    generalizing α j with
  | _ n ih =>
  rcases eq_empty_or_nonempty α.toTangle.shadowCrossings with h0 | ⟨x, hx⟩
  · exact mk_mem_span_parallelClasses_of_isEmbeddedDiagram R A hα
      (Tangle.isEmbeddedDiagram_of_shadowCrossings_eq_empty hr.isVertical h0) hp h
  obtain ⟨H, αA, αB, ht, hE, hrA, hrB, hcA, hcB, hEA, hEB, hoff⟩ :=
    exists_resolution_off S.puncturedOrientation hr hx
      ((Tangle.isClosed_overDisc h.isEmbedding).isOpen_compl.mem_nhds (h.notMem_overDisc hx))
  have h' := hα.of_statedEnds_eq hE
  have hH := h.heights hr.isVertical H
  have hA : S.IsLink αA := hα.of_statedEnds_eq hEA
  have hB : S.IsLink αB := hα.of_statedEnds_eq hEB
  obtain ⟨a, ha⟩ := hH.exists_of_image_over_eq hrA.isVertical
    fun y hy => (hoff y fun hn => hn hy).1
  obtain ⟨b, hb⟩ := hH.exists_of_image_over_eq hrB.isVertical
    fun y hy => (hoff y fun hn => hn hy).2
  have hlt : (α.toTangle.shadowCrossings \ {x}).ncard < n :=
    hn ▸ ncard_sdiff_singleton_lt_of_mem hx hr.finite
  rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα h' (H.isIsotopic α hr.isVertical),
    MarkedSkeinAlgebra.mk_kauffman ht h' hA hB]
  exact add_mem
    (Submodule.smul_mem _ _ (ih _ hlt hrA hA (isPositivelyOrdered_of_statedEnds_eq hp hEA) ha
      (by rw [hcA])))
    (Submodule.smul_mem _ _ (ih _ hlt hrB hB (isPositivelyOrdered_of_statedEnds_eq hp hEB) hb
      (by rw [hcB])))

/-- A link with an arc parallel to the boundary is a combination of multicurves with such an
arc. -/
theorem mk_mem_span_parallelClasses {α : StatedTangle S.punctured} (hα : S.IsLink α)
    (h : S.HasBoundaryParallelArc α) :
    MarkedSkeinAlgebra.mk R A α hα ∈ Submodule.span R (S.parallelClasses R A) := by
  obtain ⟨β, i, f, hαβ, hβ, hpβ, hi⟩ := h.exists_isParallelArc hα
  obtain ⟨γ, j, hβγ, hγ, hpγ, hinj, hj⟩ := exists_isParallelArc_injective_ends hβ hpβ hi
  obtain ⟨δ, k, hγδ, hreg, hE, hk⟩ := exists_isRegular_isParallelArc hinj hj
  have hδ : S.IsLink δ := hγ.of_statedEnds_eq hE
  rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα hδ
    ((hαβ.trans _ _ _ hβγ).trans _ _ _ hγδ)]
  exact mk_mem_span_parallelClasses_of_isRegular R A hreg hδ
    (isPositivelyOrdered_of_statedEnds_eq hpγ hE) hk

end Canon.MarkedSurface

end
