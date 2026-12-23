import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionPair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing sections over a part of the base

Sections are glued from a function over the open base and germs at the sides, and blended with a
small shift of another section over a compact part of the open base.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface} {R : GraphRegion S} {f g h k k' : ℝ → ℝ}

lemma IsSection.of_eventuallyEq (hg : R.IsSection g) (hf : ContDiffOn ℝ ∞ f (Icc R.a R.b))
    (hm : ∀ u ∈ Ioc R.a R.b, f u ∈ Ioo (R.lo u) (R.hi u))
    (he : f =ᶠ[𝓝[Icc R.a R.b] R.a] g) : R.IsSection f := by
  have e := he.self_of_nhdsWithin (left_mem_Icc.2 R.lt.le)
  refine ⟨hf, hm, fun ho => e.symm ▸ hg.2.2.1 ho, fun hc => ?_⟩
  rw [e, he.derivWithin_eq e]
  exact hg.2.2.2 hc

/-- A function on the open base with the germs of two sections at the two sides gives a section. -/
lemma exists_glue (hf : ContDiffOn ℝ ∞ f (Ioo R.a R.b))
    (hm : ∀ u ∈ Ioo R.a R.b, f u ∈ Ioo (R.lo u) (R.hi u)) (hk : R.IsSection k)
    (hk' : R.IsSection k') (ha : f =ᶠ[𝓝[Ioo R.a R.b] R.a] k)
    (hb : f =ᶠ[𝓝[Ioo R.a R.b] R.b] k') :
    ∃ G, R.IsSection G ∧ EqOn G f (Ioo R.a R.b) ∧ R.graph G = R.graph f ∧
      k =ᶠ[𝓝[Icc R.a R.b] R.a] G ∧ k' =ᶠ[𝓝[Icc R.a R.b] R.b] G := by
  classical
  set G : ℝ → ℝ := fun u => if u ≤ R.a then k u else if R.b ≤ u then k' u else f u
  have hG : EqOn G f (Ioo R.a R.b) := fun u hu => by simp [G, hu.1.not_ge, hu.2.not_ge]
  have hGa : k =ᶠ[𝓝[Icc R.a R.b] R.a] G := by
    filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 ha),
      nhdsWithin_le_nhds (Iio_mem_nhds R.lt)] with u h1 h2
    by_cases hu : u ≤ R.a
    · simp [G, hu]
    · have hu' : u ∈ Ioo R.a R.b := ⟨not_le.1 hu, h2⟩
      rw [hG hu', h1 hu']
  have hGb : k' =ᶠ[𝓝[Icc R.a R.b] R.b] G := by
    filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hb),
      nhdsWithin_le_nhds (Ioi_mem_nhds R.lt)] with u h1 h2
    by_cases hu : R.b ≤ u
    · simp [G, hu, (mem_Ioi.1 h2).not_ge]
    · have hu' : u ∈ Ioo R.a R.b := ⟨h2, not_le.1 hu⟩
      rw [hG hu', h1 hu']
  refine ⟨G, hk.of_eventuallyEq (fun u hu => ?_) (fun u hu => ?_) hGa.symm, hG,
    image_congr fun u hu => by rw [hG hu], hGa, hGb⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | h1
    · exact (hk.1 _ hu).congr_of_eventuallyEq hGa.symm (hGa.self_of_nhdsWithin hu).symm
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · exact (hk'.1 _ hu).congr_of_eventuallyEq hGb.symm (hGb.self_of_nhdsWithin hu).symm
    · exact ((hf.contDiffAt (Ioo_mem_nhds h1 h2)).congr_of_eventuallyEq
        (hG.eventuallyEq_of_mem (Ioo_mem_nhds h1 h2))).contDiffWithinAt
  · rcases eq_or_lt_of_le hu.2 with rfl | h2
    · rw [← hGb.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)]
      exact hk'.2.1 _ hu
    · rw [hG ⟨hu.1, h2⟩]
      exact hm u ⟨hu.1, h2⟩

/-- A cutoff that is one on an interval and zero outside a larger one. -/
lemma exists_cutoff {p c d q : ℝ} (hpc : p < c) (hdq : d < q) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ u, ψ u ∈ Icc (0 : ℝ) 1) ∧ (∀ u ∈ Icc c d, ψ u = 1) ∧
      ∀ u, u ∉ Icc p q → ψ u = 0 := by
  refine ⟨fun u => Real.smoothTransition ((u - p) / (c - p)) *
    Real.smoothTransition ((q - u) / (q - d)),
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)),
    fun u => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩, fun u hu => ?_, fun u hu => ?_⟩
  · show Real.smoothTransition ((u - p) / (c - p)) * Real.smoothTransition ((q - u) / (q - d)) = 1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hpc)).2 (by linarith [hu.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hdq)).2 (by linarith [hu.2])),
      one_mul]
  · rcases not_and_or.1 hu with h | h
    · simp [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : u - p ≤ 0) (sub_pos.2 hpc).le)]
    · simp [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : q - u ≤ 0) (sub_pos.2 hdq).le)]

/-- Over a compact part of the open base a section blends with a small shift of another one. -/
lemma exists_blend (hg : R.IsSection g) (hh : R.IsSection h) {s ψ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ s) (hψ : ContDiff ℝ ∞ ψ) (hψI : ∀ u, ψ u ∈ Icc (0 : ℝ) 1) {p q : ℝ}
    (hp : R.a < p) (hq : q < R.b) (hout : ∀ u, u ∉ Icc p q → ψ u = 0) :
    ∃ ε > 0, ∃ f, R.IsSection f ∧ g =ᶠ[𝓝[Icc R.a R.b] R.a] f ∧
      g =ᶠ[𝓝[Icc R.a R.b] R.b] f ∧ (∀ u, u ∉ Icc p q → f u = g u) ∧
      ∀ u, f u - h u = (1 - ψ u) * (g u - h u) + ψ u * (ε * s u) := by
  have hsub : Icc p q ⊆ Icc R.a R.b := Icc_subset_Icc hp.le hq.le
  obtain ⟨ε, hε, hεI⟩ : ∃ ε > 0, ∀ u ∈ Icc p q, h u + ε * s u ∈ Ioo (R.lo u) (R.hi u) := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ Icc p q, h u + ε * s u ∈ Ioo (R.lo u) (R.hi u) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      have hu' : u ∈ Ioo R.a R.b := ⟨hp.trans_le hu.1, hu.2.trans_lt hq⟩
      obtain ⟨h1, h2⟩ := hh.2.1 u (Ioo_subset_Ioc_self hu')
      have cat : ∀ {F : ℝ → ℝ}, ContDiffOn ℝ ∞ F (Icc R.a R.b) →
          ContinuousAt (fun z : ℝ × ℝ => F z.2) (0, u) := fun hF =>
        (hF.continuousOn.continuousAt (Icc_mem_nhds hu'.1 hu'.2)).comp (x := ((0 : ℝ), u))
          continuous_snd.continuousAt
      have hv : ContinuousAt (fun z : ℝ × ℝ => h z.2 + z.1 * s z.2) (0, u) :=
        (cat hh.1).add (continuous_fst.mul (hs.continuous.comp continuous_snd)).continuousAt
      exact ((cat R.contDiffOn_lo).eventually_lt hv (by simpa using h1)).and
        (hv.eventually_lt (cat R.contDiffOn_hi) (by simpa using h2))
    exact (((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), _)).exists.imp fun ε h => ⟨h.2, h.1⟩
  set f : ℝ → ℝ := fun u => g u + ψ u * (h u + ε * s u - g u)
  have heq : ∀ u, u ∉ Icc p q → f u = g u := fun u hu => by simp [f, hout u hu]
  have hga : g =ᶠ[𝓝[Icc R.a R.b] R.a] f := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hp)] with u hu
    exact (heq u fun h => (mem_Iio.1 hu).not_ge h.1).symm
  have hgb : g =ᶠ[𝓝[Icc R.a R.b] R.b] f := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hq)] with u hu
    exact (heq u fun h => (mem_Ioi.1 hu).not_ge h.2).symm
  refine ⟨ε, hε, f, hg.of_eventuallyEq (hg.1.add (hψ.contDiffOn.mul
    ((hh.1.add (contDiff_const.mul hs).contDiffOn).sub hg.1))) (fun u hu => ?_) hga.symm, hga, hgb,
    heq, fun u => by simp only [f]; ring⟩
  by_cases hu' : u ∈ Icc p q
  · exact (convex_Ioo (R.lo u) (R.hi u)).add_smul_sub_mem (hg.2.1 u hu) (hεI u hu') (hψI u)
  · rw [heq u hu']
    exact hg.2.1 u hu

section Cut

variable {p q : ℝ} (hp : R.a < p) (hpq : p < q) (hq : q ≤ R.b)

/-- The graph of a section over a part of the base. -/
lemma graph_inter_cut (hf : R.IsSection f) :
    R.graph f ∩ (R.cut hp hpq hq).carrier = (R.cut hp hpq hq).graph f := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, z, hz, he⟩
    have hzu := R.coords.symm.injOn ((R.cut hp hpq hq).bandRegion_subset_target hz)
      (R.bandRegion_subset_target (hf.mem_band hu)) he
    exact ⟨u, by simpa [cut, hzu] using hz.1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, ⟨hp.trans hu.1, hu.2.trans_le hq⟩, rfl⟩, _, (hf.cut hp hpq hq).mem_band hu, rfl⟩

lemma graph_sdiff_cut_subset (hf : R.IsSection f)
    (he : ∀ u ∈ Ioo R.a R.b \ Ioo p q, f u = g u) :
    R.graph f \ (R.cut hp hpq hq).carrier ⊆ R.graph g \ (R.cut hp hpq hq).carrier := by
  rintro x ⟨⟨u, hu, rfl⟩, hx⟩
  refine ⟨⟨u, hu, ?_⟩, hx⟩
  simp only [he u ⟨hu, fun hu' => hx ⟨_, (hf.cut hp hpq hq).mem_band hu', rfl⟩⟩]

/-- Points that change over a part of the base from one section to another that agrees with it
elsewhere. -/
lemma inter_carrier_of_cut {D D' : CurveDiagram S} {f' : ℝ → ℝ} (hf : R.IsSection f)
    (hf' : R.IsSection f') (hh : R.IsSection h)
    (he : ∀ u ∈ Ioo R.a R.b \ Ioo p q, f u = f' u)
    (hD : D.image ∩ R.carrier = R.graph f ∪ R.graph h)
    (hin : D'.image ∩ (R.cut hp hpq hq).carrier =
      (R.cut hp hpq hq).graph f' ∪ (R.cut hp hpq hq).graph h)
    (hout : D'.image \ (R.cut hp hpq hq).carrier = D.image \ (R.cut hp hpq hq).carrier) :
    D'.image ∩ R.carrier = R.graph f' ∪ R.graph h ∧
      D'.image \ R.carrier = D.image \ R.carrier := by
  obtain ⟨h1, h2⟩ := inter_sdiff_of_part (cut_carrier_subset hp hpq hq) hin hout
  refine ⟨?_, h2⟩
  rw [h1, hD, union_sdiff_distrib, subset_antisymm (graph_sdiff_cut_subset hp hpq hq hf he)
      (graph_sdiff_cut_subset hp hpq hq hf' fun u hu => (he u hu).symm),
    ← graph_inter_cut hp hpq hq hf', ← graph_inter_cut hp hpq hq hh, union_union_union_comm,
    inter_union_sdiff, inter_union_sdiff]

lemma inter_cut_carrier {D : CurveDiagram S} (hf : R.IsSection f) (hh : R.IsSection h)
    (hD : D.image ∩ R.carrier = R.graph f ∪ R.graph h) :
    D.image ∩ (R.cut hp hpq hq).carrier =
      (R.cut hp hpq hq).graph f ∪ (R.cut hp hpq hq).graph h := by
  rw [← inter_eq_right.2 (cut_carrier_subset hp hpq hq), ← inter_assoc, hD,
    union_inter_distrib_right, graph_inter_cut hp hpq hq hf, graph_inter_cut hp hpq hq hh]

end Cut

end Canon.MarkedSurface.GraphRegion

end
