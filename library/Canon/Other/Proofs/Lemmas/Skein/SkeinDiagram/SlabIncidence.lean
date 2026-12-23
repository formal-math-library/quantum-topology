import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabMove

/-!
# What meets when the part of a diagram in a slab moves

The moved strands and coupons meet exactly where those of the diagram meet.

## Main results

* `Canon.SkeinDiagram.slabBand_proj_eq_iff`, `Canon.SkeinDiagram.slabBand_eq_slabCoupon_iff`,
  `Canon.SkeinDiagram.slabCoupon_eq_iff`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Z' : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ} {a b : ℝ}
  {U : SkeinDiagram X' Z'}
  (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
include hf h

omit [FiniteDimensional ℝ E] in
/-- A coupon moves as one of the family or stands still off the slab. -/
lemma slabCoupon_cases (c : Fin U.graph.numCoupons) :
    (∃ c₀, U.graph.label c = T.graph.label c₀ ∧
        (∀ q ∈ Icc (0 : ℝ × ℝ) 1, U.graph.coupon c q = slabScale a b (coupon c₀ (0, q))) ∧
        ∀ p, slabCoupon hf U a b c p = slabScale a b (coupon c₀ p)) ∨
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, (U.graph.coupon c q).2 ∉ Icc a b) ∧
        ∀ p, slabCoupon hf U a b c p = U.graph.coupon c p.2 := by
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases h.coupon_cases c with ⟨c₁, hl, hc₁⟩ | hout
  · refine .inl ⟨c₁, hl, hc₁, fun p => ?_⟩
    have hex : ∃ c₀, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        U.graph.coupon c q = slabScale a b ((hf.member 0).graph.coupon c₀ q) := ⟨c₁, hc₁⟩
    have hch : hex.choose = c₁ := congrArg Prod.fst ((hf.member 0).graph.injOn_coupon
      (x₁ := (hex.choose, 0)) (x₂ := (c₁, 0)) h0 h0
      (slabScale_injective h.lt ((hex.choose_spec 0 h0).symm.trans (hc₁ 0 h0))))
    rw [slabCoupon, dif_pos hex]
    exact congrArg (fun c => slabScale a b (coupon c p)) hch
  · refine .inr ⟨hout, fun p => ?_⟩
    rw [slabCoupon, dif_neg]
    rintro ⟨c₀, hc₀⟩
    refine hout 0 h0 ?_
    rw [hc₀ 0 h0, slabScale_snd_mem_Icc_iff h.lt]
    obtain ⟨η, hη⟩ := (hf.member 0).collar
    have := IsCollarWidth.coupon_mem (T := hf.member 0) hη c₀ h0
    exact ⟨hη.1.le.trans this.1.le, by linarith [this.2, hη.1]⟩

omit [FiniteDimensional ℝ E] in
/-- The coupons of the family are inside the slab. -/
lemma slabScale_coupon_mem (c₀ : Fin T.graph.numCoupons) (s : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) : (slabScale a b (coupon c₀ (s, q))).2 ∈ Ioo a b := by
  obtain ⟨η, hη⟩ := (hf.member s).collar
  have := IsCollarWidth.coupon_mem (T := hf.member s) hη c₀ hq
  exact (slabScale_snd_mem_Ioo_iff h.lt _).2 ⟨hη.1.trans this.1, this.2.trans (by linarith [hη.1])⟩

omit [FiniteDimensional ℝ E] in
/-- A moved point is the image of a point of the family inside the slab, or stands still. -/
lemma slabBand_inner_or_self [T2Space S] {e : U.graph.Strand} {t : ℝ}
    (ht : t ∈ U.graph.domain e) (s : ℝ) :
    ((U.graph.curve e t).2 ∈ Ioo a b ∧ (slabBand hf U a b e (s, t)).proj.2 ∈ Ioo a b ∧
        ∃ σ, ∃ u ∈ (hf.member 0).graph.domain σ,
          slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t ∧
            (slabBand hf U a b e (s, t)).proj = slabScale a b ((hf.member s).graph.curve σ u)) ∨
      ((U.graph.curve e t).2 ∉ Ioo a b ∧ slabBand hf U a b e (s, t) = U.graph.band e t) := by
  rcases slabBand_cases hf h ht s with ⟨hi, hm⟩ | ho
  · obtain ⟨σ, u, hu, hb, -⟩ := h.exists_strand ht (Ioo_subset_Icc_self hi)
    have hc : slabScale a b ((hf.member 0).graph.curve σ u) = U.graph.curve e t :=
      congrArg Bundle.TotalSpace.proj hb
    exact .inl ⟨hi, hm, σ, u, hu, hc,
      (congrArg Bundle.TotalSpace.proj (slabBand_eq hf h hu hc s) :)⟩
  · exact .inr ho

omit [FiniteDimensional ℝ E] in
/-- Moved points are equal exactly when the points are. -/
theorem slabBand_proj_eq_iff [T2Space S] {e e' : U.graph.Strand} {t t' : ℝ}
    (ht : t ∈ U.graph.domain e) (ht' : t' ∈ U.graph.domain e') (s : ℝ) :
    (slabBand hf U a b e (s, t)).proj = (slabBand hf U a b e' (s, t')).proj ↔
      U.graph.curve e t = U.graph.curve e' t' := by
  rcases slabBand_inner_or_self hf h ht s with ⟨hi, hm, σ, u, hu, hc, hp⟩ | ⟨hi, hp⟩ <;>
    rcases slabBand_inner_or_self hf h ht' s with ⟨hi', hm', σ', u', hu', hc', hp'⟩ | ⟨hi', hp'⟩
  · rw [hp, hp', ← hc, ← hc']
    refine ⟨fun he => congrArg (slabScale a b) ?_, fun he => congrArg (slabScale a b) ?_⟩
    · exact congrArg Bundle.TotalSpace.proj
        (band_member_eq hf hu hu' (slabScale_injective h.lt he) 0)
    · exact congrArg Bundle.TotalSpace.proj
        (band_member_eq hf hu hu' (slabScale_injective h.lt he) s)
  · refine iff_of_false (fun he => hi' ?_) (fun he => hi' (he ▸ hi))
    rw [he, hp'] at hm
    exact hm
  · refine iff_of_false (fun he => hi ?_) (fun he => hi (he ▸ hi'))
    rw [← he, hp] at hm'
    exact hm'
  · rw [hp, hp']
    rfl

omit [FiniteDimensional ℝ E] in
/-- A moved point is on a moved coupon exactly when the point is on the coupon. -/
theorem slabBand_eq_slabCoupon_iff [T2Space S] {e : U.graph.Strand} {t : ℝ}
    (ht : t ∈ U.graph.domain e) (c : Fin U.graph.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (s : ℝ) :
    (slabBand hf U a b e (s, t)).proj = slabCoupon hf U a b c (s, q) ↔
      U.graph.curve e t = U.graph.coupon c q := by
  rcases slabCoupon_cases hf h c with ⟨c₀, -, hU, hc⟩ | ⟨hout, hc⟩ <;>
    rcases slabBand_inner_or_self hf h ht s with ⟨hi, hm, σ, u, hu, hcu, hp⟩ | ⟨hi, hp⟩ <;>
    rw [hc]
  · rw [hp, hU q hq, ← hcu]
    refine ⟨fun he => congrArg (slabScale a b) ?_, fun he => congrArg (slabScale a b) ?_⟩
    · exact hf.curve_eq_coupon (s₀ := s) hu hq (slabScale_injective h.lt he) 0
    · exact hf.curve_eq_coupon (s₀ := 0) hu hq (slabScale_injective h.lt he) s
  · refine iff_of_false (fun he => hi ?_) (fun he => hi ?_)
    · rw [hp] at he
      exact (show U.graph.curve e t = _ from he) ▸ slabScale_coupon_mem hf h c₀ s hq
    · rw [he, hU q hq]
      exact slabScale_coupon_mem hf h c₀ 0 hq
  · refine iff_of_false (fun he => hout q hq ?_) (fun he => hout q hq ?_)
    · rw [he] at hm
      exact Ioo_subset_Icc_self hm
    · exact he ▸ Ioo_subset_Icc_self hi
  · rw [hp]
    rfl

omit [FiniteDimensional ℝ E] in
/-- Moved points of coupons are equal exactly when the points are. -/
theorem slabCoupon_eq_iff {c c' : Fin U.graph.numCoupons} {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ × ℝ) 1) (s : ℝ) :
    slabCoupon hf U a b c (s, q) = slabCoupon hf U a b c' (s, q') ↔
      U.graph.coupon c q = U.graph.coupon c' q' := by
  rcases slabCoupon_cases hf h c with ⟨c₀, -, hU, hc⟩ | ⟨hout, hc⟩ <;>
    rcases slabCoupon_cases hf h c' with ⟨c₀', -, hU', hc'⟩ | ⟨hout', hc'⟩ <;>
    rw [hc, hc']
  · rw [hU q hq, hU' q' hq', (slabScale_injective h.lt).eq_iff, (slabScale_injective h.lt).eq_iff]
    constructor <;> intro he
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hf.member s).graph.injOn_coupon
        (x₁ := (c₀, q)) (x₂ := (c₀', q')) hq hq' he)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hf.member 0).graph.injOn_coupon
        (x₁ := (c₀, q)) (x₂ := (c₀', q')) hq hq' he)
      rfl
  · refine iff_of_false (fun he => hout' q' hq' ?_) (fun he => hout' q' hq' ?_)
    · exact he ▸ Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀ s hq)
    · exact he ▸ hU q hq ▸ Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀ 0 hq)
  · refine iff_of_false (fun he => hout q hq ?_) (fun he => hout q hq ?_)
    · exact he ▸ Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀' s hq')
    · exact he ▸ hU' q' hq' ▸ Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀' 0 hq')

omit [FiniteDimensional ℝ E] in
/-- The moved circles are periodic. -/
lemma periodic_slabBand (i : Fin U.graph.numLoops) (s : ℝ) :
    Function.Periodic (fun t => slabBand hf U a b (Sum.inl i) (s, t)) 1 := fun t => by
  have hb : U.graph.band (Sum.inl i) (t + 1) = U.graph.band (Sum.inl i) t := by
    simpa using U.graph.band_inl_add_int i t 1
  have ht : ∀ x : ℝ, x ∈ U.graph.domain (Sum.inl i) := mem_univ
  show slabBand hf U a b _ (s, t + 1) = slabBand hf U a b _ (s, t)
  by_cases hh : (U.graph.curve (Sum.inl i) t).2 ∈ Icc a b
  · obtain ⟨σ, u, hu, hbu, -⟩ := h.exists_strand (ht t) hh
    rw [slabBand_eq hf h hu (congrArg Bundle.TotalSpace.proj hbu) s,
      slabBand_eq hf h hu (congrArg Bundle.TotalSpace.proj (hbu.trans hb.symm)) s]
  · rw [slabBand_eq_self hf h (ht t) hh, slabBand_eq_self hf h (ht (t + 1)) ?_, hb]
    rwa [EmbeddedRibbonGraph.curve, hb]

end Canon.SkeinDiagram

end
