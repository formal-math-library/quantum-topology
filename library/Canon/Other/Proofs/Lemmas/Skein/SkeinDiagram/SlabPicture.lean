import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabValid

/-!
# The picture of a diagram moved in a slab

At every time the part in the slab of a moved diagram is the member of the family squeezed into
it, and the part outside is that of the diagram; near the two faces nothing changes.

## Main results

* `Canon.SkeinDiagram.restrict_slabPieces`, `Canon.SkeinDiagram.restrict_compl_slabPieces`,
  `Canon.SkeinDiagram.exists_collar_slabPieces`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Z' : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ} {δ a b : ℝ}
  {U : SkeinDiagram X' Z'}
  (hf : IsDiagramFamily T loop edge coupon) (h : IsSlabCopy U (hf.member 0) a b)
  (hn : IsHeightParametrised edge δ)
include hf h hn

/-- The picture of the moved pieces at a time. -/
abbrev slabPicture (s : ℝ) : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) :=
  RibbonPicture.ofGraph (isValid_slabPieces hf h hn s).toGraph

omit [FiniteDimensional ℝ E] in
/-- The ribbons of the moved pieces. -/
lemma mem_ribbons_slabPicture {s : ℝ} {d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)} :
    d ∈ (slabPicture hf h hn s).ribbons ↔
      ∃ e : U.graph.Strand, ∃ t ∈ U.graph.domain e, ∃ r : ℝ, 0 < r ∧
        d = (slabBand hf U a b e (s, t), ⟨(slabBand hf U a b e (s, t)).proj,
          r • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b e (s, u)).proj)
            (U.graph.domain e) t (1 : ℝ) : E × ℝ)⟩, U.graph.strandColour e) := by
  refine ⟨?_, ?_⟩ <;>
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      refine ⟨e, t, ht, r, hr, ?_⟩
      rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- In the slab the moved pieces show the member of the family. -/
theorem restrict_slabPieces (s : ℝ) :
    (slabPicture hf h hn s).restrict {z | z.2 ∈ Icc a b} =
      (hf.member s).picture.map (slabScale a b) := by
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
    (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
  · obtain ⟨e, t, ht, r, hr, rfl⟩ := (mem_ribbons_slabPicture hf h hn).1 hd.1
    have hh : (U.graph.curve e t).2 ∈ Icc a b := by
      by_contra hh
      have hm : (slabBand hf U a b e (s, t)).proj.2 ∈ Icc a b := hd.2
      rw [slabBand_eq_self hf h ht hh s] at hm
      exact hh hm
    obtain ⟨σ, u, hu, hc, hcol, hvel⟩ := exists_velocity_slabBand hf h hn ht hh
    obtain ⟨c, hc0, hv⟩ := hvel s
    have hb := slabBand_eq hf h hu hc s
    refine ⟨((hf.member s).graph.band σ u, ⟨(hf.member s).graph.curve σ u,
      (r * c) • (hf.member s).graph.velocity σ u⟩, (hf.member s).graph.strandColour σ),
      ⟨σ, u, hu, r * c, mul_pos hr hc0, rfl⟩, ?_⟩
    refine Prod.ext hb.symm (Prod.ext ?_ hcol)
    show tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) _ = _
    rw [tangentMap_slabScale, hv]
    refine Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj hb.symm :) (heq_of_eq ?_)
    refine Prod.ext ?_ ?_
    · exact (smul_smul r c _).symm
    · exact show (b - a) * (r * c * _) = r * (c * ((b - a) * _)) by ring
  · obtain ⟨_, ⟨σ, u, hu, r, hr, rfl⟩, rfl⟩ := hd
    have hu' : u ∈ (hf.member 0).graph.domain σ := hu
    obtain ⟨e, t, ht, hc, -⟩ := h.exists_strand_rev hu'
    have hh : (U.graph.curve e t).2 ∈ Icc a b := (h.mem_iff_exists ht).2 ⟨σ, u, hu', hc.symm⟩
    obtain ⟨σ', u', hu'', hc', hcol, hvel⟩ := exists_velocity_slabBand hf h hn ht hh
    obtain ⟨c, hc0, hv⟩ := hvel s
    have hb := slabBand_eq hf h hu' hc.symm s
    have hcurve : (hf.member 0).graph.curve σ u = (hf.member 0).graph.curve σ' u' :=
      slabScale_injective h.lt (hc.symm.trans hc'.symm)
    have hσ : σ = σ' := ((hf.member 0).graph.exists_shift_of_curve_eq hu' hu'' hcurve).1
    have hV : ((hf.member s).graph.velocity σ' u' : E × ℝ) = (hf.member s).graph.velocity σ u :=
      (hf.member s).graph.velocity_eq_of_curve_eq (e := σ') (e' := σ) hu'' hu
        (congrArg Bundle.TotalSpace.proj (band_member_eq hf hu'' hu' hcurve.symm s) :)
    refine ⟨(mem_ribbons_slabPicture hf h hn).2 ⟨e, t, ht, r / c, div_pos hr hc0, ?_⟩,
      (slabScale_snd_mem_Icc_iff h.lt _).2 ?_⟩
    · refine Prod.ext hb.symm (Prod.ext ?_ (hσ ▸ hcol))
      show tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) _ = _
      rw [tangentMap_slabScale, hv, hV]
      refine Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj hb.symm :) (heq_of_eq ?_)
      refine Prod.ext ?_ ?_
      · show r • _ = (r / c) • c • _
        rw [smul_smul, div_mul_cancel₀ _ hc0.ne']
      · show (b - a) * (r * _) = r / c * (c * ((b - a) * _))
        field_simp
    · obtain ⟨η, hη⟩ := (hf.member s).collar
      exact IsCollarWidth.height_mem (T := hf.member s) hη σ hu
  · obtain ⟨⟨c, rfl⟩, p, hp⟩ := hd
    rcases slabCoupon_cases hf h c with ⟨c₀, hlab, -, hc⟩ | ⟨hout, hc⟩
    · exact ⟨_, ⟨c₀, rfl⟩, Prod.ext (funext fun q => (hc (s, (q : ℝ × ℝ))).symm) hlab.symm⟩
    · have hp' : (slabCoupon hf U a b c (s, (p : ℝ × ℝ))).2 ∈ Icc a b := hp
      rw [hc] at hp'
      exact absurd hp' (hout p p.2)
  · obtain ⟨_, ⟨c₀, rfl⟩, rfl⟩ := hd
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨c, hlab, hc₀⟩ := h.exists_coupon_rev c₀
    rcases slabCoupon_cases hf h c with ⟨c₁, -, hU, hc⟩ | ⟨hout, -⟩
    · obtain rfl : c₁ = c₀ := congrArg Prod.fst ((hf.member 0).graph.injOn_coupon
        (x₁ := (c₁, 0)) (x₂ := (c₀, 0)) h0 h0
        (slabScale_injective h.lt ((hU 0 h0).symm.trans (hc₀ 0 h0))))
      exact ⟨⟨c, Prod.ext (funext fun q => hc (s, (q : ℝ × ℝ))) hlab⟩, ⟨0, h0⟩,
        Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₁ s h0)⟩
    · refine absurd ?_ (hout 0 h0)
      rw [hc₀ 0 h0]
      exact Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀ 0 h0)

omit [FiniteDimensional ℝ E] in
/-- On and outside the levels the moved pieces show the diagram. -/
theorem restrict_compl_slabPieces (s : ℝ) :
    (slabPicture hf h hn s).restrict {z | z.2 ∉ Ioo a b} =
      U.picture.restrict {z | z.2 ∉ Ioo a b} := by
  have key : ∀ {e : U.graph.Strand} {t : ℝ}, t ∈ U.graph.domain e → ∀ r : ℝ,
      (U.graph.curve e t).2 ∉ Ioo a b →
      ((slabBand hf U a b e (s, t), ⟨(slabBand hf U a b e (s, t)).proj,
        r • (mfderivWithin 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (slabBand hf U a b e (s, u)).proj)
          (U.graph.domain e) t (1 : ℝ) : E × ℝ)⟩, U.graph.strandColour e) :
          RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) =
      (U.graph.band e t, ⟨U.graph.curve e t, r • U.graph.velocity e t⟩,
        U.graph.strandColour e) := by
    intro e t ht r hh
    rcases slabBand_cases hf h ht s with ⟨hi, -⟩ | ⟨-, hb⟩
    · exact absurd hi hh
    · rw [velocity_slabBand_eq_self hf h hn ht hh s, hb]
      rfl
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
    (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
  · obtain ⟨e, t, ht, r, hr, rfl⟩ := (mem_ribbons_slabPicture hf h hn).1 hd.1
    refine ⟨⟨e, t, ht, r, hr, key ht r ?_⟩, hd.2⟩
    rcases slabBand_cases hf h ht s with ⟨-, hm⟩ | ⟨hh, -⟩
    exacts [absurd hm hd.2, hh]
  · obtain ⟨⟨e, t, ht, r, hr, rfl⟩, hh⟩ := hd
    exact ⟨(mem_ribbons_slabPicture hf h hn).2 ⟨e, t, ht, r, hr, (key ht r hh).symm⟩, hh⟩
  · obtain ⟨⟨c, rfl⟩, p, hp⟩ := hd
    rcases slabCoupon_cases hf h c with ⟨c₀, -, -, hc⟩ | ⟨-, hc⟩
    · exact absurd (show (slabCoupon hf U a b c (s, (p : ℝ × ℝ))).2 ∈ Ioo a b from
        hc (s, (p : ℝ × ℝ)) ▸ slabScale_coupon_mem hf h c₀ s p.2) hp
    · refine ⟨⟨c, Prod.ext (funext fun q => (hc (s, (q : ℝ × ℝ))).symm) rfl⟩, p, hp⟩
  · obtain ⟨⟨c, rfl⟩, p, hp⟩ := hd
    rcases slabCoupon_cases hf h c with ⟨c₀, -, hU, -⟩ | ⟨-, hc⟩
    · exact absurd (show (U.graph.coupon c p).2 ∈ Ioo a b from
        hU p p.2 ▸ slabScale_coupon_mem hf h c₀ 0 p.2) hp
    · refine ⟨⟨c, Prod.ext (funext fun q => hc (s, (q : ℝ × ℝ))) rfl⟩, p, hp⟩

omit [FiniteDimensional ℝ E] in
/-- The moved pieces are vertical near the faces, over the points of the objects of `U`. -/
theorem exists_collar_slabPieces (s : ℝ) : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
    (slabPicture hf h hn s).restrict {z | z.2 ∉ Ioo η (1 - η)} =
      (X'.column (CouponColour V) (Icc 0 η)).union
        (Z'.column (CouponColour V) (Icc (1 - η) 1)) := by
  obtain ⟨ηU, hU⟩ := U.collar
  obtain ⟨η₀, h₀⟩ := (hf.member 0).collar
  obtain ⟨η₁, h₁⟩ := (hf.member s).collar
  set κ := min η₀ η₁ with hκ
  have hκ0 : 0 < κ := lt_min h₀.1 h₁.1
  have hκ2 : κ < 1 / 2 := (min_le_left _ _).trans_lt h₀.2.1
  have hab := sub_pos.2 h.lt
  set η := min ηU (min ((b - a) * κ) (min (if a = 0 then ηU else a / 2)
    (if b = 1 then ηU else (1 - b) / 2))) with hηdef
  have hη0 : 0 < η := by
    refine lt_min hU.1 (lt_min (mul_pos hab hκ0) (lt_min ?_ ?_)) <;> split_ifs with h'
    exacts [hU.1, half_pos (h.nonneg.lt_of_ne (Ne.symm h')), hU.1,
      half_pos (sub_pos.2 (h.le_one.lt_of_ne h'))]
  have hηU : η ≤ ηU := min_le_left _ _
  have hηκ : η ≤ (b - a) * κ := (min_le_right _ _).trans (min_le_left _ _)
  have hηa : a = 0 ∨ η < a := (eq_or_ne a 0).imp_right fun ha => by
    have : η ≤ a / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (le_of_eq (if_neg ha))))
    linarith [h.nonneg.lt_of_ne (Ne.symm ha)]
  have hηb : b = 1 ∨ η < 1 - b := (eq_or_ne b 1).imp_right fun hb => by
    have : η ≤ (1 - b) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (le_of_eq (if_neg hb))))
    linarith [h.le_one.lt_of_ne hb]
  have hz : ∀ z : S × ℝ, (slabScale a b z).2 ∈ Icc a b →
      (slabScale a b z).2 ∉ Ioo η (1 - η) → z.2 ∉ Ioo κ (1 - κ) := fun z hy hK hm => by
    have hy' : a + (b - a) * z.2 ∉ Ioo η (1 - η) := hK
    have hl : (b - a) * κ < (b - a) * z.2 := mul_lt_mul_of_pos_left hm.1 hab
    have hu : (b - a) * z.2 < (b - a) * (1 - κ) := mul_lt_mul_of_pos_left hm.2 hab
    refine hy' ⟨by linarith [h.nonneg], ?_⟩
    nlinarith [h.le_one]
  have hcol : ∀ r r' : ℝ, (r = 0 ∨ r = s) → (r' = 0 ∨ r' = s) →
      ∀ d ∈ ((hf.member r).picture.restrict {z | z.2 ∉ Ioo κ (1 - κ)}).ribbons,
        d ∈ (hf.member r').picture.ribbons := by
    have hw : ∀ r : ℝ, (r = 0 ∨ r = s) → IsCollarWidth (hf.member r) κ := fun r hr => by
      rcases hr with rfl | rfl
      exacts [IsCollarWidth.mono h₀ hκ0 (min_le_left _ _),
        IsCollarWidth.mono h₁ hκ0 (min_le_right _ _)]
    intro r r' hr hr' d hd
    rw [(hw r hr).2.2, ← (hw r' hr').2.2] at hd
    exact hd.1
  refine ⟨η, hη0, hηU.trans_lt hU.2.1, Eq.trans ?_ (IsCollarWidth.mono hU hη0 hηU).2.2⟩
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨?_, hd.2⟩, fun hd => ⟨?_, hd.2⟩⟩)
    (Set.ext fun c => iff_of_false ?_ ?_)
  · by_cases hy : d.framed.proj.2 ∈ Ioo a b
    · have hm : d ∈ ((slabPicture hf h hn s).restrict {z | z.2 ∈ Icc a b}).ribbons :=
        ⟨hd.1, Ioo_subset_Icc_self hy⟩
      rw [restrict_slabPieces hf h hn s] at hm
      obtain ⟨d', hd', rfl⟩ := hm
      have hm' : _ ∈ ((hf.member 0).picture.map (slabScale a b) :
          RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).ribbons :=
        ⟨d', hcol s 0 (.inr rfl) (.inl rfl) d'
          ⟨hd', hz _ (Ioo_subset_Icc_self hy) hd.2⟩, rfl⟩
      rw [← h.picture_eq] at hm'
      exact hm'.1
    · have hm : d ∈ ((slabPicture hf h hn s).restrict {z | z.2 ∉ Ioo a b}).ribbons := ⟨hd.1, hy⟩
      rw [restrict_compl_slabPieces hf h hn s] at hm
      exact hm.1
  · by_cases hy : d.framed.proj.2 ∈ Ioo a b
    · have hm : d ∈ (U.picture.restrict {z | z.2 ∈ Icc a b}).ribbons :=
        ⟨hd.1, Ioo_subset_Icc_self hy⟩
      rw [h.picture_eq] at hm
      obtain ⟨d', hd', rfl⟩ := hm
      have hm' : _ ∈ ((hf.member s).picture.map (slabScale a b) :
          RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).ribbons :=
        ⟨d', hcol 0 s (.inl rfl) (.inr rfl) d'
          ⟨hd', hz _ (Ioo_subset_Icc_self hy) hd.2⟩, rfl⟩
      rw [← restrict_slabPieces hf h hn s] at hm'
      exact hm'.1
    · have hm : d ∈ (U.picture.restrict {z | z.2 ∉ Ioo a b}).ribbons := ⟨hd.1, hy⟩
      rw [← restrict_compl_slabPieces hf h hn s] at hm
      exact hm.1
  · rintro ⟨⟨c, rfl⟩, p, hp⟩
    have hp' : (slabCoupon hf U a b c (s, (p : ℝ × ℝ))).2 ∉ Ioo η (1 - η) := hp
    rcases slabCoupon_cases hf h c with ⟨c₀, -, -, hc⟩ | ⟨-, hc⟩
    · rw [hc] at hp'
      exact hz _ (Ioo_subset_Icc_self (slabScale_coupon_mem hf h c₀ s p.2)) hp'
        ((IsCollarWidth.mono h₁ hκ0 (min_le_right _ _)).coupon_mem c₀ p.2)
    · rw [hc] at hp'
      exact hp' ((IsCollarWidth.mono hU hη0 hηU).coupon_mem c p.2)
  · rintro ⟨⟨c, rfl⟩, p, hp⟩
    exact hp ((IsCollarWidth.mono hU hη0 hηU).coupon_mem c p.2)

end Canon.SkeinDiagram

end
