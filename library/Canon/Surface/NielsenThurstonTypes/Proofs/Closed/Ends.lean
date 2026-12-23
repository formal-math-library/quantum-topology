/-
The boundary cycles of a spine run into the punctures.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Punctures
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Surface.FatGraph.Efficient.Monogon
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Lemmas.Surface.FatGraph.StripEnds

/-!
# The punctures of a thickened graph

When the thickening of a graph is embedded in a compact space with finite complement, the strips
over every boundary cycle run uniformly into one of the missing points, every missing point is
reached, and in any space in which that point is filled the boundary cycle is null-homotopic.

## Main results

* `Surface.FatGraph.exists_tendsto_stripPoint`: the strips of a cycle run into a puncture.
* `Surface.FatGraph.exists_tendsTo_of_notMem`: every puncture is reached.
* `Surface.FatGraph.homotopicRel_const_of_tendsto`: the cycle is null where the puncture is filled.
-/

open Set Filter Topology unitInterval
open scoped NNReal

noncomputable section

namespace Surface

namespace FatGraph

variable {G : FatGraph} {X : Type*} [TopologicalSpace X]

/-- Uniform convergence of the strips of a cycle, read dart by dart. -/
theorem tendsTo_of_tendsto_stripPoint {θ : G.Thickening → X} {d : G.Dart} {q : X}
    (h : Tendsto (fun p : ℝ × ℝ≥0 => θ (G.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q)) :
    TendsTo θ d q := fun n t => by
  have hx : Tendsto (fun y : ℝ≥0 => ((((n : ℤ) : ℝ) + (t : ℝ)), y)) atTop (⊤ ×ˢ atTop) :=
    Filter.Tendsto.prodMk tendsto_top tendsto_id
  have h' : Tendsto (fun y : ℝ≥0 => θ (G.stripPoint d ((n : ℤ) + (t : ℝ)) y)) atTop (𝓝 q) :=
    Tendsto.comp (f := fun y : ℝ≥0 => ((((n : ℤ) : ℝ) + (t : ℝ)), y)) h hx
  refine h'.congr fun y => ?_
  rw [stripPoint_int_add, cycleDart_natCast]

/-- The strips of a boundary cycle run uniformly into one of the points missing from the
thickening. -/
theorem exists_tendsto_stripPoint [T2Space X] [CompactSpace X] {θ : G.Thickening → X}
    (hθ : IsOpenEmbedding θ) (hfin : (range θ)ᶜ.Finite) (d : G.Dart) :
    ∃ q ∉ range θ, Tendsto (fun p : ℝ × ℝ≥0 => θ (G.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q) := by
  have hc : Continuous fun p : ℝ × ℝ≥0 => θ (G.stripPoint d p.1 p.2) :=
    hθ.continuous.comp (continuous_stripPoint d)
  refine KneserMilnor.exists_tendsto_of_eventually_notMem hfin univ_mem hc.continuousOn
    (fun s hs => ?_) fun K hK hKd => ?_
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 hs
    obtain ⟨Y, hY⟩ := mem_atTop_sets.1 hb
    refine ⟨univ ×ˢ Ici Y, prod_mem_prod (by simp) (mem_atTop_sets.2 ⟨Y, fun y hy => hy⟩),
      fun p hp => hab ⟨?_, hY _ hp.2⟩, isPreconnected_univ.prod isPreconnected_Ici⟩
    rw [Filter.mem_top.1 ha]
    exact mem_univ _
  · have hKθ : K ⊆ range θ := fun x hx => not_not.1 fun h => disjoint_left.1 hKd hx h
    obtain ⟨Y, hY⟩ := ((hθ.isInducing.isCompact_preimage' hK hKθ).image
      G.height.continuous).bddAbove
    refine mem_of_superset (prod_mem_prod univ_mem (mem_atTop (Y + 1))) fun p hp h => ?_
    exact absurd (hY ⟨_, h, height_stripPoint d p.1 p.2⟩)
      (not_le.2 (lt_of_lt_of_le (lt_add_one Y) hp.2))

/-- Every point missing from the thickening is the end of the strips of a boundary cycle. -/
theorem exists_tendsTo_of_notMem [T2Space X] [CompactSpace X] {θ : G.Thickening → X}
    (hθ : IsOpenEmbedding θ) (hfin : (range θ)ᶜ.Finite) {q : X} (hq : q ∉ range θ)
    [(𝓝[≠] q).NeBot] : ∃ d, TendsTo θ d q := by
  choose e he hlim using exists_tendsto_stripPoint hθ hfin
  by_contra hno
  have hne : ∀ d, e d ≠ q := fun d h => hno ⟨d, tendsTo_of_tendsto_stripPoint (h ▸ hlim d)⟩
  choose A B hA hB hAB using fun d => t2_separation_nhds (hne d)
  have hY' : ∀ d, ∃ y : ℝ≥0, ∀ x : ℝ, ∀ z, y ≤ z → θ (G.stripPoint d x z) ∈ A d := fun d => by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 (mem_map.1 (hlim d (hA d)))
    obtain ⟨y, hy⟩ := mem_atTop_sets.1 hb
    refine ⟨y, fun x z hz => hab (show (x, z) ∈ a ×ˢ b from ⟨?_, hy z hz⟩)⟩
    rw [Filter.mem_top.1 ha]
    exact mem_univ _
  choose y hy using hY'
  obtain ⟨Ymax, hYmax⟩ := Finite.bddAbove_range y
  -- near `q` the height is large and all ends are far
  have hS : range θ ∈ 𝓝[≠] q := mem_of_superset (inter_mem (nhdsWithin_le_nhds
    ((hfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    (self_mem_nhdsWithin (a := q) (s := {q}ᶜ))) fun x hx => not_not.1 fun h => hx.1 ⟨h, hx.2⟩
  have hC := ((isCompact_height_le G (Ymax + 1)).image hθ.continuous).isClosed.isOpen_compl.mem_nhds
    (show q ∈ (θ '' _)ᶜ from fun ⟨z, _, hz⟩ => hq ⟨z, hz⟩)
  obtain ⟨x, ⟨⟨z, rfl⟩, hzC⟩, hzB⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem hS
    (nhdsWithin_le_nhds hC)) (nhdsWithin_le_nhds ((iInter_mem.2 fun d => hB d))))
  have hh : Ymax + 1 < G.height z := not_le.1 fun h => hzC ⟨z, h, rfl⟩
  obtain ⟨d, hd⟩ := exists_mem_endSet (ne_of_gt (lt_of_le_of_lt zero_le hh))
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (G.endCoord d z)
  refine disjoint_left.1 (hAB d) ?_ (mem_iInter.1 hzB d)
  rw [eq_stripPoint hd hx]
  exact hy d x _ (((hYmax ⟨d, rfl⟩).trans (le_self_add)).trans hh.le)

/-- A boundary cycle is null-homotopic where the puncture into which it runs is filled. -/
theorem homotopicRel_const_of_tendsto (j : C(G.Thickening, X)) {d : G.Dart} {q : X}
    (h : Tendsto (fun p : ℝ × ℝ≥0 => j (G.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q)) :
    ((j.comp G.toThickening).comp (isWalk_cycleWord d).toMap).HomotopicRel
      (ContinuousMap.const I (j (G.stripPoint d 0 0))) {0, 1} := by
  classical
  set n := G.cyclePeriod d
  let Hf : I × I → X := fun p => if p.2 = 1 then q else
    j (G.stripPoint d (n * (p.1 : ℝ)) (((p.2 : ℝ) / (1 - p.2)).toNNReal))
  have hHf : Continuous Hf := continuous_iff_continuousAt.2 fun ⟨t, s⟩ => by
    have hne : ∀ᶠ p : I × I in 𝓝 (t, s), s ≠ 1 → p.2 ≠ 1 := by
      by_cases hs : s = 1
      · exact Eventually.of_forall fun p h => absurd hs h
      · exact (continuous_snd.continuousAt.eventually_ne hs).mono fun p h _ => h
    by_cases hs : s = 1
    · subst hs
      rw [ContinuousAt, show Hf (t, 1) = q from if_pos rfl]
      intro N hN
      rw [mem_map]
      obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 (h hN)
      obtain ⟨Y, hY⟩ := mem_atTop_sets.1 hb
      have hlt : (Y : ℝ) / (Y + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (show (Y : ℝ) / (Y + 1) < (((t, (1 : I)) : I × I).2 : ℝ) from hlt))]
        with p hp
      show Hf p ∈ N
      by_cases hp1 : p.2 = 1
      · rw [show Hf p = q from if_pos hp1]
        exact mem_of_mem_nhds hN
      · rw [show Hf p = _ from if_neg hp1]
        refine hab (show ((n : ℝ) * (p.1 : ℝ), ((p.2 : ℝ) / (1 - p.2)).toNNReal) ∈ a ×ˢ b from
          ⟨by rw [Filter.mem_top.1 ha]; exact mem_univ _, hY _ ?_⟩)
        have hp' : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h => hp1 (Subtype.ext h)
        rw [← NNReal.coe_le_coe,
          Real.coe_toNNReal _ (div_nonneg p.2.2.1 (by linarith)), le_div_iff₀ (by linarith)]
        have h' := (div_lt_iff₀ (by positivity)).1 hp
        simp only [Function.comp_apply] at h'
        nlinarith
    · refine ContinuousAt.congr ?_ (hne.mono fun p hp => (if_neg (hp hs)).symm)
      refine j.continuous.continuousAt.comp
        ((continuous_stripPoint d).continuousAt.comp (ContinuousAt.prodMk (by fun_prop) ?_))
      refine continuous_real_toNNReal.continuousAt.comp (ContinuousAt.div (by fun_prop)
        (by fun_prop) ?_)
      exact sub_ne_zero.2 fun h => hs (Subtype.ext h.symm)
  let H : C(I × I, X) := ⟨Hf, hHf⟩
  -- the sides agree, so the bottom is the top conjugated by a side
  have hside : ∀ s, H (1, s) = H (0, s) := fun s => by
    show Hf (1, s) = Hf (0, s)
    simp only [Hf]
    split_ifs with hs
    · rfl
    · have := stripPoint_add_period (G := G) d 0 1 (((s : ℝ) / (1 - s)).toNNReal)
      simp only [Int.cast_one, one_mul, zero_add] at this
      simp [n, this]
  have hbot : ∀ t, H (t, 0) = (j.comp G.toThickening) ((isWalk_cycleWord d).toMap t) := fun t => by
    show Hf (t, 0) = _
    rw [show Hf (t, 0) = _ from if_neg zero_ne_one]
    simp only [Set.Icc.coe_zero, zero_div, Real.toNNReal_zero, ContinuousMap.comp_apply,
      IsWalk.toMap_apply, length_cycleWord]
    refine congrArg j ?_
    have hpos : 0 < n := G.cyclePeriod_pos d
    rw [pathPoint, if_neg (List.ne_nil_of_length_pos (by rw [length_cycleWord]; exact hpos))]
    simp only [length_cycleWord]
    set i := min ⌊(n : ℝ) * t⌋₊ (n - 1)
    have hi : i < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hfl : (⌊(n : ℝ) * t⌋₊ : ℝ) ≤ n * t := Nat.floor_le (by have := t.2.1; positivity)
    have hmem : (n : ℝ) * t - i ∈ Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have : (i : ℝ) ≤ ⌊(n : ℝ) * t⌋₊ := Nat.cast_le.2 (min_le_left _ _)
        linarith
      · rcases le_total ⌊(n : ℝ) * t⌋₊ (n - 1) with hle | hle
        · rw [show i = ⌊(n : ℝ) * t⌋₊ from min_eq_left hle]
          have := Nat.lt_floor_add_one ((n : ℝ) * t)
          linarith
        · rw [show i = n - 1 from min_eq_right hle, Nat.cast_sub (by omega)]
          have := mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (α := ℝ) n)
          push_cast
          linarith
    rw [Set.projIcc_of_mem zero_le_one hmem]
    have hstrip := stripPoint_int_add (G := G) d i ⟨_, hmem⟩ 0
    rw [show ((i : ℤ) : ℝ) + ((n : ℝ) * t - i) = n * t by push_cast; ring] at hstrip
    rw [hstrip, cycleDart_natCast]
    refine congrArg (fun e => Thickening.mk e _ 0) ?_
    rw [List.getD_eq_getElem _ _ (by rw [length_cycleWord]; exact hi)]
    simp [cycleWord]
  have h00 : H (0, 0) = j (G.stripPoint d 0 0) := by
    show Hf (0, 0) = _
    simp [Hf]
  have htop : ∀ t, H (t, 1) = q := fun t => if_pos rfl
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bot : Path ((0, 0) : I × I) (1, 0) :=
    { toFun := fun t => (t, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let lft : Path ((0, 0) : I × I) (0, 1) :=
    { toFun := fun t => (0, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let top : Path ((0, 1) : I × I) (1, 1) :=
    { toFun := fun t => (t, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let rgt : Path ((1, 0) : I × I) (1, 1) :=
    { toFun := fun t => (1, t), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let γ : Path (j (G.stripPoint d 0 0)) q :=
    (lft.map H.continuous).cast h00.symm (htop 0).symm
  have h10 : H (1, 0) = j (G.stripPoint d 0 0) := (hside 0).trans h00
  let loop : Path (j (G.stripPoint d 0 0)) (j (G.stripPoint d 0 0)) :=
    (bot.map H.continuous).cast h00.symm h10.symm
  have hsq : ((bot.trans rgt).map H.continuous).Homotopic ((lft.trans top).map H.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map H
  have hsq' : (loop.trans γ).Homotopic (γ.trans (Path.refl q)) := by
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) hsq
    · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, loop, γ, Path.cast_coe]
      split_ifs
      · rfl
      · exact (hside _).symm.trans rfl
    · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, γ, Path.cast_coe,
        Path.refl_apply]
      split_ifs
      · rfl
      · exact (htop _).symm
  have hloop : loop.Homotopic (Path.refl _) := by
    rw [← Path.Homotopic.Quotient.eq] at hsq' ⊢
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at hsq'
    have := congrArg (fun a => a.trans (Path.Homotopic.Quotient.mk γ).symm) hsq'
    simpa using this
  obtain ⟨K⟩ := hloop
  refine ⟨{ toFun := K, continuous_toFun := K.continuous
            map_zero_left := fun t => (K.apply_zero t).trans (hbot t)
            map_one_left := fun t => K.apply_one t
            prop' := fun s t ht => ?_ }⟩
  exact (K.eq_fst s ht).trans (hbot t)

end FatGraph

end Surface
