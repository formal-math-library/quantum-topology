/-
The strips of the blown up cycles run into the punctures of the glued surface.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.MonogonProngs
import Canon.Lemmas.Surface.FatGraph.Gluing.Identify
import Canon.Lemmas.Surface.FatGraph.StripCharts
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Ends
import Mathlib.Analysis.Real.Cardinality

/-!
# The prongs at the ends of the strips

The identification of the glued surface off its punctures with the thickening of the blown up
graph sends the strips of a boundary cycle into the puncture at a zero of that cycle, and those
inside the circle of a marked vertex into the puncture at a zero round that vertex.  So the
puncture into which the strips of a cycle run has one prong exactly when the cycle is a monogon.

Route: high points of a cycle off the stems slide to high points of the same cycle
(`Surface.FatGraph.FatMap.Folding.Frame.exists_slide_mem`), they are the images of low points of
the lines of the cycle, and so the limit is at a zero of the profile
(`Surface.Collar.IsHeight.exists_zero_eq_of_near`).

## Main results

* `Surface.FatGraph.FatMap.GluingData.exists_spot_tendsTo`: the puncture and its prongs.
-/

noncomputable section

open Set Filter Topology unitInterval
open scoped NNReal

namespace Surface

namespace Collar

/-- A point near which there are arbitrarily low points of a periodic family of lines is the
bottom of the line at a zero of the height. -/
theorem IsHeight.exists_zero_eq_of_near {W H : ℝ} {δ : ℝ → ℝ} (h : IsHeight W δ)
    (hH : ∀ u, δ u < H) {X : Type*} [TopologicalSpace X] [T2Space X] {L : ℝ → ℝ → X}
    (hL : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (univ ×ˢ Icc 0 1))
    (hper : ∀ u l, L (u + W) l = L u l) {q : X}
    (hq : ∀ N ∈ 𝓝 q, ∀ ε > 0, ∃ u s, δ u ≤ s ∧ s ≤ ε ∧ s ≤ H ∧ L u (share δ H u s) ∈ N) :
    ∃ U, δ U = 0 ∧ L U 0 = q := by
  let g : ℝ × ℝ → ℝ := fun p => δ p.1 + p.2 * (H - δ p.1)
  have hg : Continuous g := by
    have := h.continuous
    fun_prop
  set K : Set (ℝ × ℝ) := Icc 0 W ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hLK : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) K := hL.mono (prod_mono (subset_univ _)
    Subset.rfl)
  have hε : ∀ ε > 0, ∃ p ∈ K, L p.1 p.2 = q ∧ g p ≤ ε := fun ε hε => by
    have hKε : IsCompact (K ∩ g ⁻¹' Iic ε) := hK.inter_right (isClosed_Iic.preimage hg)
    have hq' : q ∈ closure ((fun p : ℝ × ℝ => L p.1 p.2) '' (K ∩ g ⁻¹' Iic ε)) := by
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨u, s, hu, hsε, hsH, hN'⟩ := hq N hN ε hε
      obtain ⟨v, hv, e⟩ := Function.Periodic.exists_mem_Ico₀
        (f := fun u => (δ u, L u (share δ H u s)))
        (fun u => by simp only [share, h.periodic u, hper]) h.pos u
      simp only [Prod.mk.injEq] at e
      have hvs : δ v ≤ s := e.1 ▸ hu
      refine ⟨_, hN', (v, share δ H v s),
        ⟨⟨Ico_subset_Icc_self hv, share_mem (hH v) hvs hsH⟩, ?_⟩, e.2.symm⟩
      show δ v + share δ H v s * (H - δ v) ≤ ε
      rw [share, div_mul_cancel₀ _ (sub_pos.2 (hH v)).ne']
      linarith
    rw [(hKε.image_of_continuousOn (hLK.mono inter_subset_left)).isClosed.closure_eq] at hq'
    obtain ⟨p, ⟨hp, hpε⟩, e⟩ := hq'
    exact ⟨p, hp, e, hpε⟩
  obtain ⟨p₁, hp₁, e₁, -⟩ := hε 1 one_pos
  obtain ⟨⟨U, l⟩, ⟨hp, e⟩, hmin⟩ :=
    (hK.of_isClosed_subset (hLK.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left).exists_isMinOn (s := K ∩ (fun p : ℝ × ℝ => L p.1 p.2) ⁻¹' {q})
      ⟨p₁, hp₁, e₁⟩ hg.continuousOn
  have h0 : g (U, l) ≤ 0 := le_of_forall_pos_le_add fun ε hε' => by
    obtain ⟨p, hp, e, hg⟩ := hε ε hε'
    rw [zero_add]
    exact (isMinOn_iff.1 hmin p ⟨hp, e⟩).trans hg
  have h1 : 0 ≤ l * (H - δ U) := mul_nonneg hp.2.1 (sub_pos.2 (hH U)).le
  have h2 : δ U = 0 := le_antisymm (by simp only [g] at h0; linarith) (h.nonneg U)
  have h3 : l = 0 := (mul_eq_zero.1 (le_antisymm (by simp only [g] at h0; linarith [h.nonneg U])
    h1)).resolve_right (sub_pos.2 (hH U)).ne'
  exact ⟨U, h2, by subst h3; exact e⟩

end Collar

namespace FatGraph

variable {G : FatGraph}

/-- The edge at a corner, the one before it and the circle outside are on one cycle. -/
theorem sameCycle_edgeDart_backDart (e : G.Dart) :
    G.blowUp.nextPerm.SameCycle (G.edgeDart e) (G.edgeDart (G.backDart e)) ∧
      ∀ h : e ∈ G.marked, G.blowUp.nextPerm.SameCycle (G.edgeDart e) (G.circleDart h true) := by
  have step : ∀ {x y : G.blowUp.Dart}, G.blowUp.next x = y →
      G.blowUp.nextPerm.SameCycle y x := fun {x y} h => by
    rw [← h, show G.blowUp.next x = G.blowUp.nextPerm x from rfl,
      Equiv.Perm.sameCycle_apply_left]
  by_cases h : e ∈ G.marked
  · exact ⟨(step (next_circleDart h)).trans (step (next_inl_backDart h)),
      fun h => step (next_circleDart h)⟩
  · exact ⟨step (next_inl_of_notMem h), fun h' => absurd h' h⟩

/-- Corners of one cycle have their edges on one cycle of the blown up graph. -/
theorem sameCycle_edgeDart {d e : G.Dart} (h : G.nextPerm.SameCycle d e) :
    G.blowUp.nextPerm.SameCycle (G.edgeDart d) (G.edgeDart e) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ih.trans ?_
    have h := (sameCycle_edgeDart_backDart (G.nextPerm ((G.nextPerm ^ n) d))).1.symm
    rwa [show G.nextPerm ((G.nextPerm ^ n) d) = G.next ((G.nextPerm ^ n) d) from rfl,
      backDart_next] at h

/-- The inner circle of a marked vertex is one cycle. -/
theorem sameCycle_circleDart {a b : G.Dart} (ha : a ∈ G.marked) (hb : b ∈ G.marked)
    (h : G.σ.SameCycle a b) :
    G.blowUp.nextPerm.SameCycle (G.circleDart ha false) (G.circleDart hb false) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    have hn : (G.σ ^ n) a ∈ G.marked := (sameVertex_σ_pow a n).mem_marked.1 ha
    have h := Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl G.blowUp.nextPerm
      (G.circleDart ((G.σ_mem_marked _).2 hn) false))
    rw [show G.blowUp.nextPerm (G.circleDart ((G.σ_mem_marked _).2 hn) false) =
      G.circleDart hn false from next_circleDart_σ hn] at h
    simp only [pow_succ', Equiv.Perm.mul_apply]
    exact (ih hn).trans h

/-- A point up a strip of a cycle is in the end of the cycle. -/
theorem stripPt_mem_endSet {d x : G.Dart} (h : G.nextPerm.SameCycle d x) {t y : ℝ} (hy : 0 < y) :
    G.stripPt x t y ∈ G.endSet d := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  refine ⟨(Real.toNNReal_pos.2 hy).ne', (n : ℤ), ?_⟩
  rw [cycleDart_natCast, ← FatGraph.nextPerm_pow_apply]

namespace FatMap

namespace Folding

open Rectangles

variable {g : FatMap G G} {R : g.Folding} (F : R.Frame)

namespace Frame

variable {tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening}
  [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening]

/-- High points of a cycle which do not slide to infinity slide to high points of the cycle. -/
theorem exists_slide_mem (hT : F.IsStemTubes tube) (d : G.blowUp.Dart) (Y : ℝ≥0) :
    ∃ Y' : ℝ≥0, ∀ z w : G.blowUp.Thickening, Y' < G.blowUp.height z → z ∈ G.blowUp.endSet d →
      ArcCollapse.slide tube 1 z = w → w ∈ G.blowUp.endSet d ∧ Y < G.blowUp.height w := by
  let U : Set (OnePoint G.blowUp.Thickening) := ((↑) '' {w | G.blowUp.height w ≤ Y})ᶜ
  have hU : IsOpen U := ((G.blowUp.isCompact_height_le Y).image
    OnePoint.continuous_coe).isClosed.isOpen_compl
  have hinf : ∀ t : ℝ, ArcCollapse.slide tube t (OnePoint.infty : OnePoint G.blowUp.Thickening) =
      OnePoint.infty := ArcCollapse.slide_of_notMem fun i ⟨p, hp, h⟩ =>
    hp.2.1.ne' (hT.eq_infty i p (ArcCollapse.inner_subset_box hp) h)
  have hc := hT.isTubes.continuous_slide
  have hev : ∀ᶠ x : OnePoint G.blowUp.Thickening in 𝓝 OnePoint.infty, ∀ t ∈ (univ : Set I),
      ArcCollapse.slide tube t x ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    refine (hc.comp continuous_swap).continuousAt.eventually (hU.mem_nhds ?_)
    show ArcCollapse.slide tube t OnePoint.infty ∈ U
    rw [hinf]
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨s, ⟨-, hs⟩, hsU⟩ := OnePoint.hasBasis_nhds_infty.eventually_iff.1 hev
  obtain ⟨Y', hY'⟩ := (hs.image G.blowUp.height.continuous).bddAbove
  refine ⟨Y', fun z w hz hzd hw => ?_⟩
  have hzs : z ∉ s := fun h => hz.not_ge (hY' ⟨z, h, rfl⟩)
  have hzU := hsU (Or.inl (mem_image_of_mem OnePoint.some (show z ∈ sᶜ from hzs)))
  let γ : I → OnePoint G.blowUp.Thickening := fun t => ArcCollapse.slide tube t z
  have hγ : ∀ t, γ t ∈ range ((↑) : G.blowUp.Thickening → OnePoint G.blowUp.Thickening) :=
      fun t => by
    rcases t.2.2.eq_or_lt with h | h
    · exact ⟨w, by simp only [γ, h, hw]⟩
    · refine OnePoint.ne_infty_iff_exists.1 fun e => OnePoint.coe_ne_infty z ?_
      exact hT.isTubes.slide_inj ⟨t.2.1, h⟩ (e.trans (hinf t).symm)
  set C : Set G.blowUp.Thickening := (↑) ⁻¹' range γ
  have hC : IsPreconnected C := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset (range_subset_iff.2 hγ)]
    exact isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))
  have hCY : ∀ x ∈ C, Y < G.blowUp.height x := fun x ⟨t, ht⟩ =>
    not_le.1 fun h => hzU t (mem_univ t) ⟨x, h, ht.symm⟩
  have hwC : w ∈ C := ⟨1, hw⟩
  refine ⟨?_, hCY w hwC⟩
  refine hC.subset_left_of_subset_union (isOpen_endSet d)
    (isOpen_biUnion fun e (_ : ¬ G.blowUp.OnCycle d e) => isOpen_endSet e) ?_ ?_
    (show (C ∩ G.blowUp.endSet d).Nonempty from ⟨z, ⟨0, hT.isTubes.slide_zero _⟩, hzd⟩) hwC
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx'
    exact he (onCycle_of_mem_endSet hx hxe)
  · intro x hx
    obtain ⟨e, he⟩ := exists_mem_endSet (G := G.blowUp) (z := x) (pos_of_gt (hCY x hx)).ne'
    by_cases h : G.blowUp.OnCycle d e
    · exact Or.inl (mem_endSet_of_onCycle h he)
    · exact Or.inr (mem_iUnion₂.2 ⟨e, h, he⟩)

/-- A map undoing the folded map takes the slides of the high points of a cycle near the limit of
its strips. -/
theorem exists_apply_slide_mem (hT : F.IsStemTubes tube)
    {φ : G.blowUp.Thickening → R.panels.Space} {d : G.blowUp.Dart} {q : R.panels.Space}
    (h : Tendsto (fun p : ℝ × ℝ≥0 => φ (G.blowUp.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q))
    {N : Set R.panels.Space} (hN : N ∈ 𝓝 q) :
    ∃ Y : ℝ≥0, ∀ z w : G.blowUp.Thickening, Y < G.blowUp.height z → z ∈ G.blowUp.endSet d →
      ArcCollapse.slide tube 1 z = w → φ w ∈ N := by
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 (h hN)
  obtain ⟨Y₀, hY₀⟩ := mem_atTop_sets.1 hb
  obtain ⟨Y, hY⟩ := F.exists_slide_mem hT d Y₀
  refine ⟨Y, fun z w h1 h2 h3 => ?_⟩
  obtain ⟨h4, h5⟩ := hY z w h1 h2 h3
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (G.blowUp.endCoord d w)
  rw [eq_stripPoint h4 hx]
  refine hab (show (x, G.blowUp.height w) ∈ a ×ˢ b from ⟨?_, hY₀ _ h5.le⟩)
  rw [Filter.mem_top.1 ha]
  exact mem_univ _

omit [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening] in
/-- At a low level a band of a cycle has a place off the stems. -/
theorem exists_cycleBand_notMem (e : G.Dart) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ θ, ∀ i, G.cycleBand e θ ρ ∉ F.stemSet i := by
  have hc : (⋃ i, {θ | G.cycleBand e θ ρ ∈ F.stemSet i}).Countable := by
    refine countable_iUnion fun i => ?_
    rcases eq_empty_or_nonempty {θ | G.cycleBand e θ ρ ∈ F.stemSet i} with h | ⟨θ₀, hθ₀⟩
    · rw [h]
      exact countable_empty
    refine (countable_range fun n : ℤ => θ₀ + 2 * n).mono fun θ hθ => ?_
    have key : ∀ {θ}, G.cycleBand e θ ρ ∈ F.stemSet i →
        G.cycleBand e θ ρ = F.cycleVal i 0 (ρ * F.level) := fun {θ} h => by
      have hI : ∀ {a s}, 0 ≤ a → s ∈ Icc a F.level → s / F.level ∈ Icc (0 : ℝ) 1 :=
        fun ha hs => ⟨div_nonneg (ha.trans hs.1) (F.level_pos e).le,
          (div_le_one (F.level_pos e)).2 hs.2⟩
      rcases h with ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩
      · have := level_eq_of_cycleBand_eq (hI (F.alongTips.foot_nonneg i) hs)
          (Ioo_subset_Icc_self hρ) e'
        rw [← e', ← this, div_mul_cancel₀ _ (F.level_pos e).ne']
      · exact absurd e'.symm
          (cycleBand_ne_vertexBand hρ (hI (F.crossTips.foot_nonneg i) hs))
    obtain ⟨-, n, -, hn⟩ := eq_of_cycleBand_eq hρ hρ ((key hθ).trans (key hθ₀).symm)
    exact ⟨n, hn.symm⟩
  obtain ⟨θ, hθ⟩ := (hc.dense_compl ℝ).nonempty
  exact ⟨θ, fun i h => hθ (mem_iUnion.2 ⟨i, h⟩)⟩

omit [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening] in
/-- At a low level a band round a vertex has a place off the stems. -/
theorem exists_vertexBand_notMem (e : G.Dart) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ θ, ∀ i, G.vertexBand e θ ρ ∉ F.stemSet i := by
  have hc : (⋃ i, {θ | G.vertexBand e θ ρ ∈ F.stemSet i}).Countable := by
    refine countable_iUnion fun i => ?_
    rcases eq_empty_or_nonempty {θ | G.vertexBand e θ ρ ∈ F.stemSet i} with h | ⟨θ₀, hθ₀⟩
    · rw [h]
      exact countable_empty
    refine (countable_range fun n : ℤ => θ₀ + 2 * n).mono fun θ hθ => ?_
    have key : ∀ {θ}, G.vertexBand e θ ρ ∈ F.stemSet i →
        G.vertexBand e θ ρ = F.vertexVal i 0 (ρ * F.level) := fun {θ} h => by
      have hI : ∀ {a s}, 0 ≤ a → s ∈ Icc a F.level → s / F.level ∈ Icc (0 : ℝ) 1 :=
        fun ha hs => ⟨div_nonneg (ha.trans hs.1) (F.level_pos e).le,
          (div_le_one (F.level_pos e)).2 hs.2⟩
      rcases h with ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩
      · exfalso
        have h1 := hI (F.alongTips.foot_nonneg i) hs
        rcases h1.1.eq_or_lt with h0 | h0
        · have e'' := e'
          rw [cycleVal, Collar.coneRead, (cycleBand_eq_infty_iff h1.1).2 h0.symm] at e''
          exact hρ.1.ne' ((vertexBand_eq_infty_iff hρ.1.le).1 e''.symm).1
        rcases h1.2.eq_or_lt with h2 | h2
        · rw [cycleVal, Collar.coneRead, h2] at e'
          set θ' := Collar.angle (F.alongTips.profile i) F.level 0 s
          obtain ⟨g1, g2⟩ := Contour.blockIndex_spec θ'
          have h3 := cycleBand_one ((G.nextPerm ^ Contour.blockIndex θ') i) ⟨g1, g2.le⟩
          rw [cycleBand_zpow, sub_add_cancel] at h3
          exact hρ.2.ne' (level_eq_of_vertexBand_eq ⟨zero_le_one, le_rfl⟩
            (Ioo_subset_Icc_self hρ) (h3.symm.trans e'))
        · exact cycleBand_ne_vertexBand ⟨h0, h2⟩ (Ioo_subset_Icc_self hρ) e'
      · have := level_eq_of_vertexBand_eq (hI (F.crossTips.foot_nonneg i) hs)
          (Ioo_subset_Icc_self hρ) e'
        rw [← e', ← this, div_mul_cancel₀ _ (F.level_pos e).ne']
    obtain ⟨-, n, -, hn⟩ := eq_of_vertexBand_eq hρ hρ ((key hθ).trans (key hθ₀).symm)
    exact ⟨n, hn.symm⟩
  obtain ⟨θ, hθ⟩ := (hc.dense_compl ℝ).nonempty
  exact ⟨θ, fun i h => hθ (mem_iUnion.2 ⟨i, h⟩)⟩

omit [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening] in
/-- A point off the stems does not slide to infinity. -/
theorem exists_slide_eq_coe (hT : F.IsStemTubes tube) {z : G.blowUp.Thickening}
    (hz : ∀ i, ↑z ∉ F.stemSet i) :
    ∃ w : G.blowUp.Thickening, ArcCollapse.slide tube 1 z = w := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun h =>
    (eq_infty_or hT h).elim (OnePoint.coe_ne_infty z) fun ⟨i, hi, _⟩ => hz i hi
  exact ⟨w, hw.symm⟩

/-- A small level above a given height. -/
private theorem exists_small_level {ε H : ℝ} (hε : 0 < ε) (hH : 0 < H) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ρ * H ≤ ε ∧ ρ * H ≤ H ∧ Y < 1 / (2 * ρ) - 1 ∧
      Y < 1 / ρ - 1 := by
  refine ⟨min (1 / 4) (min (ε / H) (1 / (2 * (Y + 2)))), lt_min (by norm_num) (lt_min
    (div_pos hε hH) (by positivity)), ?_, ?_, ?_, ?_⟩
  all_goals set ρ := min (1 / 4 : ℝ) (min (ε / H) (1 / (2 * (Y + 2))))
  all_goals have h1 : ρ ≤ 1 / 4 := min_le_left _ _
  all_goals have h2 : ρ ≤ ε / H := (min_le_right _ _).trans (min_le_left _ _)
  all_goals have h3 : ρ ≤ 1 / (2 * (Y + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  · linarith
  · exact (le_div_iff₀ hH).1 h2
  · exact mul_le_of_le_one_left hH.le (by linarith)
  · have h0 : 0 < ρ := lt_min (by norm_num) (lt_min (div_pos hε hH) (by positivity))
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : Y + 2 ≤ 1 / (2 * ρ) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have h5 : 1 / (2 * ρ) ≤ 1 / ρ :=
      one_div_le_one_div_of_le h0 (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- The strips along a boundary cycle run into the puncture at its zero. -/
theorem exists_tendsto_longSpot (hT : F.IsStemTubes tube)
    {φ : G.blowUp.Thickening → R.panels.Space}
    (hφ : ∀ x (z : G.blowUp.Thickening),
      F.foldMap tube x = (z : OnePoint G.blowUp.Thickening) → φ z = x)
    {d : G.blowUp.Dart} {q : R.panels.Space}
    (h : Tendsto (fun p : ℝ × ℝ≥0 => φ (G.blowUp.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q))
    {e : G.Dart} (hd : G.blowUp.nextPerm.SameCycle d (G.edgeDart e)) :
    ∃ a : G.Dart × ℝ, G.nextPerm.SameCycle e a.1 ∧ a.2 ∈ Ico 0 (R.len a.1) ∧
      R.along.height a.1 a.2 = 0 ∧
      R.panels.pt (R.shape.spotPoint (R.longSpot a)) = q := by
  have hper : ∀ u l, R.cycleLinePt e (u + 2 * orderOf G.nextPerm) l = R.cycleLinePt e u l :=
    fun u l => by
      have := R.cycleLinePt_zpow e (orderOf G.nextPerm) u l
      rw [zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.one_apply, Int.cast_natCast] at this
      exact this.symm
  obtain ⟨U, hU, hUq⟩ : ∃ U, F.alongTips.profile e U = 0 ∧ R.cycleLinePt e U 0 = q := by
    refine (F.isHeight_along e).exists_zero_eq_of_near (F.along_profile_lt e)
      (R.continuousOn_cycleLinePt e) hper fun N hN ε hε => ?_
    obtain ⟨Y, hY⟩ := F.exists_apply_slide_mem hT h hN
    obtain ⟨ρ, h0, h2, hρε, hρH, -, hρY⟩ :=
      exists_small_level hε (F.level_pos e) Y Y.coe_nonneg
    obtain ⟨θ, hθ⟩ := F.exists_cycleBand_notMem e ⟨h0, by linarith⟩
    obtain ⟨u, hu, hu'⟩ := (F.isHeight_along e).exists_back (F.along_profile_lt e) h0.le θ
    refine ⟨u, ρ * F.level, hu, hρε, hρH, ?_⟩
    have hval : F.cycleVal e u (ρ * F.level) = G.cycleBand e θ ρ := by
      rw [cycleVal, Collar.coneRead, hu'.resolve_left h0.ne',
        mul_div_cancel_right₀ _ (F.level_pos e).ne']
    set e' := (G.nextPerm ^ Contour.blockIndex θ) e
    set v := θ - 2 * Contour.blockIndex θ
    have hv : v ∈ Icc (-1 : ℝ) 1 := Ico_subset_Icc_self (Contour.blockIndex_spec θ)
    set z := G.cyclePt e' v (1 / ρ - 1)
    have hz : G.cycleBand e θ ρ = z := by rw [cycleBand, if_neg (not_le.2 h0)]
    obtain ⟨w, hw⟩ := F.exists_slide_eq_coe hT (z := z) (fun i => hz ▸ hθ i)
    have hl := Collar.share_mem (F.along_profile_lt e u) hu hρH
    have hx : F.foldMap tube (R.cycleLinePt e u
        (Collar.share (F.alongTips.profile e) F.level u (ρ * F.level))) = w := by
      rw [foldMap_cycleLinePt hT e u hl, cycleLift, Collar.share,
        div_mul_cancel₀ _ (sub_pos.2 (F.along_profile_lt e u)).ne', add_sub_cancel, hval, hz, hw]
    rw [← hφ _ _ hx]
    have hr : (Y : ℝ) < G.blowUp.height z := hρY.trans_le (le_height_cyclePt e' hv _)
    refine hY z w (by exact_mod_cast hr) ?_ hw
    have he : G.blowUp.nextPerm.SameCycle d (G.edgeDart e') :=
      hd.trans (sameCycle_edgeDart ⟨_, rfl⟩)
    obtain ⟨hb, hc⟩ := sameCycle_edgeDart_backDart e'
    have hvv := abs_le.2 hv
    have hr0 : 0 < 1 / ρ - 1 := lt_of_le_of_lt Y.coe_nonneg hρY
    show G.cyclePt e' v (1 / ρ - 1) ∈ G.blowUp.endSet d
    unfold cyclePt halfPt
    split_ifs
    · exact stripPt_mem_endSet (he.trans (hc ‹_›)) (by linarith)
    · exact stripPt_mem_endSet he (by linarith)
    · exact stripPt_mem_endSet (he.trans hb) (by linarith)
    · exact stripPt_mem_endSet he (by linarith)
    · exact stripPt_mem_endSet (he.trans hb) (by linarith)
  obtain ⟨n, k, t, -, ht, hx⟩ :=
    Contour.exists_lift (π := G.nextPerm) R.len_pos e (R.along.profilePos e U)
  set a : G.Dart × ℝ := ((G.nextPerm ^ n) e, t)
  have la : Contour.LiesAt G.nextPerm R.len e (R.along.profilePos e U) a :=
    ⟨n, k, rfl, Ico_subset_Icc_self ht, hx.symm⟩
  have ha0 : R.along.height a.1 a.2 = 0 := by
    rw [la.height_eq]
    exact le_antisymm ((F.alongTips.height_le_profile e U).trans hU.le) (R.along.height_nonneg _ _)
  refine ⟨a, ⟨n, by simp [a]⟩, ht, ha0, ?_⟩
  rw [← hUq, R.cycleLinePt_zero e U la,
    R.spot_of_inRect (R.inRect_longPt (Ico_subset_Icc_self ht))]
  refine R.panels.pt_eq_pt.2 (R.gluedSetoid_iff.2 ?_)
  rw [R.unzee_point]
  exact ((samePoint_edge_longSpot (a := a) (Ico_subset_Icc_self ht)).related
    (R.inRect_longPt (Ico_subset_Icc_self ht))).symm

/-- The strips inside the circle of a marked vertex run into the puncture at its zero. -/
theorem exists_tendsto_shortSpot (hT : F.IsStemTubes tube)
    {φ : G.blowUp.Thickening → R.panels.Space}
    (hφ : ∀ x (z : G.blowUp.Thickening),
      F.foldMap tube x = (z : OnePoint G.blowUp.Thickening) → φ z = x)
    {d : G.blowUp.Dart} {q : R.panels.Space}
    (h : Tendsto (fun p : ℝ × ℝ≥0 => φ (G.blowUp.stripPoint d p.1 p.2)) (⊤ ×ˢ atTop) (𝓝 q))
    {e : G.Dart} (he : e ∈ G.marked)
    (hd : G.blowUp.nextPerm.SameCycle d (G.circleDart he false)) :
    ∃ a : G.Dart × ℝ, G.SameVertex e a.1 ∧ a.2 ∈ Icc 0 (R.wid a.1) ∧
      R.cross.height a.1 a.2 = 0 ∧
      R.panels.pt (R.shape.spotPoint (R.shortSpot a)) = q := by
  have hper : ∀ u l, R.vertexLinePt e (u + 2 * orderOf G.σ) l = R.vertexLinePt e u l :=
    fun u l => by
      have := R.vertexLinePt_zpow e (orderOf G.σ) u l
      rw [zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.one_apply, Int.cast_natCast] at this
      exact this.symm
  obtain ⟨U, hU, hUq⟩ : ∃ U, F.crossTips.profile e U = 0 ∧ R.vertexLinePt e U 0 = q := by
    refine (F.isHeight_cross e).exists_zero_eq_of_near (F.cross_profile_lt e)
      (R.continuousOn_vertexLinePt e) hper fun N hN ε hε => ?_
    obtain ⟨Y, hY⟩ := F.exists_apply_slide_mem hT h hN
    obtain ⟨ρ, h0, h2, hρε, hρH, hρY, -⟩ :=
      exists_small_level hε (F.level_pos e) Y Y.coe_nonneg
    obtain ⟨θ, hθ⟩ := F.exists_vertexBand_notMem e ⟨h0, by linarith⟩
    obtain ⟨u, hu, hu'⟩ := (F.isHeight_cross e).exists_back (F.cross_profile_lt e) h0.le θ
    refine ⟨u, ρ * F.level, hu, hρε, hρH, ?_⟩
    have hval : F.vertexVal e u (ρ * F.level) = G.vertexBand e θ ρ := by
      rw [vertexVal, Collar.coneRead, hu'.resolve_left h0.ne',
        mul_div_cancel_right₀ _ (F.level_pos e).ne']
    have hm : (G.σ ^ Contour.blockIndex θ) e ∈ G.marked :=
      (SameVertex.mem_marked (a := e) ⟨_, rfl⟩).1 he
    set z := G.innerPt hm (θ - 2 * Contour.blockIndex θ) (1 / (2 * ρ) - 1)
    have hz : G.vertexBand e θ ρ = z := by
      rw [vertexBand, vertexSector, dif_pos hm, if_neg (not_le.2 h0), if_pos h2]
    obtain ⟨w, hw⟩ := F.exists_slide_eq_coe hT (z := z) (fun i => hz ▸ hθ i)
    have hl := Collar.share_mem (F.cross_profile_lt e u) hu hρH
    have hx : F.foldMap tube (R.vertexLinePt e u
        (Collar.share (F.crossTips.profile e) F.level u (ρ * F.level))) = w := by
      rw [foldMap_vertexLinePt hT e u hl, vertexLift, Collar.share,
        div_mul_cancel₀ _ (sub_pos.2 (F.cross_profile_lt e u)).ne', add_sub_cancel, hval, hz, hw]
    rw [← hφ _ _ hx]
    refine hY z w ?_ (stripPt_mem_endSet (hd.trans (sameCycle_circleDart he hm ⟨_, rfl⟩))
      (lt_of_le_of_lt Y.coe_nonneg hρY)) hw
    exact Real.lt_toNNReal_iff_coe_lt.2 hρY
  obtain ⟨n, k, t, -, ht, hx⟩ :=
    Contour.exists_lift (π := G.σ) R.wid_pos e (R.cross.profilePos e U)
  set a : G.Dart × ℝ := ((G.σ ^ n) e, t)
  have ha := Ico_subset_Icc_self ht
  have la : Contour.LiesAt G.σ R.wid e (R.cross.profilePos e U) a :=
    ⟨n, k, rfl, ha, hx.symm⟩
  have ha0 : R.cross.height a.1 a.2 = 0 := by
    rw [la.height_eq]
    exact le_antisymm ((F.crossTips.height_le_profile e U).trans hU.le) (R.cross.height_nonneg _ _)
  refine ⟨a, sameVertex_σ_pow e n, ha, ha0, ?_⟩
  rw [← hUq, R.vertexLinePt_zero e U la, R.spot_of_inRect (R.inRect_shortPt ha)]
  refine R.panels.pt_eq_pt.2 (R.gluedSetoid_iff.2 ?_)
  rw [R.unzee_point]
  exact ((SamePoint.related (Or.inl (unzee_edge_shortSpot ha)))
    (R.inRect_shortPt ha)).symm

end Frame

end Folding

namespace GluingData

variable {g : FatMap G G} {D : g.GluingData}

/-- Being a monogon is a property of the boundary cycle. -/
theorem isMonogonFace_congr {d e : G.Dart} (h : G.nextPerm.SameCycle d e) :
    D.IsMonogonFace d ↔ D.IsMonogonFace e := by
  have : ∀ c, G.SameFace d c ↔ G.SameFace e c := fun c => by
    rw [sameFace_iff, sameFace_iff]
    exact ⟨h.symm.trans, h.trans⟩
  simp only [IsMonogonFace, this]

/-- **The puncture of a cycle** of the blown up graph: the strips of the cycle run into the point
of a spot which has one prong exactly when the cycle is a monogon. -/
theorem exists_spot_tendsTo [T2Space G.blowUp.Thickening]
    [LocallyCompactSpace G.blowUp.Thickening] {F : D.toFolding.Frame}
    {tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening} (hT : F.IsStemTubes tube)
    (Ψ : ↥(D.toFolding.puncturesᶜ) ≃ₜ G.blowUp.Thickening)
    (hΨ : ∀ x : ↥(D.toFolding.puncturesᶜ),
      (Ψ x : OnePoint G.blowUp.Thickening) = F.foldMap tube x) (d : G.blowUp.Dart) :
    ∃ u, TendsTo (fun z => (Ψ.symm z : D.toFolding.panels.Space)) d
        (D.toFolding.panels.pt (D.toFolding.shape.spotPoint u)) ∧
      (D.toFolding.panels.prongs u = 1 ↔ D.IsMonogon d) := by
  set φ := fun z => (Ψ.symm z : D.toFolding.panels.Space)
  have hP := D.toFolding.finite_punctures
  have hφ : IsOpenEmbedding φ :=
    hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp Ψ.symm.isOpenEmbedding
  have hfin : (range φ)ᶜ.Finite := by
    rw [show φ = Subtype.val ∘ Ψ.symm from rfl, range_comp, Ψ.symm.surjective.range_eq,
      image_univ, Subtype.range_coe, compl_compl]
    exact hP
  have hx : ∀ x (z : G.blowUp.Thickening),
      F.foldMap tube x = (z : OnePoint G.blowUp.Thickening) → φ z = x := by
    intro x z h
    have hx : x ∈ D.toFolding.puncturesᶜ := fun h' =>
      OnePoint.coe_ne_infty z (h.symm.trans ((Folding.Frame.foldMap_eq_infty_iff hT x).2 h'))
    show (Ψ.symm z : D.toFolding.panels.Space) = x
    rw [← OnePoint.coe_injective ((hΨ ⟨x, hx⟩).trans h), Ψ.symm_apply_apply]
  obtain ⟨q, -, hq⟩ := exists_tendsto_stripPoint hφ hfin d
  obtain ⟨e, hd, hmono⟩ | ⟨u, rfl⟩ : (∃ e, G.blowUp.nextPerm.SameCycle d (G.edgeDart e) ∧
      (D.IsMonogon d ↔ D.IsMonogonFace e)) ∨
      ∃ u : {d // d ∈ G.marked}, d = Sum.inr (u, false) := by
    rcases d with e | ⟨u, b | b⟩
    · exact Or.inl ⟨e, Equiv.Perm.SameCycle.refl _ _, Iff.rfl⟩
    · exact Or.inr ⟨u, rfl⟩
    · have hm : G.σ u.1 ∈ G.marked := (G.σ_mem_marked _).2 u.2
      refine Or.inl ⟨G.σ u.1, ?_, Iff.rfl⟩
      have h := ((sameCycle_edgeDart_backDart (G.σ u.1)).2 hm).symm
      rwa [show G.circleDart hm true = Sum.inr (u, true) from
        congrArg Sum.inr (Prod.ext (Subtype.ext (G.σ.symm_apply_apply u.1)) rfl)] at h
  · obtain ⟨a, hea, ha, ha0, hu⟩ := F.exists_tendsto_longSpot hT hx hq hd
    refine ⟨_, tendsTo_of_tendsto_stripPoint (hu.symm ▸ hq), ?_⟩
    rw [prongs_longSpot_iff ha ha0, hmono]
    exact (isMonogonFace_congr hea).symm
  · have hm : G.σ u.1 ∈ G.marked := (G.σ_mem_marked _).2 u.2
    obtain ⟨a, hea, ha, ha0, hu⟩ := F.exists_tendsto_shortSpot hT hx hq hm (by
      rw [show G.circleDart hm false = Sum.inr (u, false) from
        congrArg Sum.inr (Prod.ext (Subtype.ext (G.σ.symm_apply_apply u.1)) rfl)]
      exact Equiv.Perm.SameCycle.refl _ _)
    exact ⟨_, tendsTo_of_tendsto_stripPoint (hu.symm ▸ hq),
      prongs_shortSpot_iff ((sameVertex_σ u.1).trans hea) ha ha0⟩

end GluingData

end FatMap

end FatGraph

end Surface

end
