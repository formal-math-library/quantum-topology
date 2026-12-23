import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatPairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BottomTangle
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegWindow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# Petals over a bottom below the holes

A flat link of the handlebody that is the petals over a planar tangle below the holes, with only
straight legs next to the holes, is one loop value for each circle times the vector of the
matching of the tangle: a disc below the holes holds both bottoms.

## Main results

* `Canon.BHMVPlanar.mk_eq_pow_smul_petalVector`
-/

noncomputable section

open Set Function Bundle
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open Canon.Skein.BoxAlgebra (flatPt rimSeg rimPoint rimLevel rimEnd)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- An injective continuous map has a continuous inverse on the image of a compact set. -/
theorem continuousOn_invFun_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {G : X → Y} (hG : Continuous G) (hinj : Injective G) {s : Set X}
    (hs : IsCompact s) : ContinuousOn (invFun G) (G '' s) := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨G '' (C ∩ s), ((hs.inter_left hC).image hG).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, u, hu, rfl⟩
    refine ⟨⟨u, ⟨?_, hu⟩, rfl⟩, u, hu, rfl⟩
    simpa [leftInverse_invFun hinj u] using hw
  · rintro ⟨⟨u, ⟨hu, -⟩, rfl⟩, hw⟩
    exact ⟨by simpa [leftInverse_invFun hinj u] using hu, hw⟩

/-- An increasing chart of an interval with given values at `-1` and `1`. -/
theorem exists_intervalChart {lo hi p q : ℝ} (hlo : lo < p) (hpq : p < q) (hhi : q < hi) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧ (∀ t, ξ t ∈ Ioo lo hi) ∧
      ξ (-1) = p ∧ ξ 1 = q := by
  have hw : 0 < hi - lo := by linarith
  obtain ⟨l₀, hl₀⟩ : (p - lo) / (hi - lo) ∈ range Real.sigmoid := Real.range_sigmoid ▸
    ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
  obtain ⟨l₁, hl₁⟩ : (q - lo) / (hi - lo) ∈ range Real.sigmoid := Real.range_sigmoid ▸
    ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
  have hl : l₀ < l₁ := Real.sigmoid_strictMono.lt_iff_lt.1
    (by rw [hl₀, hl₁]; exact div_lt_div_of_pos_right (by linarith) hw)
  refine ⟨fun t => lo + (hi - lo) * Real.sigmoid ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2), ?_,
    fun t => ?_, fun t => ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)))
  · have h : HasDerivAt
        (fun t => lo + (hi - lo) * Real.sigmoid ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2))
        ((hi - lo) * (Real.sigmoid ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2) *
          (1 - Real.sigmoid ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2)) * ((l₁ - l₀) / 2 * 1))) t :=
      (((Real.hasDerivAt_sigmoid _).comp t
        (((hasDerivAt_id t).const_mul _).add_const _)).const_mul _).const_add _
    rw [h.deriv]
    exact mul_pos hw (mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
      (by linarith))
  · have h₁ := Real.sigmoid_pos ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2)
    have h₂ := Real.sigmoid_lt_one ((l₁ - l₀) / 2 * t + (l₁ + l₀) / 2)
    simp only [mem_Ioo]
    constructor <;> nlinarith
  · simp only [show (l₁ - l₀) / 2 * (-1 : ℝ) + (l₁ + l₀) / 2 = l₀ by ring, hl₀,
      mul_div_cancel₀ _ hw.ne']
    ring
  · simp only [show (l₁ - l₀) / 2 * (1 : ℝ) + (l₁ + l₀) / 2 = l₁ by ring, hl₁,
      mul_div_cancel₀ _ hw.ne']
    ring

/-- A compact set inside an open interval is inside a chart of it between `-1` and `1`. -/
theorem exists_chart_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) {lo hi : ℝ} (h : lo < hi)
    (hK' : ∀ q ∈ K, q.1 ∈ Ioo lo hi) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧ (∀ t, ξ t ∈ Ioo lo hi) ∧
      ∀ q ∈ K, ∃ u : ℝ, |u| < 1 ∧ ξ u = q.1 := by
  obtain ⟨d, hd, hdK⟩ := hK.exists_forall_le'
    (f := fun q : ℝ × ℝ => min (q.1 - lo) (hi - q.1)) (a := 0) (by fun_prop)
    fun q hq => lt_min (sub_pos.2 (hK' q hq).1) (sub_pos.2 (hK' q hq).2)
  set e := min d ((hi - lo) / 2) / 2
  have he : 0 < e ∧ e < (hi - lo) / 2 ∧ e < d := by
    have h0 : 0 < min d ((hi - lo) / 2) := lt_min hd (by linarith)
    have h1 : min d ((hi - lo) / 2) ≤ d := min_le_left _ _
    have h2 : min d ((hi - lo) / 2) ≤ (hi - lo) / 2 := min_le_right _ _
    simp only [e]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ξ, hξs, hξ', hξ, h₀, h₁⟩ := exists_intervalChart (lo := lo) (hi := hi)
    (p := lo + e) (q := hi - e) (by linarith) (by linarith) (by linarith)
  refine ⟨ξ, hξs, hξ', hξ, fun q hq => ?_⟩
  obtain ⟨hq₁, hq₂⟩ := le_min_iff.1 (hdK q hq)
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    hξs.continuous.continuousOn (show q.1 ∈ Ioo (ξ (-1)) (ξ 1) by
      rw [h₀, h₁]; constructor <;> linarith)
  exact ⟨u, abs_lt.2 hu, eu⟩

/-- The squeeze of the levels above `-101/100` under the holes. -/
private def squeeze (t : ℝ) : ℝ := min t (-(101 / 100)) + max (t + 101 / 100) 0 / 42

private lemma squeeze_of_le {t : ℝ} (h : t ≤ -(101 / 100)) : squeeze t = t := by
  rw [squeeze, min_eq_left h, max_eq_right (by linarith)]; ring

private lemma squeeze_of_ge {t : ℝ} (h : -(101 / 100) ≤ t) :
    squeeze t = -(101 / 100) + (t + 101 / 100) / 42 := by
  rw [squeeze, min_eq_right h, max_eq_left (by linarith)]

private lemma strictMono_squeeze : StrictMono squeeze := fun s t h => by
  rcases le_total s (-(101 / 100)) with hs | hs <;> rcases le_total t (-(101 / 100)) with ht | ht
  · rw [squeeze_of_le hs, squeeze_of_le ht]; exact h
  · rw [squeeze_of_le hs, squeeze_of_ge ht]; linarith
  · linarith
  · rw [squeeze_of_ge hs, squeeze_of_ge ht]; linarith

variable {K : Type*} [Field K] {A : Kˣ} {δ : K}

/-- **Petals over a bottom.** A flat link that is the petals over a tangle below the holes has the
vector of its matching, times one loop value for each circle. -/
theorem mk_eq_pow_smul_petalVector {xr yl : ℝ} (hxr : 3 * g + 6 / 5 ≤ xr)
    (hyl : yl < -(3 / 2)) (hrect : xr ^ 2 + yl ^ 2 ≤ (3 * g + 2) ^ 2) {a : Fin g → ℕ}
    {U : Set (ℝ × ℝ)} {lo : ℝ}
    {c : ℕ} {D : PlanarMatching 0 (petalSize a)}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)
    (hU : IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U D c)
    (hUb : ∀ q ∈ U, 0 < q.1 ∧ q.1 < xr ∧ yl < q.2)
    (htop : ∀ q ∈ U, -(101 / 100) ≤ q.2 → ∃ r, q.1 = petalRow a r)
    (hsupp : (inSpace L).support =
      framed (𝓡 3) (slabMap id) '' planarLift (U ∪ ⋃ j, ⋃ i, petalStrand a j i)) :
    SkeinModule.mk _ K A L = δ ^ c • petalVector A δ a (TL.diagram δ D) := by
  classical
  have hps := isIntervalBundleWithZeroSection_regionProj g
  obtain ⟨L', hL'⟩ := exists_link_petalNet a D
  rw [petalVector_diagram hL']
  have hb₀ := isPlanarTangle_petalBottom a D
  have hbb : ∀ q ∈ petalBottom a D, 0 < q.1 ∧ q.1 < xr ∧ yl < q.2 := fun q hq => by
    obtain ⟨h1, h2, h3, -⟩ := mem_petalNet_bounds (petalNet_eq a D ▸ Or.inl hq : q ∈ petalNet a D)
    exact ⟨h1, by linarith, hyl.trans_le (abs_le.1 h3).1⟩
  have hbtop : ∀ q ∈ petalBottom a D, -(101 / 100) ≤ q.2 → ∃ r, q.1 = petalRow a r :=
    fun q hq h => (mem_petalNet_iff_of_leg a D ⟨by linarith,
      by linarith [(hb₀.level_mem hq).2]⟩).1 (petalNet_eq a D ▸ Or.inl hq)
  rw [petalNet_eq] at hL'
  have hcpt : ∀ {lo c U}, IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U D c →
      IsCompact U := fun h => by
    obtain ⟨P, O, rfl, hP, hO, -⟩ := h.exists_pieces
    exact (isCompact_iUnion fun z => (hP z).1).union (isCompact_iUnion fun i => (hO i).1)
  have hbox := (hcpt hU).union (hcpt hb₀)
  obtain ⟨ξ, hξs, hξ', hξ, hξu⟩ := exists_chart_of_isCompact hbox
    (show (0 : ℝ) < xr by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) fun q hq =>
      hq.elim (fun h => ⟨(hUb q h).1, (hUb q h).2.1⟩) fun h => ⟨(hbb q h).1, (hbb q h).2.1⟩
  obtain ⟨d, hd, hdK⟩ := hbox.exists_forall_le' (f := Prod.snd) (a := yl) (by fun_prop)
    fun q hq => hq.elim (fun h => (hUb q h).2.2) fun h => (hbb q h).2.2
  obtain ⟨η, hηs, hη', hη, hη₀, hη₁⟩ := exists_intervalChart (lo := yl) (hi := -1)
    (p := (yl + min d (-(3 / 2))) / 2) (q := -(201 / 200))
    (by linarith [lt_min hd hyl]) (by linarith [min_le_right d (-(3 / 2) : ℝ)]) (by norm_num)
  have hηd : η (-1) < -(3 / 2) ∧ ∀ q ∈ U ∪ petalBottom a D, η (-1) < q.2 := by
    have h1 := lt_min hd hyl
    exact ⟨by rw [hη₀]; linarith [min_le_right d (-(3 / 2) : ℝ)], fun q hq => by
      rw [hη₀]; linarith [min_le_left d (-(3 / 2) : ℝ), hdK q hq]⟩
  have hmξ := strictMono_of_deriv_pos hξ'
  have hmη := strictMono_of_deriv_pos hη'
  have hreg : ∀ w, bandChart ξ η w ∈ planarRegion g := fun w => by
    obtain ⟨h₁, h₂⟩ := hξ w.1
    obtain ⟨h₃, h₄⟩ := hη w.2
    exact mem_planarRegion.2 ⟨by simp only [bandChart]; nlinarith,
      fun i => by simp only [bandChart]; nlinarith [sq_nonneg (ξ w.1 - 3 * ((i : ℝ) + 1))]⟩
  have hGi := injective_bandChart hmξ hmη
  set W := slabWindow (contDiff_bandChart hξs hηs) hGi (det_bandChart_pos hξs hηs hξ' hη') hreg
    with hW
  obtain ⟨W', hrange, hspace, htube⟩ := Skein.BoxAlgebra.exists_coarse W
  have hbase : ∀ z : ℝ × ℝ, W'.base z = W.base ((2 : ℝ) • z) := fun z => by
    have h := W'.proj_space (flatPt z)
    rw [hspace, W.proj_space, Skein.BoxAlgebra.planeProj_flatPt] at h
    exact h.symm.trans (congrArg W.base (by ext <;> simp [planeProj, flatPt,
      Skein.Encircling.graphPt]))
  -- the ends of the legs in the chart
  have hx : ∀ r, ∃ u : ℝ, |u| < 1 ∧ ξ u = petalRow a r := fun r =>
    hξu (petalRow a r, -(4 / 5)) (.inr (hb₀.end_mem (.inr r)))
  choose x hx1 hx using hx
  have hxi : Injective x := fun r s e => (strictMono_petalRow a).injective (by rw [← hx, e, hx])
  set outer : Set (ℝ × ℝ) := (⋃ j, ⋃ i, petalStrand a j i) ∪
    {q | q.2 ∈ Ioc (-(201 / 200) : ℝ) (-(4 / 5)) ∧ ∃ r, q.1 = petalRow a r}
  have hstr : ∀ {q : ℝ × ℝ}, (q ∈ ⋃ j, ⋃ i, petalStrand a j i) → -(4 / 5) ≤ q.2 := by
    intro q hq
    obtain ⟨j, i, ((⟨-, hy, -⟩ | hq) | ⟨-, hy, -⟩)⟩ := mem_iUnion₂.1 hq
    exacts [hy, le_trans (by norm_num) (petalCap_cases hq).2.1.1, hy]
  -- what the disc shows of each link
  have key : ∀ {lo c U} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])},
      IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U D c →
      (∀ q ∈ U, η (-1) < q.2) →
      (∀ q ∈ U, -(101 / 100) ≤ q.2 → ∃ r, q.1 = petalRow a r) →
      (∀ q ∈ U, ∃ u : ℝ, |u| < 1 ∧ ξ u = q.1) →
      (inSpace L).support =
        framed (𝓡 3) (slabMap id) '' planarLift (U ∪ ⋃ j, ⋃ i, petalStrand a j i) →
      L.IsRegularShadow 𝓘(ℝ, ℝ × ℝ) (regionProj g) ∧ L.shadowCrossings (regionProj g) = ∅ ∧
      (∀ z ∈ L.support, differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (regionProj g) z.proj z.2 = 0) ∧
      W'.IsTransverseToRim L ∧
      regionProj g '' L.image \ W'.closedDisc (3 / 4) =
        Subtype.val ⁻¹' outer \ W'.closedDisc (3 / 4) ∧
      W'.rim L = range (rimPoint W Fin.elim0 x) ∧
      (∀ z w, W'.IsJoined L (rimPoint W Fin.elim0 x z) (rimPoint W Fin.elim0 x w) ↔
        w = z ∨ w = D.partner z) ∧
      W'.discCircles L = c := by
    intro lo c U L hU hUb htop hUu hsupp
    have hreg' := isRegularShadow_of_support hsupp
    have hmem : ∀ y : standardHandlebodyUnion [g], y ∈ L.image ↔
        (y.1 0, y.1 1) ∈ U ∪ (⋃ j, ⋃ i, petalStrand a j i) ∧ y.1 2 = 1 / 2 := fun y => by
      have himg : (Subtype.val : standardHandlebodyUnion [g] → Space) '' L.image =
          (inSpace L).image := by rw [inSpace, FramedLink.image_map]
      rw [← (Subtype.val_injective.mem_set_image (s := L.image)), himg, FramedLink.image, hsupp,
        proj_image_framed_planarLift]
      constructor
      · rintro ⟨q, hq, e⟩
        rw [← e]
        simpa using hq
      · rintro ⟨hq, h2⟩
        refine ⟨_, hq, ?_⟩
        ext i
        fin_cases i <;> simp [h2]
    have hinj : InjOn (regionProj g) L.image := fun y hy z hz e => by
      have e' := congrArg Subtype.val e
      simp only [coe_regionProj, Prod.mk.injEq] at e'
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [e'.1, e'.2, ((hmem y).1 hy).2.trans ((hmem z).1 hz).2.symm]
    have hleg : ∀ {q : ℝ × ℝ}, q.2 ∈ Icc (-(101 / 100) : ℝ) (-(4 / 5)) →
        (q ∈ U ↔ ∃ r, q.1 = petalRow a r) := fun {q} hq => by
      refine ⟨fun h => htop q h hq.1, fun ⟨r, hr⟩ => ?_⟩
      have := hU.mem_of_leg (strictMono_petalRow a).injective htop r hq
      rwa [← hr] at this
    -- the tangle in the square
    let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, squeeze q.2)
    have hφG : ∀ q ∈ U, φ q ∈ bandChart ξ η '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := fun q hq => by
      obtain ⟨u, hu, eu⟩ := hUu q hq
      obtain ⟨v, hv, ev⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        hηs.continuous.continuousOn (show squeeze q.2 ∈ Icc (η (-1)) (η 1) by
          rw [hη₁]
          refine ⟨?_, (strictMono_squeeze.monotone (hU.level_mem hq).2).trans
            (by rw [squeeze_of_ge (by norm_num)]; norm_num)⟩
          rcases le_total q.2 (-(101 / 100)) with h | h
          · rw [squeeze_of_le h]; exact (hUb q hq).le
          · rw [squeeze_of_ge h]; linarith [hηd.1])
      exact ⟨(u, v), ⟨abs_le.1 hu.le, hv⟩, Prod.ext eu ev⟩
    set f : ℝ × ℝ → ℝ × ℝ := fun q => invFun (bandChart ξ η) (φ q)
    have hfG : ∀ q ∈ U, bandChart ξ η (f q) = φ q := fun q hq =>
      invFun_eq (image_subset_range _ _ (hφG q hq))
    have hfe : ∀ q ∈ U, ∀ w, bandChart ξ η w = φ q → f q = w := fun q hq w e =>
      hGi ((hfG q hq).trans e.symm)
    have hf : ContinuousOn f U :=
      (continuousOn_invFun_image (contDiff_bandChart hξs hηs).continuous hGi
        (isCompact_Icc.prod isCompact_Icc)).comp
        (by unfold φ squeeze; fun_prop) hφG
    have hT : IsPlanarTangle Fin.elim0 x (-1) 1 (f '' U) D c := by
      refine hU.imageOn hf (fun p hp q hq e => ?_) (fun i => i.elim0) (fun r => ?_) fun p hp => ?_
      · have e' := congrArg (bandChart ξ η) e
        rw [hfG p hp, hfG q hq] at e'
        exact Prod.ext (congrArg Prod.fst e' :)
          (strictMono_squeeze.injective (congrArg Prod.snd e' :))
      · refine hfe _ (hU.end_mem (.inr r)) _ (Prod.ext (hx r) ?_)
        simp only [bandChart, φ, stripEnd, Sum.elim_inr, hη₁, squeeze_of_ge (show
          -(101 / 100 : ℝ) ≤ -(4 / 5) by norm_num)]
        norm_num
      · obtain ⟨w, ⟨-, hw⟩, e⟩ := hφG p hp
        rw [hfe p hp w e]
        have e2 : η w.2 = squeeze p.2 := congrArg Prod.snd e
        refine ⟨hw, fun h => ?_, fun h => strictMono_squeeze.injective ?_⟩
        · rw [h] at e2
          rcases le_total p.2 (-(101 / 100)) with h' | h'
          · rw [squeeze_of_le h'] at e2; linarith [hUb p hp]
          · rw [squeeze_of_ge h'] at e2; linarith [hηd.1]
        · rw [← e2, h, hη₁, squeeze_of_ge (by norm_num)]; norm_num
    have hT1 : ∀ w ∈ f '' U, |w.1| < 1 := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨u, hu, eu⟩ := hUu q hq
      have e : ξ (f q).1 = q.1 := congrArg Prod.fst (hfG q hq)
      rwa [hmξ.injective (e.trans eu.symm)]
    set S := bandChart ξ η ⁻¹' U
    have hTS : f '' U ⊆ S := by
      rintro _ ⟨q, hq, rfl⟩
      show bandChart ξ η (f q) ∈ U
      rw [hfG q hq]
      rcases le_total q.2 (-(101 / 100)) with h | h
      · simpa [φ, squeeze_of_le h] using hq
      · refine (hleg ⟨?_, ?_⟩).2 (htop q hq h) <;> simp only [φ, squeeze_of_ge h] <;>
          linarith [(hU.level_mem hq).2]
    have hS : ∀ w ∈ S, w ∈ f '' U ∨ 1 < w.2 ∧ ∃ r, w.1 = x r := fun w hw => by
      rcases le_or_gt w.2 1 with h1 | h1
      · left
        have hlev : η w.2 ≤ -(201 / 200) := hη₁ ▸ hmη.monotone h1
        rcases le_total (η w.2) (-(101 / 100)) with h | h
        · exact ⟨_, hw, hfe _ hw w (Prod.ext rfl (squeeze_of_le h).symm)⟩
        · obtain ⟨r, hr⟩ := htop _ hw h
          have hq : (petalRow a r, -(101 / 100) + 42 * (η w.2 + 101 / 100)) ∈ U :=
            (hleg ⟨by simp only; linarith, by simp only; linarith⟩).2 ⟨r, rfl⟩
          refine ⟨_, hq, hfe _ hq w (Prod.ext hr ?_)⟩
          simp only [bandChart, φ]
          rw [squeeze_of_ge (by linarith)]
          ring
      · obtain ⟨r, hr⟩ := htop _ hw (by
          show _ ≤ η w.2
          linarith [hmη h1])
        exact .inr ⟨h1, r, hmξ.injective (hr.trans (hx r).symm)⟩
    have hover : L.image ∩ regionProj g ⁻¹' range W.base = W.space '' (flatPt '' S) := by
      ext y
      constructor
      · rintro ⟨hy, w, hw⟩
        obtain ⟨hq, h2⟩ := (hmem y).1 hy
        have e : bandChart ξ η w = (y.1 0, y.1 1) := congrArg Subtype.val hw
        have hyU : (y.1 0, y.1 1) ∈ U := hq.resolve_right fun h => by
          have := hstr h
          rw [← e] at this
          linarith [(hη w.2).2, show (bandChart ξ η w).2 = η w.2 from rfl]
        refine ⟨_, mem_image_of_mem _ (show w ∈ S by rw [← e] at hyU; exact hyU), Subtype.ext ?_⟩
        show (slabSpace hreg (flatPt w) : Space) = y
        rw [coe_slabSpace]
        ext i
        fin_cases i <;> simp [flatPt, Skein.Encircling.graphPt, e, h2, Real.sigmoid_zero]
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨(hmem _).2 ?_, _, (W.proj_space _).symm⟩
        rw [hW]
        show (((slabSpace hreg (flatPt w) : Space) 0, (slabSpace hreg (flatPt w) : Space) 1) ∈ _) ∧
          (slabSpace hreg (flatPt w) : Space) 2 = _
        rw [coe_slabSpace]
        simp only [flatPt, Skein.Encircling.graphPt]
        exact ⟨.inl (by simp; exact hw), by simp [Real.sigmoid_zero]⟩
    have hnorm : ∀ w ∈ f '' U, w.1 ^ 2 + w.2 ^ 2 ≤ 2 := fun w hw => by
      have h1 := abs_lt.1 (hT1 w hw)
      have h2 := hT.level_mem hw
      nlinarith [h2.1, h2.2]
    have hcol := Skein.BoxAlgebra.isCollared_of_lines hrange hspace htube hreg' (finite_range x)
      (forall_mem_range.2 hx1) hover fun w hw => by
        rcases hS w hw with h | ⟨h1, r, hr⟩
        · exact .inl ⟨hT1 w h, abs_le.2 (hT.level_mem h)⟩
        · exact .inr ⟨h1.le.trans (le_abs_self _), r, hr.symm⟩
    refine ⟨hreg', eq_empty_of_forall_notMem fun _ ⟨y, hy, z, hz, hne, ey, ez⟩ =>
      hne (hinj hy hz (ey.trans ez.symm)), differential_regionProj_of_support hsupp,
      hcol.isTransverseToRim (by norm_num), ?_,
      Skein.BoxAlgebra.pairing_of_isPlanarTangle hrange hspace htube (fun i => i.elim0) hx1
        (fun i => i.elim0) hxi hT hT1 hover fun w hle => ⟨fun hw => ?_, ?_⟩⟩
    · ext b
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hb⟩
        refine ⟨?_, hb⟩
        show (y.1 0, y.1 1) ∈ outer
        refine ((hmem y).1 hy).1.elim (fun hq => ?_) .inl
        by_cases hlev : (y.1 1 : ℝ) ≤ -(201 / 200)
        · refine absurd ?_ hb
          obtain ⟨v, hv, ev⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
            hηs.continuous.continuousOn (show y.1 1 ∈ Icc (η (-1)) (η 1) from
              ⟨(hUb _ hq).le, hη₁ ▸ hlev⟩)
          obtain ⟨u, hu, eu⟩ := hUu _ hq
          have hw : ((u, v) : ℝ × ℝ) ∈ f '' U := by
            refine (hS _ (show bandChart ξ η (u, v) ∈ U from ?_)).resolve_right
              fun h => not_lt.2 hv.2 h.1
            rwa [show bandChart ξ η (u, v) = (y.1 0, y.1 1) from Prod.ext eu ev]
          refine ⟨(1 / 2 : ℝ) • (u, v), ?_, ?_⟩
          · have := hnorm _ hw
            show (1 / 2 * u) ^ 2 + (1 / 2 * v) ^ 2 ≤ _
            nlinarith
          · rw [hbase, smul_smul]
            norm_num
            exact Subtype.ext (Prod.ext eu ev)
        · exact .inr ⟨⟨not_le.1 hlev, (hU.level_mem hq).2⟩, htop _ hq (by
            show _ ≤ y.1 1
            linarith)⟩
      · rintro ⟨hb, hn⟩
        refine ⟨?_, hn⟩
        have hy : (!₂[b.1.1, b.1.2, 1 / 2] : Space) ∈ standardHandlebodyUnion [g] :=
          mem_union_singleton.2 ⟨by simp, by simp; norm_num⟩
        refine ⟨⟨_, hy⟩, (hmem _).2 ⟨?_, by simp⟩, Subtype.ext (by simp)⟩
        refine Or.elim hb (fun h => .inr (by simpa using h)) fun ⟨h, hr⟩ => .inl ?_
        simpa using (hleg ⟨by linarith [h.1], h.2⟩).2 hr
    · rcases hS w hw with h | ⟨h1, r, hr⟩
      · exact .inl h
      · refine .inr ⟨.inr r, Skein.BoxAlgebra.mem_rimSeg_inr.2 ⟨⟨h1.le, ?_⟩, hr⟩⟩
        rw [rimLevel]
        exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [hr] at hle; linarith))
    · rintro (h | ⟨i | r, h⟩)
      · exact hTS h
      · exact i.elim0
      · obtain ⟨⟨h1, -⟩, hr⟩ := Skein.BoxAlgebra.mem_rimSeg_inr.1 h
        refine (hleg ⟨?_, ?_⟩).2 ⟨r, by simp [bandChart, hr, hx]⟩
        · show _ ≤ η w.2
          linarith [hmη.monotone h1]
        · show η w.2 ≤ _
          linarith [(hη w.2).2]
  obtain ⟨r₁, hc₁, hv₁, ht₁, hsh₁, hrim₁, hj₁, hcirc₁⟩ :=
    key hU (fun q hq => hηd.2 q (.inl hq)) htop (fun q hq => hξu q (.inl hq)) hsupp
  obtain ⟨r₂, hc₂, hv₂, ht₂, hsh₂, hrim₂, hj₂, hcirc₂⟩ :=
    key hb₀ (fun q hq => hηd.2 q (.inr hq)) hbtop (fun q hq => hξu q (.inr hq)) hL'
  have h := FramedLink.pow_smul_mk_eq_of_sameJoins (R := K) (A := A) hps (by simp)
    (W.base (0, 0)) (k := 1) (W := fun _ => W') Subsingleton.pairwise
    (r := 3 / 4) (by norm_num) (by simp only [iUnion_const]; exact hsh₁.trans hsh₂.symm)
    r₁ r₂ hc₁ hc₂ hv₁ hv₂ (fun _ => ht₁) (fun _ => ht₂) fun _ y hy z hz y' hy' z' hz' ey ez => by
      obtain ⟨s, rfl⟩ := hrim₁.subset hy
      obtain ⟨t, rfl⟩ := hrim₁.subset hz
      obtain ⟨s', rfl⟩ := hrim₂.subset hy'
      obtain ⟨t', rfl⟩ := hrim₂.subset hz'
      have hpt : ∀ {s s'}, regionProj g (rimPoint W Fin.elim0 x s) =
          regionProj g (rimPoint W Fin.elim0 x s') →
          rimPoint W Fin.elim0 x s = rimPoint W Fin.elim0 x s' := fun {s s'} e => by
        have e' := W.planeProj_eq (e.trans (W.proj_space _))
        simp only [rimPoint]
        rw [show rimEnd Fin.elim0 x s = rimEnd Fin.elim0 x s' from by simpa using e']
      rw [← hpt ey, ← hpt ez, hj₁, hj₂]
  simp only [Fin.sum_univ_one, hcirc₁, hcirc₂, pow_zero, one_smul] at h
  rw [h, hδA]

end Canon.BHMVPlanar

end
