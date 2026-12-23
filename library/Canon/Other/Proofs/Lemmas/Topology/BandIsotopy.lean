import Canon.Other.Proofs.Lemmas.Topology.CollarUniqueness

/-!
# Two bands with one middle are isotopic

Two product neighbourhoods of one compact middle are carried to one another, height by height up
to a change of side on each piece of the middle, by an isotopy of the space with compact support
that fixes the middle: the first band is squeezed into the second, straightened there by the
uniqueness of bicollars, and stretched.

## Main results

* `Canon.exists_isotopy_bands`: the isotopy of two bands of half width three on the heights up to
  two.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {C Y : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C] [TopologicalSpace Y]
  [T2Space Y]

/-- A fibrewise homeomorphism of a piece with compact support extends by the identity. -/
theorem exists_fibred_extend {X : Type*} [TopologicalSpace X] {j : X → Y} (hj : IsOpenEmbedding j)
    {J : I × X ≃ₜ I × X} (hfst : ∀ p, (J p).1 = p.1) (hzero : ∀ z, J (0, z) = (0, z))
    {K : Set X} (hK : IsCompact K) (hJ : ∀ s, ∀ z ∉ K, J (s, z) = (s, z)) :
    ∃ G : I × Y ≃ₜ I × Y, (∀ p, (G p).1 = p.1) ∧ (∀ y, G (0, y) = (0, y)) ∧
      (∀ s, ∀ y ∉ j '' K, G (s, y) = (s, y)) ∧
      ∀ s z, G (s, j z) = (s, j (J (s, z)).2) := by
  obtain ⟨G, hG, hGfix⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) J
    (isCompact_univ.prod hK) fun q hq => hJ q.1 q.2 fun h => hq ⟨mem_univ _, h⟩
  have hGj : ∀ s z, G (s, j z) = (s, j (J (s, z)).2) := fun s z =>
    (hG (s, z)).trans (Prod.ext (hfst (s, z)) rfl)
  have hout : ∀ s, ∀ y ∉ j '' K, G (s, y) = (s, y) := fun s y hy => hGfix _ fun ⟨r, hr, he⟩ =>
    hy ⟨r.2, hr.2, congrArg Prod.snd he⟩
  refine ⟨G, fun p => ?_, fun y => ?_, hout, hGj⟩
  · by_cases hp : p.2 ∈ j '' K
    · obtain ⟨z, -, hz⟩ := hp
      conv_lhs => rw [show p = (p.1, j z) from Prod.ext rfl hz.symm, hGj]
    · exact congrArg Prod.fst (hout p.1 p.2 hp)
  · by_cases hy : y ∈ j '' K
    · obtain ⟨z, -, rfl⟩ := hy
      rw [hGj, hzero]
    · exact hout 0 y hy

omit [T2Space Y] [TopologicalSpace Y] in
/-- A product is squeezed towards the middle, linearly on the heights up to two. -/
theorem exists_isotopy_squeeze {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ J : I × C × ℝ ≃ₜ I × C × ℝ, (∀ p, (J p).1 = p.1) ∧ (∀ z, J (0, z) = (0, z)) ∧
      (∀ s, ∀ z ∉ (univ : Set C) ×ˢ Icc (-4 : ℝ) 4, J (s, z) = (s, z)) ∧
      (∀ s x, J (s, (x, 0)) = (s, (x, 0))) ∧
      ∀ x t, |t| ≤ 2 → J (1, (x, t)) = (1, (x, c * t)) := by
  let g : ℝ → ℝ := fun t => max 0 (min t (2 * (t - 2))) + min 0 (max t (2 * (t + 2)))
  have hgc : Continuous g := by fun_prop
  have hgin : ∀ t, |t| ≤ 2 → g t = 0 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [g, max_eq_left ((min_le_right t _).trans (by linarith : 2 * (t - 2) ≤ 0)),
      min_eq_left ((by linarith : (0 : ℝ) ≤ 2 * (t + 2)).trans (le_max_right t _)), add_zero]
  have hgout : ∀ t, t ∉ Ioo (-4 : ℝ) 4 → g t = t := fun t ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_lt] at h
    · simp only [g, max_eq_left (by linarith : 2 * (t + 2) ≤ t),
        min_eq_right (by linarith : t ≤ 0), max_eq_left ((min_le_left t _).trans
          (by linarith : t ≤ 0)), zero_add]
    · simp only [g, min_eq_left (by linarith : t ≤ 2 * (t - 2)),
        max_eq_right (by linarith : 0 ≤ t), min_eq_left ((by linarith : 0 ≤ t).trans
          (le_max_left t _)), add_zero]
  have hgm : Monotone g := fun a b hab => add_le_add
    (max_le_max le_rfl (min_le_min hab (by linarith)))
    (min_le_min le_rfl (max_le_max hab (by linarith)))
  let d : I → ℝ := fun s => 1 - (s : ℝ) * (1 - c)
  have hd : ∀ s, 0 < d s ∧ d s ≤ 1 := fun s => by
    constructor <;> simp only [d] <;> nlinarith [s.2.1, s.2.2]
  let k : I → ℝ → ℝ := fun s t => d s * t + (1 - d s) * g t
  have hkc : Continuous fun q : I × ℝ => k q.1 q.2 := by fun_prop
  have hkout : ∀ s t, t ∉ Ioo (-4 : ℝ) 4 → k s t = t := fun s t ht => by
    simp only [k, hgout t ht]
    ring
  have hkm : ∀ s, StrictMono (k s) := fun s a b hab => add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hab (hd s).1)
    (mul_le_mul_of_nonneg_left (hgm hab.le) (sub_nonneg.2 (hd s).2))
  have hks : ∀ s, Surjective (k s) := fun s y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show min y (-4) ≤ max y 4 from (min_le_left _ _).trans (le_max_left _ _))
      (hkc.comp (continuous_const.prodMk continuous_id) : Continuous (k s)).continuousOn
      (show y ∈ Icc (k s (min y (-4))) (k s (max y 4)) by
        rw [hkout s _ fun h => absurd h.1 (not_lt.2 (min_le_right _ _)),
          hkout s _ fun h => absurd h.2 (not_lt.2 (le_max_right _ _))]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨t, ht⟩
  obtain ⟨J, hJ⟩ := exists_homeomorph_of_eqOn_compl
    (f := fun q : I × C × ℝ => (q.1, (q.2.1, k q.1 q.2.2))) (by fun_prop)
    ⟨fun a b h => by
      simp only [Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1] at h3
      exact Prod.ext h1 (Prod.ext h2 ((hkm _).injective h3)), fun q => by
      obtain ⟨t, ht⟩ := hks q.1 q.2.2
      exact ⟨(q.1, (q.2.1, t)), by simp only [ht]⟩⟩
    (isCompact_univ.prod ((isCompact_univ (X := C)).prod (isCompact_Icc (a := (-4 : ℝ)) (b := 4))))
    (fun q hq => by
      simp [hkout q.1 q.2.2 fun h => hq ⟨mem_univ _, mem_univ _, h.1.le, h.2.le⟩])
  refine ⟨J, fun p => by simp [hJ], fun z => by simp [hJ, k, d], fun s z hz => ?_,
    fun s x => by simp [hJ, k, hgin 0 (by norm_num)], fun x t ht => by
      simp [hJ, k, d, hgin t ht]⟩
  simp [hJ, hkout s z.2 fun h => hz ⟨mem_univ _, h.1.le, h.2.le⟩]

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace C] [T2Space C] in
/-- An open embedding of a product that fixes the middle either keeps or exchanges the two sides
near each point, and on all of the line through it. -/
theorem exists_bicollar_sides {w : C × ℝ → C × ℝ} (hw : IsOpenEmbedding w)
    (h0 : ∀ x, w (x, 0) = (x, 0)) :
    ∃ ε : C → Bool, IsLocallyConstant ε ∧
      ∀ x t, 0 < t → 0 < (w (x, if ε x then -t else t)).2 ∧
        (w (x, if ε x then t else -t)).2 < 0 := by
  let f : C → ℝ → ℝ := fun x t => (w (x, t)).2
  have hfc : Continuous (uncurry f) := continuous_snd.comp hw.continuous
  have hfx : ∀ x, Continuous (f x) := fun x => hfc.comp (continuous_const.prodMk continuous_id)
  have hne : ∀ x t, t ≠ 0 → f x t ≠ 0 := fun x t ht h => by
    have : w (x, t) = w ((w (x, t)).1, 0) := by rw [h0]; exact Prod.ext rfl h
    exact ht (congrArg Prod.snd (hw.injective this))
  have hsame : ∀ x s t, 0 < s * t → 0 < f x s * f x t := fun x s t hst => by
    by_contra h
    rw [not_lt, mul_nonpos_iff] at h
    have h0' : (0 : ℝ) ∈ uIcc (f x s) (f x t) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨h2, h1⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (hfx x).continuousOn h0'
    obtain rfl : r = 0 := by_contra fun hr' => hne x r hr' hr0
    rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hopp : ∀ x, f x 1 * f x (-1) < 0 := fun x => by
    have hx1 := hne x 1 one_ne_zero
    by_contra h
    have hpos : 0 < f x 1 * f x (-1) :=
      lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hx1 (hne x (-1) (by norm_num))).symm
    let V : Set C := {y | 0 < f x 1 * f y 1 ∧ 0 < f x 1 * f y (-1)}
    have hV : IsOpen V :=
      (isOpen_lt continuous_const (continuous_const.mul
        (hfc.comp (continuous_id.prodMk continuous_const)))).inter
      (isOpen_lt continuous_const (continuous_const.mul
        (hfc.comp (continuous_id.prodMk continuous_const))))
    have hmem : w '' (V ×ˢ univ) ∈ 𝓝 (x, (0 : ℝ)) := (hw.isOpenMap _ (hV.prod isOpen_univ)).mem_nhds
      ⟨(x, 0), ⟨⟨mul_self_pos.2 hx1, hpos⟩, mem_univ _⟩, h0 x⟩
    have hl : Filter.Tendsto (fun a : ℝ => (x, -(a * f x 1))) (𝓝[>] 0) (𝓝 (x, (0 : ℝ))) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨a, ⟨⟨y, s⟩, ⟨⟨hy1, hy2⟩, -⟩, he⟩, ha⟩ :=
      ((hl.eventually hmem).and self_mem_nhdsWithin).exists
    have hfs : f y s = -(a * f x 1) := congrArg Prod.snd he
    have hsq : 0 < a * (f x 1 * f x 1) := mul_pos ha (mul_self_pos.2 hx1)
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have := mul_pos (hsame y s (-1) (by linarith)) hy2
      rw [hfs] at this
      nlinarith [mul_self_pos.2 (hne y (-1) (by norm_num))]
    · rw [hs, show f y 0 = 0 from congrArg Prod.snd (h0 y)] at hfs
      nlinarith [mul_pos ha (mul_self_pos.2 hx1)]
    · have := mul_pos (hsame y s 1 (by linarith)) hy1
      rw [hfs] at this
      nlinarith [mul_self_pos.2 (hne y 1 one_ne_zero)]
  refine ⟨fun x => decide (f x 1 < 0), (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    fun x t ht => ?_⟩
  · have hc : Continuous fun y => f y 1 := hfc.comp (continuous_id.prodMk continuous_const)
    rcases (hne x 1 one_ne_zero).lt_or_gt with h | h
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h)] with y hy
      simp [h, hy]
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      simp [h.not_gt, hy.not_gt]
  · have hp := hsame x 1 t (by linarith)
    have hn := hsame x (-1) (-t) (by linarith)
    have ho := hopp x
    by_cases h : f x 1 < 0
    · simp only [decide_eq_true h, if_true]
      exact ⟨pos_of_mul_pos_right hn (by nlinarith : 0 ≤ f x (-1)),
        neg_of_mul_pos_right hp h.le⟩
    · have h' : 0 < f x 1 := lt_of_le_of_ne (not_lt.1 h) (hne x 1 one_ne_zero).symm
      simp only [decide_eq_false h, Bool.false_eq_true, if_false]
      exact ⟨pos_of_mul_pos_right hp h'.le, neg_of_mul_pos_right hn (by nlinarith)⟩

/-- The line as the open interval of half width three, fixed up to height two. -/
def squashInterval : ℝ ≃ₜ Ioo (-3 : ℝ) 3 where
  toFun t := ⟨t * min 1 (3 / (1 + |t|)), by
    rw [mem_Ioo, ← abs_lt, abs_mul]
    have h : 0 ≤ |t| := abs_nonneg t
    have hm : 0 < min 1 (3 / (1 + |t|)) := lt_min one_pos (by positivity)
    rw [abs_of_pos hm]
    calc |t| * min 1 (3 / (1 + |t|)) ≤ |t| * (3 / (1 + |t|)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h
      _ < 3 := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith⟩
  invFun s := (s : ℝ) / min 1 (3 - |(s : ℝ)|)
  left_inv t := by
    dsimp only
    have h : 0 ≤ |t| := abs_nonneg t
    have h1 : (0 : ℝ) < 1 + |t| := by linarith
    rcases le_or_gt |t| 2 with ht | ht
    · rw [min_eq_left ((one_le_div h1).2 (by linarith)), mul_one, min_eq_left (by linarith),
        div_one]
    · have h3 : 3 / (1 + |t|) < 1 := (div_lt_one h1).2 (by linarith)
      rw [min_eq_right h3.le, abs_mul, abs_of_pos (div_pos three_pos h1),
        show (3 : ℝ) - |t| * (3 / (1 + |t|)) = 3 / (1 + |t|) by field_simp; ring,
        min_eq_right h3.le]
      field_simp
  right_inv s := by
    refine Subtype.ext ?_
    dsimp only
    have hs : |(s : ℝ)| < 3 := abs_lt.2 s.2
    have h : 0 ≤ |(s : ℝ)| := abs_nonneg _
    rcases le_or_gt |(s : ℝ)| 2 with ht | ht
    · rw [min_eq_left (by linarith), div_one,
        min_eq_left ((one_le_div (by linarith)).2 (by linarith)), mul_one]
    · rw [min_eq_right (by linarith : 3 - |(s : ℝ)| ≤ 1), abs_div,
        abs_of_pos (by linarith : (0 : ℝ) < 3 - |(s : ℝ)|)]
      have h3 : 0 < 3 - |(s : ℝ)| := by linarith
      have e : 3 / (1 + |(s : ℝ)| / (3 - |(s : ℝ)|)) = 3 - |(s : ℝ)| := by field_simp; ring
      rw [e, min_eq_right (by linarith), div_mul_cancel₀ _ h3.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_id.mul (continuous_const.min
      (continuous_const.div (by fun_prop) fun t => ?_))) _
    positivity
  continuous_invFun := continuous_subtype_val.div (by fun_prop) fun s =>
    (lt_min one_pos (sub_pos.2 (abs_lt.2 s.2))).ne'

theorem squashInterval_of_abs_le {t : ℝ} (ht : |t| ≤ 2) : (squashInterval t : ℝ) = t := by
  show t * min 1 (3 / (1 + |t|)) = t
  rw [min_eq_left ((one_le_div (by positivity)).2 (by linarith)), mul_one]

/-- Two bicollars of one middle are isotopic, linearly on the heights up to two. -/
theorem exists_isotopy_bands_real {u v : C × ℝ → Y} (hu : IsOpenEmbedding u)
    (hv : IsOpenEmbedding v) (h0 : ∀ x, u (x, 0) = v (x, 0)) :
    ∃ ε : C → Bool, IsLocallyConstant ε ∧ ∃ G : I × Y ≃ₜ I × Y,
      (∀ p, (G p).1 = p.1) ∧ (∀ y, G (0, y) = (0, y)) ∧
      (∃ K : Set Y, IsCompact K ∧ K ⊆ range u ∪ range v ∧ ∀ s, ∀ y ∉ K, G (s, y) = (s, y)) ∧
      (∀ s x, G (s, u (x, 0)) = (s, u (x, 0))) ∧
      ∀ x t, |t| ≤ 2 → G (1, u (x, t)) = (1, v (x, if ε x then -t else t)) := by
  classical
  -- the first band lies in the second near the middle
  have hsub : (univ : Set C) ×ˢ {(0 : ℝ)} ⊆ u ⁻¹' range v := fun z hz => by
    obtain ⟨x, t⟩ := z
    obtain rfl : t = 0 := hz.2
    exact ⟨(x, 0), (h0 x).symm⟩
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hv.isOpen_range.preimage hu.continuous) hsub
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  set δ := min δ₀ 1 with hδ_def
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let φ : C × ℝ → C × ℝ := fun z => (z.1, δ / 3 * squashInterval z.2)
  have hφ : IsOpenEmbedding φ :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ (δ / 3) (by positivity)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp squashInterval.isOpenEmbedding))
  have hr : ∀ z, ∃ q, v q = u (φ z) := fun z => hAB (a := φ z) ⟨hA (mem_univ _), hball (by
    have h3 : |(squashInterval z.2 : ℝ)| < 3 := abs_lt.2 (squashInterval z.2).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
    nlinarith [min_le_left δ₀ 1])⟩
  choose w hw using hr
  have hwo : IsOpenEmbedding w :=
    IsOpenEmbedding.of_comp w hv ((funext hw : v ∘ w = u ∘ φ) ▸ hu.comp hφ)
  have hφs : ∀ x t, |t| ≤ 2 → φ (x, t) = (x, δ / 3 * t) := fun x t ht => by
    simp only [φ, squashInterval_of_abs_le ht]
  have hw0 : ∀ x, w (x, 0) = (x, 0) := fun x => hv.injective (by
    rw [hw, hφs x 0 (by norm_num), mul_zero, h0])
  obtain ⟨ε, hε, hside⟩ := exists_bicollar_sides hwo hw0
  let sg : C → ℝ := fun x => if ε x then -1 else 1
  have hsg : Continuous sg := (hε.comp fun b : Bool => if b then (-1 : ℝ) else 1).continuous
  have hss : ∀ x, sg x * sg x = 1 := fun x => by simp only [sg]; split_ifs <;> norm_num
  let F : C × ℝ ≃ₜ C × ℝ :=
    { toFun := fun z => (z.1, sg z.1 * z.2)
      invFun := fun z => (z.1, sg z.1 * z.2)
      left_inv :=
        fun z => Prod.ext rfl (show sg z.1 * (sg z.1 * z.2) = z.2 by rw [← mul_assoc, hss, one_mul])
      right_inv :=
        fun z => Prod.ext rfl (show sg z.1 * (sg z.1 * z.2) = z.2 by rw [← mul_assoc, hss, one_mul])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF : ∀ x t, F (x, t) = (x, sg x * t) := fun _ _ => rfl
  have hst : ∀ x t, sg x * t = if ε x then -t else t := fun x t => by
    simp only [sg]; split_ifs <;> ring
  obtain ⟨J, hJ₁, hJ₀, ⟨K, hK, hKf⟩, hJm, hJw⟩ := exists_isotopy_bicollar (w := w ∘ F)
    (hwo.comp F.isOpenEmbedding) (fun x => by simp [hF, hw0])
    (fun x t ht => by simpa [hF, hst] using (hside x t ht).1)
    (fun x t ht => by
      have := (hside x (-t) (neg_pos.2 ht)).2
      simp only [comp_apply, hF, hst]
      split_ifs with h <;> simpa [h] using this)
  obtain ⟨Su, hu₁, hu₀, huf, hum, hul⟩ := exists_isotopy_squeeze (C := C)
    (c := δ / 48) (by positivity) (by linarith)
  obtain ⟨Sv, hv₁, hv₀, hvf, hvm, hvl⟩ := exists_isotopy_squeeze (C := C)
    (c := 1 / 16) (by norm_num) (by norm_num)
  set B₄ : Set (C × ℝ) := univ ×ˢ Icc (-4) 4
  have hB₄ : IsCompact B₄ := isCompact_univ.prod isCompact_Icc
  obtain ⟨Gu, gu₁, gu₀, guf, gu⟩ := exists_fibred_extend hu hu₁ hu₀ hB₄ huf
  obtain ⟨GJ, gJ₁, gJ₀, gJf, gJ⟩ := exists_fibred_extend hv hJ₁ hJ₀ hK hKf
  obtain ⟨Gv, gv₁, gv₀, gvf, gv⟩ := exists_fibred_extend hv hv₁ hv₀ hB₄ hvf
  refine ⟨ε, hε, Gu.trans (GJ.trans Gv.symm), fun p => ?_, fun y => ?_,
    ⟨u '' B₄ ∪ (v '' K ∪ v '' B₄), (hB₄.image hu.continuous).union
      ((hK.image hv.continuous).union (hB₄.image hv.continuous)),
      union_subset_union (image_subset_range _ _)
        (union_subset (image_subset_range _ _) (image_subset_range _ _)), fun s y hy => ?_⟩,
    fun s x => ?_, fun x t ht => ?_⟩
  · show (Gv.symm (GJ (Gu p))).1 = p.1
    rw [← gu₁ p, ← gJ₁ (Gu p)]
    conv_rhs => rw [← Gv.apply_symm_apply (GJ (Gu p)), gv₁]
  · show Gv.symm (GJ (Gu (0, y))) = _
    rw [gu₀, gJ₀, Homeomorph.symm_apply_eq, gv₀]
  · show Gv.symm (GJ (Gu (s, y))) = _
    rw [guf s y fun h => hy (Or.inl h), gJf s y fun h => hy (Or.inr (Or.inl h)),
      Homeomorph.symm_apply_eq, gvf s y fun h => hy (Or.inr (Or.inr h))]
  · show Gv.symm (GJ (Gu (s, u (x, 0)))) = _
    rw [gu, hum, h0, gJ, hJm, Homeomorph.symm_apply_eq, gv, hvm]
  · show Gv.symm (GJ (Gu (1, u (x, t)))) = _
    have ht' :
      |t / 16| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have hstep : (x, δ / 48 * t) = φ (x, t / 16) := by
      rw [hφs x _ (ht'.trans (by norm_num))]
      exact Prod.ext rfl (by ring)
    have hst' : |sg x * (t / 16)| ≤ 1 / 8 := by
      rw [hst]; split_ifs <;> simpa only [abs_neg] using ht'
    have hb := hJw x (sg x * (t / 16)) hst'
    simp only [comp_apply, hF, ← mul_assoc, hss, one_mul] at hb
    have ha : |sg x * t| ≤ 2 := by rw [hst]; split_ifs <;> simpa only [abs_neg] using ht
    rw [gu, hul x t ht, hstep, ← hw, gJ, hb, Homeomorph.symm_apply_eq, ← hst, gv, hvl x _ ha]
    exact Prod.ext rfl (congrArg v (Prod.ext rfl (by ring)))

/-- Two bands of half width three with one compact middle are isotopic with compact support, rel
the middle: on the heights up to two height goes to height, with a change of side on a clopen
part of the middle. -/
theorem exists_isotopy_bands {u v : C × Ioo (-3 : ℝ) 3 → Y} (hu : IsOpenEmbedding u)
    (hv : IsOpenEmbedding v)
    (h0 : ∀ x, u (x, ⟨0, by norm_num⟩) = v (x, ⟨0, by norm_num⟩)) :
    ∃ ε : C → Bool, IsLocallyConstant ε ∧ ∃ G : I × Y ≃ₜ I × Y,
      (∀ p, (G p).1 = p.1) ∧ (∀ y, G (0, y) = (0, y)) ∧
      (∃ K : Set Y, IsCompact K ∧ K ⊆ range u ∪ range v ∧ ∀ s, ∀ y ∉ K, G (s, y) = (s, y)) ∧
      (∀ s x, G (s, u (x, ⟨0, by norm_num⟩)) = (s, u (x, ⟨0, by norm_num⟩))) ∧
      ∀ x (t t' : Ioo (-3 : ℝ) 3), |(t : ℝ)| ≤ 2 → (t' : ℝ) = (if ε x then -(t : ℝ) else t) →
        G (1, u (x, t)) = (1, v (x, t')) := by
  let Q : C × ℝ ≃ₜ C × Ioo (-3 : ℝ) 3 := (Homeomorph.refl C).prodCongr squashInterval
  have hQ : ∀ x (t : Ioo (-3 : ℝ) 3), |(t : ℝ)| ≤ 2 → Q (x, (t : ℝ)) = (x, t) := fun x t ht =>
    Prod.ext rfl (Subtype.ext (squashInterval_of_abs_le ht))
  have hQ0 : ∀ x, Q (x, 0) = (x, ⟨0, by norm_num⟩) := fun x =>
    Prod.ext rfl (Subtype.ext (squashInterval_of_abs_le (by norm_num)))
  obtain ⟨ε, hε, G, h₁, h₀, ⟨K, hK, hKs, hKf⟩, hm, hl⟩ := exists_isotopy_bands_real
    (hu.comp Q.isOpenEmbedding) (hv.comp Q.isOpenEmbedding)
    (fun x => by simp only [comp_apply, hQ0, h0])
  rw [Q.surjective.range_comp, Q.surjective.range_comp] at hKs
  refine ⟨ε, hε, G, h₁, h₀, ⟨K, hK, hKs, hKf⟩, fun s x => ?_, fun x t t' ht htt => ?_⟩
  · simpa only [comp_apply, hQ0] using hm s x
  · have ht' : |(t' : ℝ)| ≤ 2 := by rw [htt]; split_ifs <;> simpa only [abs_neg] using ht
    have := hl x t ht
    rwa [← htt, comp_apply, comp_apply, hQ x t ht, hQ x t' ht'] at this

end Canon

end
