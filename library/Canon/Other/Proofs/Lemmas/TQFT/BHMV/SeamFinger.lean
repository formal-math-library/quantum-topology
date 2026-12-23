import Canon.Other.Proofs.Lemmas.Analysis.Finger
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ChordMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamGraph
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamPosition

/-!
# The last crossing with a seam pushed to the end of the seam

A flat diagram that is straight near the curves and crosses a seam is moved inside the strip of the
seam, so that the last crossing goes to the last end and spreads there over a chord of the annulus
next to the curve.

## Main results

* `Canon.exists_seamFinger`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {P : SimpleDiagram I F} {b : Fin P.numComponents → ℝ × ℝ → F}
  {K : ℕ} {S : Fin K → Seam P b} {m : Fin P.numComponents → ℕ}
  {x : (i : Fin P.numComponents) → Fin (m i) → ℝ}

variable [IsManifold I ∞ F]
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- Straight strands stay out of the last end of a seam. -/
lemma Seam.apply_notMem_shadow (T : Seam P b) (hx : ∀ i j, |x i j| < 1 / 8)
    (hstr : ∀ i, L.IsStraightAt (b i) (x i)) {X : ℝ} (hX : 0 ≤ X) (Y : ℝ) :
    T.chart (X, Y) ∉ L.shadow := fun h => by
  rw [T.apply_end X Y hX] at h
  obtain ⟨j, n, e⟩ := (hstr T.side _ _ (by
    rcases T.sign_eq with e | e <;> simp [e, abs_of_pos (exp_pos _), hX])).1 h
  refine fract_notMem_Ioo hx e ?_
  obtain ⟨h1, h2⟩ := SeamSlide.half_add_arctan_mem Y
  rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  exact ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space F]

/-- **The finger at a seam.** The last crossing of a diagram with a seam is pushed to the last end,
where the shadow becomes the straight strands and one chord of the annulus next to the curve. The
move is supported in a closed part of the strip which holds only this crossing of the axis. -/
theorem exists_seamFinger (hb : ∀ i, IsAnnularBand I (b i))
    (hcore : ∀ i t, b i (t, 0) = P.component i t) (hS : IsSeamFamily S)
    (hx : ∀ i j, |x i j| < 1 / 8) (hL : L.IsFlat) (hstr : ∀ i, L.IsStraightAt (b i) (x i))
    (hT : IsSeamTransverse S L) (k : Fin K) (hne : (L.shadow ∩ (S k).axis).Nonempty) :
    ∃ lam ∈ Ioc (0 : ℝ) 1, ∀ ρ, 0 < ρ → 4 * ρ < 1 →
      ∃ (L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (C : Set F),
        L.IsIsotopic L₁ ∧ L₁.IsFlat ∧ IsClosed C ∧ Disjoint C P.support ∧
        (∀ l, l ≠ k → Disjoint C (S l).axis) ∧ L₁.shadow \ C = L.shadow \ C ∧
        (L.shadow ∩ (S k).axis ∩ C).ncard = 1 ∧
        L₁.shadow ∩ (S k).axis ∩ C = {b (S k).side (1 / 2, (S k).sign * (lam * (ρ * 2)))} ∧
        ∀ t r, 0 < r → r < 4 →
          (b (S k).side (t, (S k).sign * (lam * (ρ * r))) ∈ L₁.shadow ↔
            (∃ j, ∃ n : ℤ, t = x (S k).side j + n) ∨
              ∃ Y, ∃ n : ℤ, t = 1 / 2 + arctan Y / (2 * π) + n ∧ r = 2 * √(1 + Y ^ 2)) := by
  set φ := (S k).chart with hφdef
  have hφi : Injective φ := (S k).isOpenEmbedding.injective
  -- the last crossing
  set XS := {X : ℝ | φ (X, 0) ∈ L.shadow} with hXSdef
  have hfin : XS.Finite := by
    refine ((hT.finite_shadow_inter_axis hx zero_le_one hstr k).preimage
      (f := fun X => φ (X, 0)) (fun X _ Y _ e => congrArg Prod.fst (hφi e))).subset ?_
    exact fun X hX => ⟨hX, (X, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hXne : hfin.toFinset.Nonempty := by
    obtain ⟨_, hy, ⟨X, Y⟩, ⟨-, rfl⟩, rfl⟩ := hne
    exact ⟨X, hfin.mem_toFinset.2 hy⟩
  set X₀ := hfin.toFinset.max' hXne
  have hX₀ : φ (X₀, 0) ∈ L.shadow := hfin.mem_toFinset.1 (hfin.toFinset.max'_mem hXne)
  have hlast : ∀ X, φ (X, 0) ∈ L.shadow → X ≤ X₀ := fun X hX =>
    hfin.toFinset.le_max' X (hfin.mem_toFinset.2 hX)
  have hneg : X₀ < 0 := (S k).neg_of_apply_mem_shadow hx hstr hX₀
  obtain ⟨ε₁, δ₁, f, hε₁, hδ₁, hf, hf0, -, hgraph⟩ := hL.exists_graph (S k).contMDiff hφi
    (S k).bijective_mfderiv hX₀ fun i t ht => hT k i t X₀ ht
  set δ := min δ₁ (-X₀ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (by linarith)
  have hδX : δ ≤ -X₀ / 2 := min_le_right _ _
  -- the free tube
  have hclose : ∀ᶠ Y in 𝓝 (0 : ℝ), |f Y - X₀| < δ / 2 := by
    simpa [Real.dist_eq, hf0] using
      Metric.tendsto_nhds.1 (hf.continuous.tendsto 0) (δ / 2) (half_pos hδ)
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1 hclose
  have hO : IsOpen (φ ⁻¹' L.shadow)ᶜ :=
    (L.isCompact_shadow.isClosed.preimage (S k).isOpenEmbedding.continuous).isOpen_compl
  have hseg : Icc (X₀ + δ) 0 ×ˢ {(0 : ℝ)} ⊆ (φ ⁻¹' L.shadow)ᶜ := by
    rintro ⟨X, Y⟩ ⟨hX, hY⟩ h
    rw [mem_singleton_iff] at hY
    subst hY
    linarith [hlast X h, hX.1]
  obtain ⟨η, hη, hηO⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    hO hseg
  set ε := min (min ε₁ (ε₂ / 2)) η
  have hε : 0 < ε := by positivity
  have hfm : ∀ Y, |Y| ≤ ε → f Y ∈ Icc (X₀ - δ / 2) (X₀ + δ / 2) := fun Y hY => by
    have := abs_lt.1 (hε₂' (y := Y) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [show ε ≤ ε₂ / 2 from (min_le_left _ _).trans (min_le_right _ _)]))
    constructor <;> linarith
  have hfree : ∀ X Y, X₀ - δ ≤ X → (X ≤ 0 → |Y| ≤ ε) → φ (X, Y) ∈ L.shadow →
      |Y| ≤ ε ∧ X = f Y := fun X Y h1 h2 h3 => by
    rcases le_or_gt 0 X with h0 | h0
    · exact absurd h3 ((S k).apply_notMem_shadow hx hstr h0 Y)
    refine ⟨h2 h0.le, ?_⟩
    rcases le_or_gt X (X₀ + δ) with h | h
    · refine (hgraph X Y ?_ ((h2 h0.le).trans ((min_le_left _ _).trans (min_le_left _ _)))).1 h3
      rw [abs_le]
      constructor <;> linarith [show δ ≤ δ₁ from min_le_left _ _]
    · refine absurd h3 (hηO (Metric.mem_cthickening_of_dist_le (X, Y) (X, 0) η _
        ⟨⟨h.le, h0.le⟩, rfl⟩ ?_))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, sub_zero, abs_zero]
      exact max_le hη.le ((h2 h0.le).trans (min_le_right _ _))
  -- the width of the zone
  set T₀ := φ '' (Icc (X₀ - δ) 0 ×ˢ Icc (-ε) ε) with hT₀def
  have hT₀ : IsClosed T₀ :=
    ((isCompact_Icc.prod isCompact_Icc).image (S k).isOpenEmbedding.continuous).isClosed
  have hsub : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ (b (S k).side ⁻¹' T₀)ᶜ := by
    rintro ⟨t, s⟩ ⟨-, hs⟩ hmem
    rw [mem_singleton_iff] at hs
    subst hs
    exact (S k).apply_zero_notMem hcore _ t (image_subset_range _ _ hmem)
  obtain ⟨η', hη', hη'O⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    (hT₀.preimage (hb (S k).side).contMDiff.continuous).isOpen_compl hsub
  set lam := min η' 1
  have hlam : 0 < lam := lt_min hη' one_pos
  have hthin : ∀ t s, |s| ≤ lam → b (S k).side (t, s) ∉ T₀ := fun t s hs hmem => by
    rw [← Int.fract_add_floor t, (hb (S k).side).apply_add_int] at hmem
    refine hη'O (Metric.mem_cthickening_of_dist_le (Int.fract t, s) (Int.fract t, 0) η' _
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ ?_) hmem
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, sub_zero, abs_zero]
    exact max_le hη'.le (hs.trans (min_le_left _ _))
  refine ⟨lam, ⟨hlam, min_le_right _ _⟩, fun ρ hρ hρ4 => ?_⟩
  -- the profile
  set D := lam * ρ
  have hD : 0 < D := by positivity
  have hDlam : 4 * D < lam := by nlinarith
  have hD4 : 4 * D < 1 := hDlam.trans_le (min_le_right _ _)
  set r₅ := (4 + 1 / D) / 2 with hr₅
  have hr₅4 : 4 < r₅ := by
    have : 4 < 1 / D := by rw [lt_div_iff₀ hD]; linarith
    linarith
  have hr₅D : D * r₅ < 1 := by
    rw [hr₅, mul_div_assoc', mul_add, mul_one_div_cancel hD.ne']
    linarith
  set c : ℝ → ℝ := fun Y => -Real.log (D * (2 * √(1 + Y ^ 2))) with hcdef
  have hpos : ∀ Y : ℝ, 0 < D * (2 * √(1 + Y ^ 2)) := fun Y => by positivity
  have hc : ContDiff ℝ ∞ c :=
    ((contDiff_const.mul (contDiff_const.mul
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun Y => by positivity))).log
        fun Y => (hpos Y).ne').neg
  have hexp : ∀ Y, Real.exp (-c Y) = D * (2 * √(1 + Y ^ 2)) := fun Y => by
    rw [hcdef, neg_neg, Real.exp_log (hpos Y)]
  have hsqrt : ∀ {Y Z : ℝ}, |Y| ≤ |Z| → √(1 + Y ^ 2) ≤ √(1 + Z ^ 2) := fun h =>
    Real.sqrt_le_sqrt (by linarith [sq_le_sq.2 h])
  set Y₅ := √((r₅ / 2) ^ 2 - 1)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h45 : √3 < Y₅ := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hY₅ : 2 * √(1 + Y₅ ^ 2) = r₅ := by
    rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
    ring
  have hY₄ : 2 * √(1 + (√3 : ℝ) ^ 2) = 4 := by
    rw [h3, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  set X₄ := -Real.log (D * 4) with hX₄
  obtain ⟨G, W, X₅, hG, hW, hGfix, hGfix₀, hGaxis, hGgraph, hGonto⟩ :=
    exists_finger hf hc hε (show X₀ - δ < X₀ - δ / 2 by linarith) hfm (by linarith)
      (show 0 < c Y₅ by
        rw [hcdef]; simp only [hY₅]
        exact neg_pos.2 (Real.log_neg (by positivity) hr₅D))
      (show c Y₅ < X₄ by
        rw [hcdef, hX₄]; simp only [hY₅]
        exact neg_lt_neg (Real.log_lt_log (by positivity) (by nlinarith)))
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)) h45
      (fun Y hY => by
        rw [hcdef]
        refine neg_le_neg (Real.log_le_log (hpos Y) ?_)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hsqrt (hY.trans (le_abs_self Y₅))) zero_le_two) hD.le)
      (fun Y hY => by
        rw [hcdef, hX₄]
        refine neg_le_neg (Real.log_le_log (by positivity) ?_)
        rw [← hY₄]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hsqrt ((abs_of_nonneg (Real.sqrt_nonneg 3)).le.trans hY.le)) zero_le_two) hD.le)
  set B := Icc (X₀ - δ) X₅ ×ˢ Icc (-W) W
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hGB : ∀ s q, q ∉ B → G s q = q := fun s q hq =>
    hGfix s q fun h => hq ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have hemb := (S k).isOpenEmbedding
  obtain ⟨L₁, hiso, hflat, hsh⟩ := hL.exists_isIsotopic_move
    (g := fun s => extendById φ (G s))
    (contMDiff_extendById (S k).contMDiff hemb (S k).bijective_mfderiv hG.smooth hB hGB)
    (fun s => injective_extendById hemb hGB hG.injective s)
    (fun s y => injective_mfderiv_extendById (S k).contMDiff hemb (S k).bijective_mfderiv
      hG.smooth hB hGB hG.injective_fderiv s y)
    (fun y => by
      by_cases hy : y ∈ range φ
      · obtain ⟨q, rfl⟩ := hy
        rw [extendById_apply hφi, hG.zero, id]
      · exact extend_apply' _ _ _ hy)
  set Φ := extendById φ (G 1)
  have hΦi : Injective Φ := injective_extendById hemb hGB hG.injective 1
  have hΦfix : ∀ y, y ∉ φ '' B → Φ y = y := fun y hy => extendById_of_notMem hemb hGB hy
  have hΦφ : ∀ q, Φ (φ q) = φ (G 1 q) := fun q => extendById_apply hφi _ q
  -- a moved point of the shadow is on the graph
  have hmoved : ∀ q, φ q ∈ L.shadow → G 1 q ≠ q → |q.2| ≤ ε ∧ q.1 = f q.2 := fun q hq hne' => by
    refine hfree q.1 q.2 ?_ (fun h => le_of_lt (not_le.1 fun h' => hne' (hGfix₀ 1 q h h'))) hq
    by_contra h
    exact hne' (hGfix 1 q fun hq' => h hq'.1.1.le)
  have htop : X₄ < c 0 := by
    rw [hcdef, hX₄]
    refine neg_lt_neg (Real.log_lt_log (hpos 0) ?_)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      mul_one]
    linarith
  have hX₄0 : 0 < X₄ := by
    rw [hX₄]; exact neg_pos.2 (Real.log_neg (by positivity) (by linarith))
  have hG0 : G 1 (X₀, 0) = (c 0, 0) := by
    obtain ⟨Y, -, e⟩ := hGonto 0 htop
    have hY : Y = 0 := (hGaxis 1 (f Y, Y)).1 (congrArg Prod.snd e)
    rwa [hY, hf0] at e
  have hne0 : G 1 (X₀, 0) ≠ (X₀, 0) := by
    rw [hG0]
    exact fun e => by linarith [congrArg Prod.fst e, hX₄0]
  have hbox : (X₀, (0 : ℝ)) ∈ B ∧ (c 0, (0 : ℝ)) ∈ B := by
    have h1 : (X₀, (0 : ℝ)) ∈ Ioo (X₀ - δ) X₅ ×ˢ Ioo (-W) W :=
      not_not.1 fun h => hne0 (hGfix 1 _ h)
    refine ⟨⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩, ?_⟩
    rw [← hG0]
    exact hG.mem_of_mem (S := B) (fun s z hz => hGB s z hz)
      ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩
  have hend : ∀ Y, 0 ≤ c Y → φ (c Y, Y) = b (S k).side
      (1 / 2 + arctan Y / (2 * π), (S k).sign * (lam * (ρ * (2 * √(1 + Y ^ 2))))) := fun Y hY => by
    rw [hφdef, (S k).apply_end _ _ hY, hexp, mul_assoc lam ρ]
  refine ⟨L₁, φ '' B, hiso, hflat, (hB.image hemb.continuous).isClosed,
    (S k).disjoint_support.mono_left (image_subset_range _ _),
    fun l hl => (hS.disjoint_range (Ne.symm hl)).mono (image_subset_range _ _)
      (image_subset_range _ _), ?_, ?_, ?_, fun t r hr hr4 => ?_⟩
  · rw [hsh, Set.sdiff_eq, Set.sdiff_eq]
    exact image_inter_eq_of_fixed hΦi fun y hy => hΦfix y hy
  · refine ncard_eq_one.2 ⟨φ (X₀, 0), subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨hy, ⟨X, Y⟩, ⟨-, rfl⟩, rfl⟩, q, hq, e⟩
      rw [hφi e] at hq
      obtain ⟨-, rfl⟩ := hfree X 0 hq.1.1 (fun _ => by simpa using hε.le) hy
      simp [hf0, hφdef]
    · rw [singleton_subset_iff]
      exact ⟨⟨hX₀, (X₀, 0), ⟨mem_univ _, rfl⟩, rfl⟩, _, hbox.1, rfl⟩
  · have e0 : φ (c 0, 0) = b (S k).side (1 / 2, (S k).sign * (lam * (ρ * 2))) := by
      rw [hend 0 (hX₄0.trans htop).le]
      simp
    rw [← e0]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨hy, ⟨X, Y⟩, ⟨-, rfl⟩, rfl⟩, q', hq', e'⟩
      rw [hφi e'] at hq'
      rw [hsh] at hy
      obtain ⟨y, hy, e⟩ := hy
      change Φ y = φ (X, 0) at e
      by_cases hyr : y ∈ range φ
      · obtain ⟨q, rfl⟩ := hyr
        rw [hΦφ] at e
        have e2 := hφi e
        have hq2 : q.2 = 0 := (hGaxis 1 q).1 (congrArg Prod.snd e2)
        have hq1 : X₀ - δ ≤ q.1 := by
          by_contra h
          rw [hGB 1 q fun hq => h hq.1.1] at e2
          exact h ((congrArg Prod.fst e2).symm ▸ hq'.1.1)
        obtain ⟨-, hq0⟩ := hfree q.1 0 hq1 (fun _ => by simpa using hε.le)
          (by rwa [← hq2])
        rw [show q = (X₀, 0) from Prod.ext (hq0.trans hf0) hq2, hG0] at e2
        simp [← e2, hφdef]
      · rw [hΦfix y fun h => hyr (image_subset_range _ _ h)] at e
        exact absurd ⟨_, e.symm⟩ hyr
    · rw [singleton_subset_iff]
      refine ⟨⟨?_, (c 0, 0), ⟨mem_univ _, rfl⟩, rfl⟩, _, hbox.2, rfl⟩
      rw [hsh]
      exact ⟨φ (X₀, 0), hX₀, by show Φ _ = _; rw [hΦφ, hG0]⟩
  -- the zone
  set z := b (S k).side (t, (S k).sign * (lam * (ρ * r)))
  have hpr : 0 < lam * (ρ * r) := by positivity
  have habs : |(S k).sign * (lam * (ρ * r))| < lam := by
    rw [abs_mul, abs_of_pos hpr]
    rcases (S k).sign_eq with e | e <;> rw [e] <;> norm_num <;> nlinarith
  have hstrand : z ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x (S k).side j + n :=
    hstr _ t _ (habs.le.trans (min_le_right _ _))
  have hT0z : ∀ X Y, X₀ - δ ≤ X → X ≤ 0 → |Y| ≤ ε → z ≠ φ (X, Y) := fun X Y h1 h2 h3 e =>
    hthin t _ habs.le ⟨(X, Y), ⟨⟨h1, h2⟩, abs_le.1 h3⟩, e.symm⟩
  rw [hsh]
  constructor
  · rintro ⟨y, hy, e⟩
    change Φ y = z at e
    by_cases hyB : y ∈ φ '' B
    swap
    · exact .inl (hstrand.1 (by rwa [← e, hΦfix y hyB]))
    obtain ⟨q, hqB, rfl⟩ := hyB
    rw [hΦφ] at e
    by_cases hq : G 1 q = q
    · exact .inl (hstrand.1 (by rwa [← e, hq]))
    obtain ⟨hqε, hqf⟩ := hmoved q hy hq
    rcases lt_or_ge (G 1 q).1 0 with h0 | h0
    · refine absurd e.symm (hT0z _ _ (hG.mem_of_mem (S := B) (fun s w hw => hGB s w hw) hqB).1.1
        h0.le (not_lt.1 fun h => hq ?_))
      exact hG.injective 1 (hGfix₀ 1 _ h0.le h.le)
    obtain ⟨X', Y', hpq⟩ : ∃ X' Y', G 1 q = (X', Y') := ⟨_, _, rfl⟩
    rw [hpq] at h0 e
    rw [hφdef, (S k).apply_end X' Y' h0] at e
    obtain ⟨e2, n, e1⟩ := (hb (S k).side).injective_mod _ _ e
    simp only at e1 e2
    have e2' : Real.exp (-X') = D * r := by
      rw [show D * r = lam * (ρ * r) by simp [D]; ring]
      rcases (S k).sign_eq with hs | hs <;> rw [hs] at e2 <;> linarith
    have hX' : X₄ < X' := by
      rw [hX₄, neg_lt, Real.lt_log_iff_exp_lt (by positivity), e2']
      nlinarith
    have hX'c : X' = c Y' := by
      have hq' : q = (f q.2, q.2) := Prod.ext hqf rfl
      rcases hGgraph q.2 hqε with h | h
      · rw [← hq', hpq] at h; exact absurd hX' h.not_gt
      · rw [← hq', hpq] at h; exact h
    rw [hX'c, hexp] at e2'
    exact .inr ⟨Y', n, e1, (mul_left_cancel₀ hD.ne' e2').symm⟩
  · rintro (h | ⟨Y, n, rfl, rfl⟩)
    · refine ⟨z, hstrand.2 h, ?_⟩
      show Φ z = z
      by_cases hzB : z ∈ φ '' B
      · obtain ⟨q, -, hq⟩ := hzB
        rw [← hq, hΦφ]
        by_contra hne'
        obtain ⟨hqε, hqf⟩ := hmoved q (hq ▸ hstrand.2 h) fun e => hne' (by rw [e])
        obtain ⟨h1, h2⟩ := hfm q.2 hqε
        exact hT0z q.1 q.2 (by rw [hqf]; linarith) (by rw [hqf]; linarith) hqε hq.symm
      · exact hΦfix z hzB
    · have hY : X₄ < c Y := by
        rw [hcdef, hX₄]
        exact neg_lt_neg (Real.log_lt_log (hpos Y) (mul_lt_mul_of_pos_left hr4 hD))
      obtain ⟨Y₀, hY₀, e⟩ := hGonto Y hY
      refine ⟨φ (f Y₀, Y₀), ?_, ?_⟩
      · refine (hgraph _ _ ?_ (hY₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).2 rfl
        obtain ⟨h1, h2⟩ := hfm Y₀ hY₀
        rw [abs_le]
        constructor <;> linarith [show δ ≤ δ₁ from min_le_left _ _]
      · show Φ _ = z
        rw [hΦφ, e, hend Y (hX₄0.trans hY).le]
        exact ((hb (S k).side).apply_add_int _ _ n).symm

end Canon

end
