import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.CompactShift
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.LaplaceLimit

/-!
# A saddle above a set of real points

An exponential integral over a compact set `B` of points `x + i y₀`.  Over a part `D` of `B` the
height may grow from `y₀` to `y₁`, and there the real part of the exponent has a maximum of
quadratic order at a critical point.  If the exponent is smaller than this maximum everywhere else
in `B` and on the walls above the frontier of `D`, the saddle point gives the growth of the
integral.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.IsSaddleAbove`: the condition on the exponent.
* `KashaevVolumeConjecture.LatticeSaddle.IsSaddleAbove.tendsto`: the growth of the integral.
-/

open Set MeasureTheory Filter Topology Complex
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture.LatticeSaddle

variable {n : ℕ}

/-- The critical point `x₀ + i y₁` of `ψ` is the highest point that the set `B` at the height `y₀`
meets when its part `D` is moved to the height `y₁`. -/
structure IsSaddleAbove (ψ : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) (B D : Set (Fin n → ℝ))
    (y₀ y₁ x₀ : Fin n → ℝ) (c : ℝ) : Prop where
  isOpen : IsOpen U
  differentiableOn : DifferentiableOn ℂ ψ U
  isCompact_base : IsCompact B
  isCompact : IsCompact D
  subset : D ⊆ B
  base_mem : ∀ x ∈ B, complexPoint x y₀ ∈ U
  mem : ∀ x ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (y₀ + s • (y₁ - y₀)) ∈ U
  re_mem : x₀ ∈ interior D
  fderiv_eq_zero : fderiv ℂ ψ (complexPoint x₀ y₁) = 0
  pos : 0 < c
  re_le : ∀ x ∈ D, (ψ (complexPoint x y₁)).re ≤ (ψ (complexPoint x₀ y₁)).re - c * ‖x - x₀‖ ^ 2
  re_lt_of_notMem : ∀ x ∈ B, x ∉ interior D →
    (ψ (complexPoint x y₀)).re < (ψ (complexPoint x₀ y₁)).re
  re_lt_of_mem_frontier : ∀ x ∈ frontier D, ∀ s ∈ Icc (0 : ℝ) 1,
    (ψ (complexPoint x (y₀ + s • (y₁ - y₀)))).re < (ψ (complexPoint x₀ y₁)).re

namespace IsSaddleAbove

variable {ψ : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {B D : Set (Fin n → ℝ)}
  {y₀ y₁ x₀ : Fin n → ℝ} {c : ℝ}

/-- The boundary belongs to the compact set. -/
theorem frontier_subset (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) : frontier D ⊆ D :=
  h.isCompact.isClosed.frontier_subset

/-- The saddle lies in the domain. -/
theorem saddle_mem (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) : complexPoint x₀ y₁ ∈ U := by
  simpa using h.mem x₀ (interior_subset h.re_mem) 1 (by simp)

/-- The real part of the exponent above the part `D` is continuous. -/
theorem continuousAt_re (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) {x : Fin n → ℝ} (hx : x ∈ D) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun p : (Fin n → ℝ) × ℝ => (ψ (complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)))).re)
      (x, s) := by
  have h1 : Continuous fun p : (Fin n → ℝ) × ℝ => complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)) :=
    continuous_complexPoint continuous_fst (by fun_prop)
  exact continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun p : (Fin n → ℝ) × ℝ =>
    complexPoint p.1 (y₀ + p.2 • (y₁ - y₀))) (h.differentiableOn.continuousOn.continuousAt
      (h.isOpen.mem_nhds (h.mem x hx s hs))) h1.continuousAt)

/-- Near the frontier of `D` and outside `D` the exponent is smaller than at the saddle by a
constant. -/
theorem exists_re_le (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) :
    ∃ ρ > 0, ∃ v < (ψ (complexPoint x₀ y₁)).re, x₀ ∉ Metric.cthickening ρ (frontier D) ∧
      (∀ x ∈ D, x ∈ Metric.cthickening ρ (frontier D) → ∀ s ∈ Icc (0 : ℝ) 1,
        (ψ (complexPoint x (y₀ + s • (y₁ - y₀)))).re ≤ v) ∧
      ∀ x ∈ B, x ∉ D → (ψ (complexPoint x y₀)).re ≤ v := by
  have h1 : ∀ᶠ x in 𝓝ˢ (frontier D), ∀ s ∈ Icc (0 : ℝ) 1,
      (ψ (complexPoint x (y₀ + s • (y₁ - y₀)))).re < (ψ (complexPoint x₀ y₁)).re :=
    eventually_nhdsSet_iff_forall.2 fun x hx =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
        (h.continuousAt_re (h.frontier_subset hx) hs).eventually_lt_const
          (h.re_lt_of_mem_frontier x hx s hs)
  have hfr : IsCompact (frontier D) :=
    h.isCompact.of_isClosed_subset isClosed_frontier h.frontier_subset
  obtain ⟨ρ, hρ, hsub⟩ := (Metric.hasBasis_nhdsSet_cthickening hfr).eventually_iff.1 h1
  obtain ⟨v₁, hv₁, h2⟩ := ((h.isCompact.inter_right
    (Metric.isClosed_cthickening (δ := ρ) (E := frontier D))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_forall_le'
    (f := fun p => -(ψ (complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)))).re)
    (fun p hp => (h.continuousAt_re hp.1.1 hp.2).neg.continuousWithinAt)
    fun p hp => neg_lt_neg (hsub hp.1.2 p.2 hp.2)
  obtain ⟨v₂, hv₂, h3⟩ := (h.isCompact_base.diff isOpen_interior).exists_forall_le'
    (f := fun x => -(ψ (complexPoint x y₀)).re) (s := B \ interior D)
    ((continuous_re.comp_continuousOn (h.differentiableOn.continuousOn.comp
      (continuous_complexPoint continuous_id continuous_const).continuousOn
      fun x hx => h.base_mem x hx.1)).neg)
    fun x hx => neg_lt_neg (h.re_lt_of_notMem x hx.1 hx.2)
  refine ⟨ρ, hρ, max (-v₁) (-v₂), max_lt (neg_lt.1 hv₁) (neg_lt.1 hv₂), fun hx => ?_,
    fun x hx hxρ s hs => le_max_of_le_left (le_neg.1 (h2 (x, s) ⟨⟨hx, hxρ⟩, hs⟩)),
    fun x hx hxD => le_max_of_le_right (le_neg.1 (h3 x ⟨hx, fun hi => hxD (interior_subset hi)⟩))⟩
  simpa using hsub hx 1 (by simp)

/-- The functions divided by the exponential are continuous from some index on. -/
theorem eventually_continuousOn (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) {F : ℕ → (Fin n → ℂ) → ℂ}
    (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U) :
    ∀ᶠ N : ℕ in atTop, ContinuousOn (fun z => F N z * cexp (-(N * ψ z))) U :=
  hF.mono fun _ hN => hN.continuousOn.mul
    (continuousOn_const.mul h.differentiableOn.continuousOn).neg.cexp

/-- Up to a smaller exponential, the integral over sets between `D` and the base is an integral at
the height of the saddle. -/
theorem exists_norm_sub_le (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) {E : ℕ → Set (Fin n → ℝ)}
    (hE : ∀ᶠ N in atTop, MeasurableSet (E N) ∧ D ⊆ E N ∧ E N ⊆ B) {F : ℕ → (Fin n → ℂ) → ℂ}
    {A : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * ψ z))) A atTop U) :
    ∃ W, IsCompact W ∧ W ∈ 𝓝 x₀ ∧ W ⊆ D ∧ ∃ C, ∃ v < (ψ (complexPoint x₀ y₁)).re,
      ∀ᶠ N : ℕ in atTop, ‖(∫ x in E N, F N (complexPoint x y₀)) -
        ∫ x in W, F N (complexPoint x y₁)‖ ≤ C * Real.exp (N * v) := by
  obtain ⟨ρ, hρ, v, hv, hx₀, hwall, hout⟩ := h.exists_re_le
  obtain ⟨m, S, hm, hSD, hmiss, hfacet⟩ := exists_cells h.isCompact hρ
  set W := ⋃ k ∈ S, cell m k
  have hWD : W ⊆ D := iUnion₂_subset hSD
  have hW : IsCompact W := isCompact_biUnion_cell m S
  have hthick : Metric.thickening ρ (frontier D) ⊆ Metric.cthickening ρ (frontier D) :=
    Metric.thickening_subset_cthickening _ _
  have hWx₀ : W ∈ 𝓝 x₀ := by
    filter_upwards [isOpen_interior.mem_nhds h.re_mem,
      Metric.isClosed_cthickening.isOpen_compl.mem_nhds hx₀] with x hx hxρ
    exact not_not.1 fun hxW => hxρ (hthick (hmiss x (interior_subset hx) hxW))
  have hbase : Continuous fun x => complexPoint x y₀ :=
    continuous_complexPoint continuous_id continuous_const
  have hprism : Continuous fun p : (Fin n → ℝ) × ℝ => complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)) :=
    continuous_complexPoint continuous_fst (by fun_prop)
  obtain ⟨M, hM0, hM⟩ := exists_norm_le h.isOpen (h.eventually_continuousOn hF) hlim
    ((h.isCompact_base.image hbase).union ((h.isCompact.prod isCompact_Icc).image hprism))
    (union_subset (image_subset_iff.2 h.base_mem)
      (image_subset_iff.2 fun p hp => h.mem p.1 hp.1 p.2 hp.2))
  refine ⟨W, hW, hWx₀, hWD, (2 * (∑ j, |(y₁ - y₀) j|) * S.card * (m / (m : ℝ) ^ n) +
    volume.real B) * M, v, hv, ?_⟩
  filter_upwards [hF, hM, hE] with N hFN hMN ⟨hEN, hDE, hEB⟩
  have hle : ∀ z, ‖F N z * cexp (-(N * ψ z))‖ ≤ M → (ψ z).re ≤ v → ‖F N z‖ ≤ M * Real.exp (N * v) :=
    fun z hz hzv => by
      rw [norm_mul, norm_exp, neg_re, ← ofReal_natCast, re_ofReal_mul, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _)] at hz
      exact hz.trans (by gcongr)
  have h1 := norm_setIntegral_shift_sub_le (F := F N) (y := y₀) (w := y₁ - y₀)
    (B := M * Real.exp (N * v)) h.isOpen hFN hm (fun k hk x hx s hs => h.mem x (hSD k hk hx) s hs)
    fun j x hx s hs => hle _ (hMN _ (Or.inr ⟨(x, s), ⟨(hfacet j x hx).1, hs⟩, rfl⟩))
      (hwall x (hfacet j x hx).1 (hthick (hfacet j x hx).2) s hs)
  have hBtop : volume B < ⊤ := h.isCompact_base.measure_lt_top
  have h2 : ‖∫ x in E N \ W, F N (complexPoint x y₀)‖ ≤ M * Real.exp (N * v) * volume.real B := by
    refine (norm_setIntegral_le_of_norm_le_const (C := M * Real.exp (N * v))
      ((measure_mono (sdiff_subset.trans hEB)).trans_lt hBtop) fun x hx => ?_).trans ?_
    · refine hle _ (hMN _ (Or.inl (mem_image_of_mem _ (hEB hx.1)))) ?_
      by_cases hxD : x ∈ D
      · simpa using hwall x hxD (hthick (hmiss x hxD hx.2)) 0 (by simp)
      · exact hout x (hEB hx.1) hxD
    · exact mul_le_mul_of_nonneg_left (measureReal_mono (sdiff_subset.trans hEB) hBtop.ne)
        (by positivity)
  rw [setIntegral_sdiff (f := fun x => F N (complexPoint x y₀)) hW.measurableSet
    (((hFN.continuousOn.comp hbase.continuousOn h.base_mem).integrableOn_compact
      h.isCompact_base).mono_set hEB) (hWD.trans hDE)] at h2
  rw [add_sub_cancel] at h1
  calc _ = ‖((∫ x in E N, F N (complexPoint x y₀)) - ∫ x in W, F N (complexPoint x y₀)) -
        ((∫ x in W, F N (complexPoint x y₁)) - ∫ x in W, F N (complexPoint x y₀))‖ := by
        congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add h2 h1
    _ = _ := by ring

/-- **The growth of the integral** over sets between `D` and the base is given by the saddle. -/
theorem tendsto_of_subset (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) {E : ℕ → Set (Fin n → ℝ)}
    (hE : ∀ᶠ N in atTop, MeasurableSet (E N) ∧ D ⊆ E N ∧ E N ⊆ B) {F : ℕ → (Fin n → ℂ) → ℂ}
    {A : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * ψ z))) A atTop U) :
    Tendsto (fun N : ℕ => ((√N ^ n : ℝ) : ℂ) * (∫ x in E N, F N (complexPoint x y₀)) /
        cexp (N * ψ (complexPoint x₀ y₁))) atTop
      (𝓝 (A (complexPoint x₀ y₁) *
        ∫ u : Fin n → ℝ, cexp (saddleForm ψ (complexPoint x₀ y₁) (realVec u)))) := by
  obtain ⟨W, hW, hWx₀, hWD, C, v, hv, hC⟩ := h.exists_norm_sub_le hE hF hlim
  exact tendsto_of_norm_sub_setIntegral_le h.isOpen h.differentiableOn hW hWx₀
    (fun x hx => by simpa using h.mem x (hWD hx) 1 (by simp)) h.fderiv_eq_zero h.pos
    (fun x hx => h.re_le x (hWD hx)) (hF.mono fun _ hN => hN.continuousOn) hlim hv hC

/-- **The growth of the integral** over the base is given by the saddle. -/
theorem tendsto (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) {F : ℕ → (Fin n → ℂ) → ℂ}
    {A : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) U)
    (hlim : TendstoLocallyUniformlyOn (fun N z => F N z * cexp (-(N * ψ z))) A atTop U) :
    Tendsto (fun N : ℕ => ((√N ^ n : ℝ) : ℂ) * (∫ x in B, F N (complexPoint x y₀)) /
        cexp (N * ψ (complexPoint x₀ y₁))) atTop
      (𝓝 (A (complexPoint x₀ y₁) *
        ∫ u : Fin n → ℝ, cexp (saddleForm ψ (complexPoint x₀ y₁) (realVec u)))) :=
  h.tendsto_of_subset
    (.of_forall fun _ => ⟨h.isCompact_base.measurableSet, h.subset, Subset.rfl⟩) hF hlim

/-- The Gaussian integral of the saddle is not zero. -/
theorem integral_ne_zero (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c)
    (h2 : DifferentiableAt ℂ (fderiv ℂ ψ) (complexPoint x₀ y₁)) :
    ∫ u : Fin n → ℝ, cexp (saddleForm ψ (complexPoint x₀ y₁) (realVec u)) ≠ 0 := by
  have hD : (fun x => x₀ + x) ⁻¹' D ∈ 𝓝 0 :=
    (continuous_const_add x₀).tendsto' 0 x₀ (add_zero x₀) (mem_interior_iff_mem_nhds.1 h.re_mem)
  have hsum : ∀ (L : (Fin n → ℂ) →L[ℂ] ℂ) v, ∑ i, L (Pi.single i 1) * v i = L v := fun L v => by
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hline : ∀ z v : Fin n → ℂ, HasDerivAt (fun t : ℂ => z + t • v) v 0 := fun z v => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  refine integral_exp_saddleForm_ne_zero (g := fun z i => fderiv ℂ ψ z (Pi.single i 1))
    (H := .of fun i j => fderiv ℂ (fderiv ℂ ψ) (complexPoint x₀ y₁) (Pi.single j 1) (Pi.single i 1))
    h.isOpen h.saddle_mem h.differentiableOn h.fderiv_eq_zero hD h.pos (fun x hx => ?_) ?_ ?_
  · have h1 := complexPoint_add_real x₀ y₁ x 1
    rw [ofReal_one, one_smul, one_smul] at h1
    rw [h1]
    simpa using h.re_le _ hx
  · filter_upwards [h.isOpen.mem_nhds h.saddle_mem] with z hz v
    rw [hsum]
    exact (h.differentiableOn.differentiableAt
      (h.isOpen.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline z v) (by simp)
  · intro v i
    have h1 := hsum ((fderiv ℂ (fderiv ℂ ψ) (complexPoint x₀ y₁)).flip (Pi.single i 1)) v
    simp only [ContinuousLinearMap.flip_apply] at h1
    simp only [Matrix.of_apply, h1]
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin n → ℂ)).hasFDerivAt.comp_hasDerivAt 0
      (h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline _ v) (by simp))

/-- The open set on which the exponent is smaller than at the saddle. -/
theorem isOpen_re_lt (h : IsSaddleAbove ψ U B D y₀ y₁ x₀ c) :
    IsOpen (U ∩ {z | (ψ z).re < (ψ (complexPoint x₀ y₁)).re}) :=
  (continuous_re.comp_continuousOn h.differentiableOn.continuousOn).isOpen_inter_preimage h.isOpen
    isOpen_Iio

/-- The base may be raised a little, and then the exponent needs to be holomorphic only on an open
set `V` that contains the way from the new base to the saddle. -/
theorem eventually_base (h : IsSaddleAbove ψ U B D 0 y₁ x₀ c) :
    ∀ᶠ y₀ in 𝓝 (0 : Fin n → ℝ), ∀ V, IsOpen V →
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (y₀ + s • (y₁ - y₀)) ∈ V) →
        IsSaddleAbove ψ (U ∩ V) B D y₀ y₁ x₀ c := by
  have hb : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => complexPoint p.2 p.1 :=
    continuous_complexPoint continuous_snd continuous_fst
  have hp : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      complexPoint p.2.1 (p.1 + p.2.2 • (y₁ - p.1)) :=
    continuous_complexPoint (by fun_prop) (by fun_prop)
  have h1 : ∀ᶠ y₀ in 𝓝 (0 : Fin n → ℝ), ∀ x ∈ B, complexPoint x y₀ ∈ U :=
    h.isCompact_base.eventually_forall_of_forall_eventually fun x hx =>
      hb.continuousAt.eventually_mem (h.isOpen.mem_nhds (h.base_mem x hx))
  have h2 : ∀ᶠ y₀ in 𝓝 (0 : Fin n → ℝ), ∀ x ∈ B \ interior D,
      complexPoint x y₀ ∈ U ∩ {z | (ψ z).re < (ψ (complexPoint x₀ y₁)).re} :=
    (h.isCompact_base.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx =>
      hb.continuousAt.eventually_mem
        (h.isOpen_re_lt.mem_nhds ⟨h.base_mem x hx.1, h.re_lt_of_notMem x hx.1 hx.2⟩)
  have h3 : ∀ᶠ y₀ in 𝓝 (0 : Fin n → ℝ), ∀ p ∈ D ×ˢ Icc (0 : ℝ) 1,
      complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)) ∈ U :=
    (h.isCompact.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hpD =>
      hp.continuousAt.eventually_mem (h.isOpen.mem_nhds (h.mem p.1 hpD.1 p.2 hpD.2))
  have h4 : ∀ᶠ y₀ in 𝓝 (0 : Fin n → ℝ), ∀ p ∈ frontier D ×ˢ Icc (0 : ℝ) 1,
      complexPoint p.1 (y₀ + p.2 • (y₁ - y₀)) ∈
        U ∩ {z | (ψ z).re < (ψ (complexPoint x₀ y₁)).re} :=
    ((h.isCompact.of_isClosed_subset isClosed_frontier h.frontier_subset).prod
      isCompact_Icc).eventually_forall_of_forall_eventually fun p hpD =>
      hp.continuousAt.eventually_mem (h.isOpen_re_lt.mem_nhds
        ⟨h.mem p.1 (h.frontier_subset hpD.1) p.2 hpD.2,
          h.re_lt_of_mem_frontier p.1 hpD.1 p.2 hpD.2⟩)
  filter_upwards [h1, h2, h3, h4] with y₀ h1 h2 h3 h4 V hV hVmem
  exact
    { isOpen := h.isOpen.inter hV
      differentiableOn := h.differentiableOn.mono inter_subset_left
      isCompact_base := h.isCompact_base
      isCompact := h.isCompact
      subset := h.subset
      base_mem := fun x hx => ⟨h1 x hx, by simpa using hVmem x 0 (by simp)⟩
      mem := fun x hx s hs => ⟨h3 (x, s) ⟨hx, hs⟩, hVmem x s hs⟩
      re_mem := h.re_mem
      fderiv_eq_zero := h.fderiv_eq_zero
      pos := h.pos
      re_le := h.re_le
      re_lt_of_notMem := fun x hx hxD => (h2 x ⟨hx, hxD⟩).2
      re_lt_of_mem_frontier := fun x hx s hs => (h4 (x, s) ⟨hx, hs⟩).2 }

/-- The base may be raised a little towards the saddle. -/
theorem eventually_raise (h : IsSaddleAbove ψ U B D 0 y₁ x₀ c) {V : Set (Fin n → ℂ)}
    (hV : IsOpen V) (hVmem : ∀ x, ∀ s ∈ Ioc (0 : ℝ) 1, complexPoint x (s • y₁) ∈ V) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSaddleAbove ψ (U ∩ V) B D (ε • y₁) y₁ x₀ c := by
  have ht : Tendsto (fun ε : ℝ => ε • y₁) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h.eventually_base, Ioo_mem_nhdsGT one_pos] with ε h1 hε
  refine h1 V hV fun x s hs => ?_
  rw [show ε • y₁ + s • (y₁ - ε • y₁) = (ε + s * (1 - ε)) • y₁ by module]
  exact hVmem x _ ⟨by nlinarith [hs.1, hε.1, hε.2], by nlinarith [hs.2, hε.1, hε.2]⟩

end IsSaddleAbove

end KashaevVolumeConjecture.LatticeSaddle
