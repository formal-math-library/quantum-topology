/-
A function cutting out the first opened piece of a diagram.
-/
import Canon.Trisection.Proofs.Node.OpenedPieces
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The cut along the first opened piece

A map of the model onto a set which near a point extends to a local diffeomorphism gives the set a
regular equation there.  Patched by a partition of unity these equations cut out the first opened
piece of a diagram as a regular sublevel.

## Main results

* `HandleCalculus.differential_pos_of_sign`: where one regular function is positive and another is
  not negative, the second rises along every vector along which the first does.
* `HandleCalculus.exists_local_height`: the local equation.
* `HandleCalculus.IsPieceData.exists_levelFunction`: the cut.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f g : M → ℝ} {x : M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- In the chart at a point the differential there is the derivative along lines. -/
theorem hasDerivAt_chart_line {h : M → ℝ} (hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) h x)
    (v : EuclideanSpace ℝ (Fin 4)) :
    HasDerivAt (fun t : ℝ => h ((extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x x + t • v)))
      (Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) h x v) 0 := by
  have hd : HasFDerivAt (h ∘ (extChartAt (𝓡 4) x).symm)
      (Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) h x) (extChartAt (𝓡 4) x x) := by
    have := hh.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      id_comp, modelWithCornersSelf_coe, range_id] at this
    exact this.hasFDerivAt univ_mem
  have hl : HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) x x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (extChartAt (𝓡 4) x x)
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd hl (by simp)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Where one regular function is positive and another is not negative, both vanishing at the
point, the second rises along every vector along which the first does. -/
theorem differential_pos_of_sign (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g x) (hfx : f x = 0) (hgx : g x = 0)
    (hsign : ∀ᶠ z in 𝓝 x, 0 < f z → 0 ≤ g z)
    (hne : Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) f x v) :
    0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) g x v := by
  set A := Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) f x
  set B := Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) g x
  have hall : ∀ w, 0 < A w → 0 ≤ B w := fun w hw => by
    set γ : ℝ → M := fun t => (extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x x + t • w)
    have h0 : γ 0 = x := by simp [γ]
    have hγ : ContinuousAt γ 0 :=
      (continuousAt_extChartAt_symm x).comp_of_eq (by fun_prop) (by simp)
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
    refine ge_of_tendsto ((hasDerivAt_chart_line hg w).tendsto_slope.mono_left hmono) ?_
    have he := (hγ.tendsto.eventually (h0.symm ▸ hsign)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [((hasDerivAt_chart_line hf w).tendsto_slope.mono_left hmono).eventually
      (lt_mem_nhds hw), eventually_mem_nhdsWithin, he] with t ht (ht0 : 0 < t) hs
    rw [slope_def_field, sub_zero, show f (γ 0) = 0 from h0.symm ▸ hfx, sub_zero] at ht
    rw [slope_def_field, sub_zero, show g (γ 0) = 0 from h0.symm ▸ hgx, sub_zero]
    exact div_nonneg (hs ((div_pos_iff_of_pos_right ht0).1 ht)) ht0.le
  refine (hall v hv).lt_of_ne fun h0 => hne (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨s, hs, hpos⟩ : ∃ s > (0 : ℝ), 0 < A v + s * A w ∧ 0 < A v + -s * A w := by
    refine ⟨A v / (|A w| + 1), by positivity, ?_⟩
    have h1 : A v / (|A w| + 1) * |A w| < A v := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (A w)]
    have h2 := le_abs_self (A w)
    have h3 := neg_abs_le (A w)
    have h4 : (0 : ℝ) ≤ A v / (|A w| + 1) := by positivity
    constructor <;> nlinarith
  have h1 := hall (v + s • w) (by simpa using hpos.1)
  have h2 := hall (v + (-s) • w) (by simpa using hpos.2)
  rw [map_add, map_smul, ← h0, zero_add, smul_eq_mul] at h1 h2
  simp only [ContinuousLinearMap.zero_apply]
  nlinarith

variable [T2Space M] {k : ℕ} {F G : EuclideanSpace ℝ (Fin 4) → M} {q : EuclideanSpace ℝ (Fin 4)}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A map of the model which at a point agrees with a local diffeomorphism gives a regular local
equation of its image there, in which it is the height. -/
theorem exists_local_height (hF : ContinuousOn F (Trisection.model k))
    (hi : InjOn F (Trisection.model k)) (hq : q ∈ Trisection.model k)
    (hG : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G q) (hFG : F =ᶠ[𝓝[Trisection.model k] q] G) :
    ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ F q ∈ U ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ σ U ∧
      (∀ z ∈ U, z ∈ F '' Trisection.model k ↔ σ z ≤ 0) ∧
      (∀ z ∈ U, z ∈ interior (F '' Trisection.model k) ↔ σ z < 0) ∧
      (∀ p ∈ Trisection.model k, F p ∈ U → σ (F p) = Model.height k p) ∧
      ∀ z ∈ U, σ z = 0 → Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) σ z ≠ 0 := by
  obtain ⟨Ψ, hΨ, heq⟩ := hG
  obtain ⟨N, hNo, hqN, hNeq⟩ := mem_nhdsWithin.1 hFG
  set N' := N ∩ Ψ.source
  have hN' : IsOpen N' := hNo.inter Ψ.open_source
  have hFΨ : ∀ p ∈ Trisection.model k, p ∈ N' → F p = Ψ.toPartialEquiv p := fun p hp hpN =>
    (hNeq ⟨hpN.1, hp⟩ : F p = G p).trans (heq hpN.2)
  set K := Trisection.model k \ N'
  have hK : IsCompact K := (Model.isCompact_model k).diff hN'
  set U := Ψ.toPartialEquiv '' N' \ F '' K
  have hUo : IsOpen U :=
    (Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hN' inter_subset_right).sdiff
      (hK.image_of_continuousOn (hF.mono Set.diff_subset)).isClosed
  have hqU : F q ∈ U := by
    refine ⟨⟨q, ⟨hqN, hΨ⟩, (hFΨ q hq ⟨hqN, hΨ⟩).symm⟩, ?_⟩
    rintro ⟨p, ⟨hp, hpN⟩, hpq⟩
    exact hpN ((hi hp hq hpq).symm ▸ ⟨hqN, hΨ⟩)
  set σ : M → ℝ := Model.height k ∘ Ψ.toPartialEquiv.symm
  have hUt : U ⊆ Ψ.target := by
    rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    exact Ψ.map_source hp.2
  have hval : ∀ p ∈ Trisection.model k, F p ∈ U → p ∈ N' ∧ σ (F p) = Model.height k p := by
    intro p hp hpU
    have hpN : p ∈ N' := by_contra fun hpN => hpU.2 ⟨p, ⟨hp, hpN⟩, rfl⟩
    refine ⟨hpN, ?_⟩
    show Model.height k (Ψ.toPartialEquiv.symm (F p)) = _
    rw [hFΨ p hp hpN, Ψ.left_inv hpN.2]
  have hiff : ∀ z ∈ U, z ∈ F '' Trisection.model k ↔ σ z ≤ 0 := fun z hz => by
    refine ⟨?_, fun hs => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      rw [(hval p hp hz).2]
      exact Model.mem_model_iff.1 hp
    · obtain ⟨⟨p, hp, rfl⟩, -⟩ := hz
      have hpm : p ∈ Trisection.model k := Model.mem_model_iff.2 (by
        simpa [σ, Ψ.left_inv hp.2] using hs)
      exact ⟨p, hpm, hFΨ p hpm hp⟩
  have hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ σ U :=
    ((Model.contDiff_height k).contMDiff.comp_contMDiffOn Ψ.contMDiffOn_invFun).mono hUt
  refine ⟨U, σ, hUo, hqU, hσ, hiff, fun z hz => ⟨fun hint => ?_, fun hs => ?_⟩,
    fun p hp hpU => (hval p hp hpU).2, fun z hz hs => ?_⟩
  · refine lt_of_le_of_ne ((hiff z hz).1 (interior_subset hint)) fun h0 => ?_
    obtain ⟨p, hp, rfl⟩ := interior_subset hint
    have := (mem_interior_image_iff (Model.isCompact_model k) hF hi hp).1 hint
    rw [Model.interior_model] at this
    exact (show Model.height k p < 0 from this).ne ((hval p hp hz).2.symm.trans h0)
  · exact interior_maximal (fun y hy => (hiff y hy.1).2 (le_of_lt hy.2))
      (hσ.continuousOn.isOpen_inter_preimage hUo isOpen_Iio) ⟨hz, hs⟩
  · obtain ⟨p, hp, rfl⟩ := hz.1
    have hh : σ ∘ Ψ.toPartialEquiv =ᶠ[𝓝 p] Model.height k := by
      filter_upwards [Ψ.open_source.mem_nhds hp.2] with r hr
      show Model.height k (Ψ.toPartialEquiv.symm (Ψ.toPartialEquiv r)) = _
      rw [Ψ.left_inv hr]
    intro h0
    have hne := Model.fderiv_height_ne_zero (k := k) (q := p) (by
      simpa [σ, Ψ.left_inv hp.2] using hs)
    rw [← mfderiv_eq_fderiv, ← hh.mfderiv_eq, mfderiv_comp p
      (((hσ _ hz).contMDiffAt (hUo.mem_nhds hz)).mdifferentiableAt (by simp))
      (((Ψ.contMDiffOn_toFun p hp.2).contMDiffAt (Ψ.open_source.mem_nhds hp.2)).mdifferentiableAt
        (by simp))] at hne
    refine hne (ContinuousLinearMap.ext fun u => ?_)
    exact DFunLike.congr_fun h0 _

end Manifold

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
  {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}

/-- The first opened piece is a regular sublevel. -/
theorem IsPieceData.exists_levelFunction (hd : IsPieceData T Φ piece 0 f e)
    (h : IsDiagramTube T X Φ piece) :
    ∃ τ : X.carrier → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0) ∧
      (∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0)) ∧
      ∀ y, τ y = 0 → Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0 := by
  classical
  have := h.compactSpace
  set P := openedPart Φ piece 0
  have hP : IsClosed P := h.isClosed_openedPart 0
  -- local equations
  have hloc : ∀ y : X.carrier, ∃ (U : Set X.carrier) (σ : X.carrier → ℝ), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ σ U ∧ (∀ z ∈ U, z ∈ P ↔ σ z ≤ 0) ∧
      (∀ z ∈ U, z ∈ interior P ↔ σ z < 0) ∧
      ∀ z ∈ U, σ z = 0 → Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) σ z ≠ 0 := by
    intro y
    by_cases hy : y ∈ P
    · obtain ⟨q, hq, rfl⟩ := (hd.image_openedMap h).ge hy
      obtain ⟨G, hG, hFG⟩ := hd.exists_localDiffeomorph h hq
      obtain ⟨U, σ, h1, h2, h3, h4, h5, -, h7⟩ := exists_local_height
        (hd.continuousOn_openedMap h) (hd.injOn_openedMap h) hq hG hFG
      rw [hd.image_openedMap h] at h4 h5
      exact ⟨U, σ, h1, h2, h3, h4, h5, h7⟩
    · exact ⟨Pᶜ, fun _ => 1, hP.isOpen_compl, hy, contMDiffOn_const,
        fun z hz => iff_of_false hz (by norm_num),
        fun z hz => iff_of_false (fun hi => hz (interior_subset hi)) (by norm_num),
        fun z _ h0 => absurd h0 one_ne_zero⟩
  choose U σ hUo hyU hσ hle hlt hreg using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun y _ => mem_iUnion.2 ⟨y, hyU y⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := t) (𝓡 4) isClosed_univ
    (fun i => U i) (fun i => hUo i) fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  have hmem : ∀ (i : t) z, ρ i z ≠ 0 → z ∈ U i := fun i z hz => hρ i (subset_tsupport _ hz)
  set τ : X.carrier → ℝ := fun z => ∑ i, ρ i z * σ i z
  have hterm : ∀ i : t, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun z => ρ i z * σ i z := fun i =>
    contMDiff_of_tsupport fun z hz => by
      have hzU : z ∈ U i := hρ i (tsupport_mul_subset_left hz)
      exact (ρ i).contMDiff.contMDiffAt.mul ((hσ i z hzU).contMDiffAt ((hUo i).mem_nhds hzU))
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ := contMDiff_finsetSum fun i _ => hterm i
  have hex : ∀ z, ∃ i, 0 < ρ i z := fun z => by
    by_contra hc
    push Not at hc
    have h0 : ∀ i, ρ i z = 0 := fun i => le_antisymm (hc i) (ρ.nonneg i z)
    simpa [h0] using ρ.sum_eq_one (mem_univ z)
  have hnp : ∀ z ∈ P, ∀ i : t, ρ i z * σ i z ≤ 0 := fun z hz i => by
    rcases eq_or_ne (ρ i z) 0 with h0 | h0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i z) ((hle i z (hmem i z h0)).1 hz)
  have hpos : ∀ z, z ∉ P → 0 < τ z := fun z hz => by
    obtain ⟨i, hi⟩ := hex z
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos hi
      (not_le.1 fun h0 => hz ((hle i z (hmem i z hi.ne')).2 h0))⟩
    rcases eq_or_ne (ρ j z) 0 with h0 | h0
    · simp [h0]
    · exact mul_nonneg (ρ.nonneg j z) (le_of_lt (not_le.1 fun h1 =>
        hz ((hle j z (hmem j z h0)).2 h1)))
  have hneg : ∀ z ∈ interior P, τ z < 0 := fun z hz => by
    obtain ⟨i, hi⟩ := hex z
    exact Finset.sum_neg' (fun j _ => hnp z (interior_subset hz) j) ⟨i, Finset.mem_univ i,
      mul_neg_of_pos_of_neg hi ((hlt i z (hmem i z hi.ne')).1 hz)⟩
  have hle' : ∀ z, τ z ≤ 0 ↔ z ∈ P := fun z =>
    ⟨fun h0 => by_contra fun hz => h0.not_gt (hpos z hz),
      fun hz => Finset.sum_nonpos fun i _ => hnp z hz i⟩
  have hzero : ∀ z ∈ P, z ∉ interior P → ∀ i : t, z ∈ U i → σ i z = 0 := fun z hz hz' i hi =>
    le_antisymm ((hle i z hi).1 hz) (not_lt.1 fun h0 => hz' ((hlt i z hi).2 h0))
  have hτ0 : ∀ z ∈ P, z ∉ interior P → τ z = 0 := fun z hz hz' =>
    Finset.sum_eq_zero fun i _ => by
      rcases eq_or_ne (ρ i z) 0 with h0 | h0
      · simp [h0]
      · simp [hzero z hz hz' i (hmem i z h0)]
  have hlt' : ∀ z, τ z < 0 ↔ z ∈ interior P := fun z =>
    ⟨fun h0 => by_contra fun hz => h0.ne (hτ0 z ((hle' z).1 h0.le) hz), hneg z⟩
  refine ⟨τ, hτ, hle', hlt', fun y hy h0 => ?_⟩
  have hyP : y ∈ P := (hle' y).1 hy.le
  have hyi : y ∉ interior P := fun hi => ((hlt' y).2 hi).ne hy
  obtain ⟨i₀, hi₀⟩ := hex y
  obtain ⟨v, hv⟩ : ∃ v, 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (σ i₀) y v := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1
      (hreg i₀ y (hmem i₀ y hi₀.ne') (hzero y hyP hyi i₀ (hmem i₀ y hi₀.ne')))
    simp only [ContinuousLinearMap.zero_apply] at hv
    rcases hv.lt_or_gt with hv | hv
    exacts [⟨-v, by rw [map_neg]; linarith⟩, ⟨v, hv⟩]
  have hdiff : ∀ i : t, y ∈ U i → MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (σ i) y := fun i hi =>
    ((hσ i y hi).contMDiffAt ((hUo i).mem_nhds hi)).mdifferentiableAt (by simp)
  -- along a line with the velocity `v` every term rises
  set γ : ℝ → X.carrier := fun s =>
    (extChartAt (𝓡 4) y).symm (extChartAt (𝓡 4) y y + s • v)
  have hγ0 : γ 0 = y := by simp [γ]
  have hsum : HasDerivAt (fun s => τ (γ s))
      (∑ i : t, if y ∈ U i then ρ i y * Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (σ i) y v else 0) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hi : y ∈ U i
    · rw [if_pos hi]
      refine (((hasDerivAt_chart_line ((ρ i).contMDiff.mdifferentiableAt (by simp)) v)).mul
        (hasDerivAt_chart_line (hdiff i hi) v)).congr_deriv ?_
      simp only [show (extChartAt (𝓡 4) y).symm (extChartAt (𝓡 4) y y + (0 : ℝ) • v) = y from hγ0,
        hzero y hyP hyi i hi, mul_zero, zero_add]
    · rw [if_neg hi]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have hn : ∀ᶠ z in 𝓝 (γ 0), ρ i z = 0 := by
        rw [hγ0]
        exact notMem_tsupport_iff_eventuallyEq.1 fun hs => hi (hρ i hs)
      have hγ : ContinuousAt γ 0 :=
        (continuousAt_extChartAt_symm y).comp_of_eq (by fun_prop) (by simp)
      filter_upwards [hγ.tendsto.eventually hn] with s hs
      simp [hs]
  have hd0 := (hasDerivAt_chart_line (hτ.mdifferentiableAt (by simp)) v).unique hsum
  rw [h0, ContinuousLinearMap.zero_apply] at hd0
  refine hd0.not_lt ?_
  have hall : ∀ i : t, y ∈ U i → 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (σ i) y v := fun i hi => by
    refine differential_pos_of_sign (hdiff i₀ (hmem i₀ y hi₀.ne')) (hdiff i hi)
      (hzero y hyP hyi i₀ (hmem i₀ y hi₀.ne')) (hzero y hyP hyi i hi) ?_
      (hreg i y hi (hzero y hyP hyi i hi)) hv
    filter_upwards [(hUo i₀).mem_nhds (hmem i₀ y hi₀.ne'), (hUo i).mem_nhds hi] with z hz0 hz hp
    exact le_of_lt (not_le.1 fun h1 => hp.not_ge ((hle i₀ z hz0).1 ((hle i z hz).2 h1)))
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · split_ifs with hi
    exacts [mul_nonneg (ρ.nonneg i y) (hall i hi).le, le_rfl]
  · rw [if_pos (hmem i₀ y hi₀.ne')]
    exact mul_pos hi₀ (hall i₀ (hmem i₀ y hi₀.ne'))

end HandleCalculus

end
