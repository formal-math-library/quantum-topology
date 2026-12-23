import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.VectorBundle.Basic

/-!
# Transport of vectors between nearby fibres

A real vector bundle over a locally compact Hausdorff space has, for each compact set `K` of the
base, a continuous map that carries a vector over `x` to a vector over `y`, is the identity for
`y = x ∈ K`, and carries no nonzero vector to zero when `y` is near such an `x`. It is a weighted
sum of the transports in finitely many local trivialisations.
-/

noncomputable section

open Bundle Set Filter
open scoped Topology

namespace Canon

variable {B : Type*} [TopologicalSpace B] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  [VectorBundle ℝ V E]

/-- The transport in the trivialisation at `x`, weighted at both ends by `f`. -/
def weightedTransport (x : B) (f : B → ℝ) (p : TotalSpace V E × B) : E p.2 :=
  (f p.2 * f p.1.proj) •
    (trivializationAt V E x).symmₗ ℝ p.2 (trivializationAt V E x p.1).2

/-- Read in any trivialisation at a point near the target, a weighted transport is continuous. -/
theorem continuousAt_weightedTransport {x : B} {f : B → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ (trivializationAt V E x).baseSet) (p₀ : TotalSpace V E × B) :
    ContinuousAt (fun p : TotalSpace V E × B =>
      (trivializationAt V E p₀.2).linearMapAt ℝ p.2 (weightedTransport x f p)) p₀ := by
  set e := trivializationAt V E x
  set e₀ := trivializationAt V E p₀.2
  have hproj : Continuous fun p : TotalSpace V E × B => p.1.proj :=
    (FiberBundle.continuous_proj V E).comp continuous_fst
  by_cases h : p₀.2 ∈ tsupport f ∧ p₀.1.proj ∈ tsupport f
  · have h₂ : p₀.2 ∈ e.baseSet ∩ e₀.baseSet :=
      ⟨hs h.1, mem_baseSet_trivializationAt V E p₀.2⟩
    have hU : (e.baseSet ∩ e₀.baseSet) ∈ 𝓝 p₀.2 :=
      (e.open_baseSet.inter e₀.open_baseSet).mem_nhds h₂
    have he : ContinuousAt (fun p : TotalSpace V E × B => (e p.1).2) p₀ :=
      ((e.continuousAt (e.mem_source.2 (hs h.2))).comp continuousAt_fst).snd
    have hc : ContinuousAt (fun p : TotalSpace V E × B => e.coordChangeL ℝ e₀ p.2 (e p.1).2)
        p₀ :=
      ((((continuousOn_coordChange ℝ e e₀).continuousAt hU).comp
        (x := p₀) continuousAt_snd)).clm_apply he
    refine ((((hf.comp continuous_snd).mul (hf.comp hproj)).continuousAt).smul hc).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hU] with p hp
    have hcc : e₀.linearMapAt ℝ p.2 (e.symmₗ ℝ p.2 (e p.1).2) =
        e.coordChangeL ℝ e₀ p.2 (e p.1).2 := by
      rw [Trivialization.coe_linearMapAt_of_mem _ hp.2, Trivialization.coe_symmₗ _ hp.1,
        Trivialization.coordChangeL_apply e e₀ hp]
    simp only [Pi.smul_apply', Pi.mul_apply, Function.comp_apply, weightedTransport, map_smul]
    exact congrArg _ hcc.symm
  · refine continuousAt_const.congr (f := fun _ => 0) ?_
    rw [not_and_or] at h
    rcases h with h | h
    · filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((isClosed_tsupport f).isOpen_compl.mem_nhds h)] with p hp
      simp [weightedTransport, image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport f from hp)]
    · filter_upwards [hproj.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport f).isOpen_compl.mem_nhds h)] with p hp
      simp [weightedTransport,
        image_eq_zero_of_notMem_tsupport (show p.1.proj ∉ tsupport f from hp)]

/-- Vectors are carried continuously between nearby fibres over a compact set, each to itself
over its own foot. -/
theorem exists_transport [T2Space B] [LocallyCompactSpace B] [FiniteDimensional ℝ V] {K : Set B}
    (hK : IsCompact K) :
    ∃ (T : ∀ p : TotalSpace V E × B, E p.2),
      Continuous (fun p => (⟨p.2, T p⟩ : TotalSpace V E)) ∧
      (∀ w : TotalSpace V E, w.proj ∈ K → T (w, w.proj) = w.2) ∧
      ∀ x ∈ K, ∀ᶠ q in 𝓝 (x, x), ∀ w : E q.1, w ≠ 0 → T (⟨q.1, w⟩, q.2) ≠ 0 := by
  classical
  have hloc : ∀ x ∈ K, ∃ f : C(B, ℝ), (∀ᶠ y in 𝓝 x, f y = 1) ∧
      tsupport f ⊆ (trivializationAt V E x).baseSet := fun x _ => by
    obtain ⟨C, hC, hCx, hCU⟩ := exists_compact_subset (trivializationAt V E x).open_baseSet
      (mem_baseSet_trivializationAt V E x)
    obtain ⟨D, hD, hDx, hDC⟩ := exists_compact_subset isOpen_interior hCx
    obtain ⟨f, hf1, hf0, -, -⟩ := exists_continuous_one_zero_of_isCompact hD
      isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hDC)
    refine ⟨f, Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hDx) fun y hy => hf1 hy,
      (closure_minimal (fun y hy => interior_subset ?_) hC.isClosed).trans hCU⟩
    by_contra hy'
    exact hy (hf0 hy')
  choose f hf1 hfs using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => {y | f x hx y = 1}) hf1
  let c : B → ℝ := fun y => max 1 (∑ x ∈ t, f x.1 x.2 y * f x.1 x.2 y)
  have hc : Continuous c :=
    continuous_const.max (continuous_finsetSum t fun x _ => (f x.1 x.2).continuous.mul
      (f x.1 x.2).continuous)
  have hcpos : ∀ y, c y ≠ 0 := fun y => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  let T : ∀ p : TotalSpace V E × B, E p.2 :=
    fun p => (c p.1.proj)⁻¹ • ∑ x ∈ t, weightedTransport x.1 (f x.1 x.2) p
  have hcont : Continuous fun p => (⟨p.2, T p⟩ : TotalSpace V E) := by
    refine continuous_iff_continuousAt.2 fun p₀ =>
      (FiberBundle.continuousAt_totalSpace V _).2 ⟨continuousAt_snd, ?_⟩
    set e₀ := trivializationAt V E p₀.2
    have h : ContinuousAt (fun p : TotalSpace V E × B =>
        (c p.1.proj)⁻¹ • ∑ x ∈ t, e₀.linearMapAt ℝ p.2 (weightedTransport x.1 (f x.1 x.2) p))
        p₀ :=
      (((hc.comp ((FiberBundle.continuous_proj V E).comp continuous_fst)).continuousAt).inv₀
        (hcpos _)).smul (tendsto_finsetSum t fun x _ =>
          continuousAt_weightedTransport (f x.1 x.2).continuous (hfs x.1 x.2) p₀)
    refine h.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (e₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E p₀.2))] with p hp
    rw [← map_sum, ← map_smul, e₀.linearMapAt_apply, if_pos (show p.2 ∈ e₀.baseSet from hp)]
  have hid : ∀ w : TotalSpace V E, w.proj ∈ K → T (w, w.proj) = w.2 := fun w hw => by
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (ht hw)
    have h1 : (1 : ℝ) ≤ ∑ x ∈ t, f x.1 x.2 w.proj * f x.1 x.2 w.proj := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ => mul_self_nonneg _) hx)
      rw [show f x.1 x.2 w.proj = 1 from hwx, mul_one]
    have hpiece : ∀ x : K, weightedTransport x.1 (f x.1 x.2) (w, w.proj) =
        (f x.1 x.2 w.proj * f x.1 x.2 w.proj) • w.2 := fun x => by
      by_cases hb : w.proj ∈ (trivializationAt V E x.1).baseSet
      · exact congrArg ((f x.1 x.2 w.proj * f x.1 x.2 w.proj) • ·)
          (by rw [Trivialization.coe_symmₗ _ hb]; exact Trivialization.symm_apply_apply_mk _ hb w.2)
      · rw [weightedTransport,
          image_eq_zero_of_notMem_tsupport (fun h => hb (hfs x.1 x.2 h))]
        simp
    show (c w.proj)⁻¹ • ∑ x ∈ t, weightedTransport x.1 (f x.1 x.2) (w, w.proj) = w.2
    simp only [hpiece, ← Finset.sum_smul, smul_smul, c, max_eq_right h1]
    rw [inv_mul_cancel₀ (by linarith), one_smul]
  refine ⟨T, hcont, hid, fun x hx => ?_⟩
  set e := trivializationAt V E x
  have hb : (e.baseSet ×ˢ e.baseSet) ∈ 𝓝 (x, x) :=
    prod_mem_nhds (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E x))
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E x))
  let G : (B × B) × V → V := fun z =>
    e.linearMapAt ℝ z.1.2 (T (e.toOpenPartialHomeomorph.symm (z.1.1, z.2), z.1.2))
  have hxb := mem_baseSet_trivializationAt V E x
  have hG : ∀ v : V, ContinuousAt G ((x, x), v) := fun v => by
    have hsrc : (x, v) ∈ e.target := e.mem_target.2 hxb
    have h1 : ContinuousAt (fun z : (B × B) × V =>
        e.toOpenPartialHomeomorph.symm (z.1.1, z.2)) ((x, x), v) :=
      ContinuousAt.comp' (e.toOpenPartialHomeomorph.symm.continuousAt hsrc)
        (f := fun z : (B × B) × V => (z.1.1, z.2)) (by fun_prop)
    have h2 := (hcont.continuousAt.comp (f := fun z : (B × B) × V =>
        (e.toOpenPartialHomeomorph.symm (z.1.1, z.2), z.1.2)) (x := ((x, x), v))
      (h1.prodMk (by fun_prop)))
    refine (((e.continuousAt (e.mem_source.2 hxb)).comp h2).snd).congr ?_
    filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxb)] with z hz
    simp [G, e.linearMapAt_apply, if_pos (show z.1.2 ∈ e.baseSet from hz)]
  have hsph : ∀ᶠ q in 𝓝 (x, x), ∀ v ∈ Metric.sphere (0 : V) 1, G (q, v) ≠ 0 := by
    refine (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    refine (hG v).eventually_ne ?_
    have hT := hid (e.toOpenPartialHomeomorph.symm (x, v))
      (by rw [e.proj_symm_apply (e.mem_target.2 hxb)]; exact hx)
    have hkey : G ((x, x), v) = v := by
      simp only [G]
      rw [← e.mk_symm hxb] at hT ⊢
      rw [hT, e.linearMapAt_apply, if_pos hxb, e.apply_mk_symm hxb]
    rw [hkey]
    exact ne_zero_of_mem_unit_sphere (⟨v, hv⟩ : Metric.sphere (0 : V) 1)
  filter_upwards [hsph, hb] with q hq hqb w hw hTw
  have hv : e.linearMapAt ℝ q.1 w ≠ 0 := fun h0 => hw <| by
    have := congrArg (e.symmₗ ℝ q.1) h0
    rwa [Trivialization.symmₗ_linearMapAt _ hqb.1, map_zero] at this
  set v := e.linearMapAt ℝ q.1 w with hvdef
  apply hq (‖v‖⁻¹ • v) (by simp [norm_smul, norm_ne_zero_iff.2 hv])
  have hw' : e.toOpenPartialHomeomorph.symm (q.1, ‖v‖⁻¹ • v) = ⟨q.1, ‖v‖⁻¹ • w⟩ := by
    rw [← e.mk_symm hqb.1, hvdef, ← map_smul, ← Trivialization.coe_symmₗ (R := ℝ) _ hqb.1,
      Trivialization.symmₗ_linearMapAt _ hqb.1]
  have hlin : T (⟨q.1, ‖v‖⁻¹ • w⟩, q.2) = ‖v‖⁻¹ • T (⟨q.1, w⟩, q.2) := by
    show (c q.1)⁻¹ • (∑ z ∈ t, weightedTransport z.1 (f z.1 z.2) (⟨q.1, ‖v‖⁻¹ • w⟩, q.2)) =
      ‖v‖⁻¹ • (c q.1)⁻¹ • ∑ z ∈ t, weightedTransport z.1 (f z.1 z.2) (⟨q.1, w⟩, q.2)
    rw [smul_comm ‖v‖⁻¹, Finset.smul_sum (r := ‖v‖⁻¹)]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    by_cases hb : q.1 ∈ (trivializationAt V E z.1).baseSet
    · simp only [weightedTransport, (Trivialization.linear ℝ _ hb).map_smul, map_smul]
      exact smul_comm _ _ _
    · simp only [weightedTransport,
        image_eq_zero_of_notMem_tsupport (fun h => hb (hfs z.1 z.2 h))]
      simp
  show e.linearMapAt ℝ q.2 (T (e.toOpenPartialHomeomorph.symm (q.1, ‖v‖⁻¹ • v), q.2)) = 0
  rw [hw', hlin, hTw, smul_zero, map_zero]

end Canon
