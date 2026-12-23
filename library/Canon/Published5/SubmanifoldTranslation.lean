import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Translation of closed submanifolds

The translates `M + v` of the closed submanifolds `M` of a real vector space `V` depend
continuously on the pair of the vector and the submanifold.
-/

open Set Filter Topology HigherBord
open scoped ContDiff NNReal

namespace Published5

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- A local equation of a set, moved by a vector, is a local equation of the moved set. -/
theorem isLocalEquation_shift {M : Set V} {v x : V} {c : ℕ} {F : V → Fin c → ℝ}
    (hF : IsLocalEquation M (x - v) F) :
    IsLocalEquation ((· - v) ⁻¹' M) x fun y => F (y - v) := by
  obtain ⟨h1, h2, U, hU, hxU, h⟩ := hF
  refine ⟨h1.comp (contDiff_id.sub contDiff_const), ?_, (· - v) ⁻¹' U,
    hU.preimage (continuous_sub_right v), hxU, ?_⟩
  · rw [fderiv_comp_sub]
    exact h2
  · rw [← preimage_inter, h]
    rfl

/-- The translate `M + v` of a closed submanifold `M`. -/
def shift (v : V) (M : ClosedSubmanifold (univ : Set V) d) :
    ClosedSubmanifold (univ : Set V) d :=
  ⟨(· - v) ⁻¹' M.1, subset_univ _, by
    rw [inter_univ]
    have hM : IsClosed M.1 := closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)
    exact (hM.preimage (continuous_sub_right v)).closure_subset,
    fun x hx => by
      obtain ⟨c, F, hc, hF⟩ := M.2.2.2 _ hx
      exact ⟨c, _, hc, isLocalEquation_shift hF⟩⟩

/-- The tangent spaces of a translate. -/
theorem tangentSpace_shift [CompleteSpace V] {M : Set V} (hM : IsSubmanifold d M) {v x : V}
    (hx : x - v ∈ M) : tangentSpace ((· - v) ⁻¹' M) x = tangentSpace M (x - v) := by
  obtain ⟨c, F, -, hF⟩ := hM _ hx
  rw [tangentSpace_eq_ker (isLocalEquation_shift hF) hx, tangentSpace_eq_ker hF hx,
    fderiv_comp_sub]

/-- All derivatives up to a given order of a smooth function with compact support are bounded by
one constant. -/
theorem exists_norm_iteratedFDeriv_le {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ C := by
  choose C hC using fun i : ℕ =>
    (hχ.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  have h0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  exact ⟨∑ i ∈ Finset.range (k + 1), C i, Finset.sum_nonneg fun i _ => h0 i, fun i hi z =>
    (hC i z).trans
      (Finset.single_le_sum (f := C) (fun j _ => h0 j) (Finset.mem_range.2 (by omega)))⟩

/-- The derivatives of positive order of the identity are bounded by `1`. -/
theorem norm_iteratedFDeriv_succ_id_le (p : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ (p + 1) (id : V → V) y‖ ≤ 1 := by
  have h : fderiv ℝ (id : V → V) = fun _ => ContinuousLinearMap.id ℝ V :=
    funext fun _ => fderiv_id
  rw [← norm_iteratedFDeriv_fderiv, h]
  cases p with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ p =>
    rw [iteratedFDeriv_succ_const]
    simp

section Shift

variable {χ : V → ℝ} {C : ℝ} {w : V}

/-- A smooth function with derivative bounded by `C`, times a vector `w` with `C ‖w‖ ≤ 1/2`,
changes by at most half of the distance of two points. -/
theorem norm_smul_sub_smul_le (hχ : ContDiff ℝ ∞ χ) (hC : ∀ z, ‖fderiv ℝ χ z‖ ≤ C)
    (hw : C * ‖w‖ ≤ 1 / 2) (a b : V) : ‖χ a • w - χ b • w‖ ≤ 1 / 2 * ‖a - b‖ := by
  have h : ‖χ a - χ b‖ ≤ C * ‖a - b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hχ.differentiable (by simp) z) (fun z _ => hC z) (mem_univ _) (mem_univ _)
  rw [← sub_smul, norm_smul]
  calc ‖χ a - χ b‖ * ‖w‖ ≤ C * ‖a - b‖ * ‖w‖ := by gcongr
    _ = C * ‖w‖ * ‖a - b‖ := by ring
    _ ≤ _ := by gcongr

/-- The map that moves each point `z` by `χ(z) w` is an embedding for a small vector `w`. -/
theorem isEmbedding_add_smul (hχ : ContDiff ℝ ∞ χ) (hC : ∀ z, ‖fderiv ℝ χ z‖ ≤ C)
    (hw : C * ‖w‖ ≤ 1 / 2) : IsEmbedding fun z => z + χ z • w := by
  refine (AntilipschitzWith.of_le_mul_dist (K := 2) fun a b => ?_).isEmbedding
    (continuous_id.add (hχ.continuous.smul continuous_const))
  have h1 := norm_smul_sub_smul_le hχ hC hw a b
  have h2 : ‖a - b‖ ≤ ‖(a + χ a • w) - (b + χ b • w)‖ + ‖χ a • w - χ b • w‖ := by
    calc ‖a - b‖ = ‖((a + χ a • w) - (b + χ b • w)) - (χ a • w - χ b • w)‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  linarith

/-- The derivative of the map that moves each point `z` by `χ(z) w` is injective for a small
vector `w`. -/
theorem eq_zero_of_fderiv_add_smul (hχ : ContDiff ℝ ∞ χ) (hC : ∀ z, ‖fderiv ℝ χ z‖ ≤ C)
    (hw : C * ‖w‖ ≤ 1 / 2) {z u : V} (hu : fderiv ℝ (fun z => z + χ z • w) z u = 0) : u = 0 := by
  have hd : HasFDerivAt (fun z => z + χ z • w)
      (ContinuousLinearMap.id ℝ V + (fderiv ℝ χ z).smulRight w) z :=
    (hasFDerivAt_id z).add ((hχ.differentiable (by simp) z).hasFDerivAt.smul_const w)
  rw [hd.fderiv] at hu
  have h1 : u = -(fderiv ℝ χ z u • w) := eq_neg_of_add_eq_zero_left hu
  have h2 : ‖u‖ ≤ 1 / 2 * ‖u‖ := by
    calc ‖u‖ = ‖fderiv ℝ χ z u • w‖ := by conv_lhs => rw [h1, norm_neg]
      _ = ‖fderiv ℝ χ z u‖ * ‖w‖ := norm_smul _ _
      _ ≤ C * ‖u‖ * ‖w‖ := by
        gcongr
        exact (fderiv ℝ χ z).le_of_opNorm_le (hC z) u
      _ = C * ‖w‖ * ‖u‖ := by ring
      _ ≤ _ := by gcongr
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg u])

end Shift

variable [FiniteDimensional ℝ V]

/-- For vectors `v` near `v₀` the translates `N + v` of the submanifolds `N` near `M` lie in a given
basic neighbourhood of `M + v₀`. -/
theorem exists_shift_mem_basicNhd (v₀ : V) (M : ClosedSubmanifold (univ : Set V) d)
    {K : Set V} (hK : IsCompact K) (k : ℕ) {ε : (shift v₀ M).1 → ℝ} (hεc : Continuous ε)
    (hε : ∀ x, 0 < ε x) :
    ∃ (K' : Set V) (ε' : M.1 → ℝ), IsCompact K' ∧ Continuous ε' ∧ (∀ x, 0 < ε' x) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ N ∈ M.basicNhd K' k ε', shift v N ∈ (shift v₀ M).basicNhd K k ε := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le hχ χ.hasCompactSupport (k + 1)
  have hC1 : ∀ z, ‖fderiv ℝ χ z‖ ≤ C := fun z => by
    rw [← norm_iteratedFDeriv_one]
    exact hC 1 (by omega) z
  let ι : M.1 → (shift v₀ M).1 := fun x => ⟨x + v₀, by
    change (x : V) + v₀ - v₀ ∈ M.1
    rw [add_sub_cancel_right]
    exact x.2⟩
  have hι : Continuous ι := (continuous_subtype_val.add continuous_const).subtype_mk _
  let π : (shift v₀ M).1 → M.1 := fun y => ⟨y - v₀, y.2⟩
  have hπ : Continuous π := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hιπ : Function.LeftInverse ι π := fun y => Subtype.ext (sub_add_cancel _ _)
  have hcl : IsClosed (shift v₀ M).1 :=
    closure_subset_iff_isClosed.1 (by simpa using (shift v₀ M).2.2.1)
  obtain ⟨m, hm, hmS⟩ := (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : V) (R + 3))).exists_forall_le' hεc.continuousOn fun y _ => hε y
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = k.factorial * C * 2 ^ k := ⟨_, rfl⟩
  have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ v in 𝓝 v₀, a * ‖v - v₀‖ < b := fun a b hb =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hb)
  refine ⟨Metric.closedBall 0 (R + ‖v₀‖ + 1), fun x => min 1 (ε (ι x) / 2),
    isCompact_closedBall _ _, continuous_const.min ((hεc.comp hι).div_const 2),
    fun x => lt_min one_pos (half_pos (hε _)), ?_⟩
  filter_upwards [hlim 1 1 one_pos, hlim C (1 / 2) (by norm_num), hlim D (m / 2) (half_pos hm)]
    with v h1 h2 h3 N hN
  obtain ⟨j, ⟨hje, -, hji⟩, hjn, hNj⟩ := hN
  rw [one_mul] at h1
  set w : V := v - v₀ with hw
  let ψ : V → V := fun z => z + χ z • w
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.add (hχ.smul contDiff_const)
  refine ⟨fun y => ψ (j (π y) + v₀), ⟨?_, subset_univ _, fun y => ?_⟩, fun y => ?_, ?_⟩
  · exact (isEmbedding_add_smul hχ hC1 h2.le).comp ((Homeomorph.addRight v₀).isEmbedding.comp
      (hje.comp (IsEmbedding.of_leftInverse hιπ hι hπ)))
  · obtain ⟨g, hg, hgj, hgi⟩ := hji (π y)
    refine ⟨fun z => ψ (g (z - v₀) + v₀), hψ.comp ((hg.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const), (hπ.tendsto y).eventually hgj |>.mono fun z hz =>
        congrArg (fun a => ψ (a + v₀)) hz, fun u hu hdu =>
      hgi u ((tangentSpace_shift M.2.2.2 y.2).le hu)
        (eq_zero_of_fderiv_add_smul hχ hC1 h2.le (z := g (y - v₀) + v₀) ?_)⟩
    have hd : HasFDerivAt (fun z => g (z - v₀) + v₀) (fderiv ℝ g (y - v₀)) (y : V) :=
      ((hasFDerivAt_comp_sub v₀).2 (hg.differentiable (by simp) _).hasFDerivAt).add_const v₀
    exact (DFunLike.congr_fun ((hψ.differentiable (by simp) _).hasFDerivAt.comp (y : V) hd).fderiv
      u).symm.trans hdu
  · obtain ⟨g, hg, hgj, hgb⟩ := hjn (π y)
    have hg' : ContDiff ℝ ∞ fun z => g (z - v₀) := hg.comp (contDiff_id.sub contDiff_const)
    refine ⟨fun z => g (z - v₀) + χ (z + g (z - v₀)) • w,
      hg'.add ((hχ.comp (contDiff_id.add hg')).smul contDiff_const),
      (hπ.tendsto y).eventually hgj |>.mono fun z hz => ?_, fun i hi => ?_⟩
    · have hz : g (z - v₀) = j (π z) - (z - v₀) := hz
      have hz' : z + (j (π z) - (z - v₀)) = j (π z) + v₀ := by abel
      change g (z - v₀) + χ (z + g (z - v₀)) • w = j (π z) + v₀ + χ (j (π z) + v₀) • w - z
      rw [hz, hz']
      abel
    · have hgi : ‖iteratedFDeriv ℝ i (fun z => g (z - v₀)) y‖ < min 1 (ε y / 2) := by
        rw [iteratedFDeriv_comp_sub]
        have h : ‖iteratedFDeriv ℝ i g (π y)‖ < min 1 (ε (ι (π y)) / 2) := hgb i hi
        rwa [hιπ y] at h
      let f : V → V := fun z => z + g (z - v₀)
      have hf : ContDiff ℝ ∞ f := contDiff_id.add hg'
      have hχf : ContDiff ℝ ∞ fun z => χ (f z) • w := (hχ.comp hf).smul contDiff_const
      by_cases hy : ‖(y : V)‖ ≤ R + 3
      · have hfi : ∀ p, 1 ≤ p → p ≤ i → ‖iteratedFDeriv ℝ p f y‖ ≤ 2 ^ p := fun p hp hpi => by
          change ‖iteratedFDeriv ℝ p (id + fun z : V => g (z - v₀)) (y : V)‖ ≤ 2 ^ p
          rw [iteratedFDeriv_add_apply contDiff_id.contDiffAt
            (hg'.contDiffAt.of_le (mod_cast le_top))]
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
          have hgp : ‖iteratedFDeriv ℝ (p + 1) (fun z => g (z - v₀)) y‖ ≤ 1 := by
            rw [iteratedFDeriv_comp_sub]
            exact ((hgb _ (hpi.trans hi)).trans_le (min_le_left _ _)).le
          calc _ ≤ (1 : ℝ) + 1 := (norm_add_le _ _).trans
                (add_le_add (norm_iteratedFDeriv_succ_id_le p _) hgp)
            _ ≤ 2 ^ (p + 1) := by
              rw [one_add_one_eq_two]
              exact le_self_pow₀ one_le_two (by omega)
        have hχi : ‖iteratedFDeriv ℝ i (fun z => χ (f z) • w) y‖ ≤ D * ‖w‖ := by
          change ‖iteratedFDeriv ℝ i (ContinuousLinearMap.toSpanSingleton ℝ w ∘ (χ ∘ f)) y‖ ≤ _
          rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ (hχ.comp hf).contDiffAt
            (mod_cast le_top)]
          refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
          rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm]
          gcongr
          refine (norm_iteratedFDeriv_comp_le hχ hf (mod_cast le_top) _
            (fun p hp => hC p (by omega) _) hfi).trans ?_
          rw [hD]
          gcongr
          exact one_le_two
        change ‖iteratedFDeriv ℝ i ((fun z => g (z - v₀)) + fun z => χ (f z) • w) (y : V)‖ < ε y
        rw [iteratedFDeriv_add_apply (hg'.contDiffAt.of_le (mod_cast le_top))
          (hχf.contDiffAt.of_le (mod_cast le_top))]
        have hmy : m ≤ ε y := hmS y (mem_closedBall_zero_iff.2 hy)
        have := hgi.trans_le (min_le_right _ _)
        exact (norm_add_le _ _).trans_lt (by linarith)
      · have hg0 : ‖g (y - v₀)‖ < 1 := by
          rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
          exact (hgb 0 (Nat.zero_le _)).trans_le (min_le_left _ _)
        have hfy : R + 2 < ‖f y‖ := by
          have : ‖(y : V)‖ ≤ ‖f y‖ + ‖g (y - v₀)‖ := by
            calc ‖(y : V)‖ = ‖f y - g (y - v₀)‖ := by rw [add_sub_cancel_right]
              _ ≤ _ := norm_sub_le _ _
          linarith
        have hev : (fun z => g (z - v₀) + χ (f z) • w) =ᶠ[𝓝 (y : V)] fun z => g (z - v₀) := by
          filter_upwards [hf.continuous.norm.continuousAt.eventually (lt_mem_nhds hfy)] with z hz
          rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le), zero_smul, add_zero]
        rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
        exact hgi.trans_le ((min_le_right _ _).trans (half_le_self (hε y).le))
  · have hone : ∀ z, ‖z‖ ≤ R + 1 → χ z = 1 := fun z hz =>
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
    have hv : ‖v‖ ≤ ‖v₀‖ + 1 := by
      calc ‖v‖ = ‖v₀ + w‖ := by rw [hw, add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    ext z
    constructor
    · rintro ⟨hzN, hzK⟩
      have hz := mem_closedBall_zero_iff.1 (hKR hzK)
      have hzv : z - v ∈ range j ∩ Metric.closedBall 0 (R + ‖v₀‖ + 1) := by
        rw [← hNj]
        exact ⟨hzN, mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))⟩
      obtain ⟨⟨x, hx⟩, -⟩ := hzv
      refine ⟨⟨ι x, ?_⟩, hzK⟩
      have hπι : π (ι x) = x := Subtype.ext (add_sub_cancel_right _ _)
      have hzw : j x + v₀ = z - w := by rw [hx, hw]; abel
      change ψ (j (π (ι x)) + v₀) = z
      rw [hπι, hzw]
      change z - w + χ (z - w) • w = z
      rw [hone _ ((norm_sub_le _ _).trans (by linarith)), one_smul, sub_add_cancel]
    · rintro ⟨⟨y, rfl⟩, hzK⟩
      have hz : ‖ψ (j (π y) + v₀)‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hzK)
      have hχw : ‖χ (j (π y) + v₀) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      have ha : χ (j (π y) + v₀) = 1 := hone _ <| by
        calc ‖j (π y) + v₀‖ = ‖ψ (j (π y) + v₀) - χ (j (π y) + v₀) • w‖ := by
              rw [add_sub_cancel_right]
          _ ≤ R + 1 := (norm_sub_le _ _).trans (by linarith)
      have hψa : ψ (j (π y) + v₀) - v = j (π y) := by
        change j (π y) + v₀ + χ (j (π y) + v₀) • w - v = j (π y)
        rw [ha, one_smul, hw]
        abel
      refine ⟨?_, hzK⟩
      have hN' : j (π y) ∈ N.1 ∩ Metric.closedBall 0 (R + ‖v₀‖ + 1) := by
        rw [hNj]
        refine ⟨mem_range_self _, mem_closedBall_zero_iff.2 ?_⟩
        rw [← hψa]
        exact (norm_sub_le _ _).trans (by linarith)
      change ψ (j (π y) + v₀) - v ∈ N.1
      rw [hψa]
      exact hN'.1

omit [FiniteDimensional ℝ V] in
/-- Every basic neighbourhood of a submanifold contains it. -/
theorem self_mem_basicNhd {U : Set V} (M : ClosedSubmanifold U d) (K : Set V) (k : ℕ) {ε : M.1 → ℝ}
    (hε : ∀ x, 0 < ε x) : M ∈ M.basicNhd K k ε := by
  refine ⟨Subtype.val, ⟨IsEmbedding.subtypeVal, by simpa using M.2.1, fun x => ?_⟩, fun x => ?_,
    by simp⟩
  · exact ⟨id, contDiff_id, Eventually.of_forall fun _ => rfl, fun v _ hv => by simpa using hv⟩
  · refine ⟨0, contDiff_const, Eventually.of_forall fun y => by simp, fun i _ => ?_⟩
    simpa [iteratedFDeriv_fun_zero] using hε x

omit [FiniteDimensional ℝ V] in
/-- A map out of the product of a locally compact space and a space of closed submanifolds is
continuous when each open set that contains the image of a pair contains the images of a
neighbourhood of the point times a basic neighbourhood of the submanifold. -/
theorem continuous_of_forall_basicNhd {P Y : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] {U : Set V} {f : P × SubmanifoldSpace U d → Y}
    (h : ∀ (p : P) (M : ClosedSubmanifold U d) (s : Set Y), IsOpen s → f (p, M) ∈ s →
      ∃ (K : Set V) (k : ℕ) (ε : M.1 → ℝ), IsCompact K ∧ K ⊆ U ∧ Continuous ε ∧ (∀ x, 0 < ε x) ∧
        ∀ᶠ q in 𝓝 p, ∀ N ∈ M.basicNhd K k ε, f (q, N) ∈ s) : Continuous f := by
  refine continuous_def.2 fun s hs => isOpen_iff_mem_nhds.2 fun ⟨p₀, M₀⟩ h₀ => ?_
  obtain ⟨K₀, k₀, ε₀, -, -, -, hε₀, hev⟩ := h p₀ M₀ s hs h₀
  obtain ⟨C, hC, hCs, hCc⟩ := LocallyCompactSpace.local_compact_nhds p₀ _ hev
  have hW : IsOpen {M : SubmanifoldSpace U d | ∀ q ∈ C, f (q, M) ∈ s} := by
    intro M hM
    suffices ∃ (K : Set V) (k : ℕ) (ε : M.1 → ℝ), IsCompact K ∧ K ⊆ U ∧ Continuous ε ∧
        (∀ x, 0 < ε x) ∧ ∀ q ∈ C, ∀ N ∈ M.basicNhd K k ε, f (q, N) ∈ s by
      obtain ⟨K, k, ε, hK, hKU, hεc, hε, hN⟩ := this
      exact ⟨K, k, ε, hK, hKU, hεc, hε, fun N hNM q hq => hN q hq N hNM⟩
    refine hCc.induction_on (p := fun T => ∃ (K : Set V) (k : ℕ) (ε : M.1 → ℝ), IsCompact K ∧
      K ⊆ U ∧ Continuous ε ∧ (∀ x, 0 < ε x) ∧ ∀ q ∈ T, ∀ N ∈ M.basicNhd K k ε, f (q, N) ∈ s)
      ?_ ?_ ?_ fun q hq => ?_
    · exact ⟨∅, 0, fun _ => 1, isCompact_empty, empty_subset _, continuous_const,
        fun _ => one_pos, fun q hq => hq.elim⟩
    · rintro T T' hT ⟨K, k, ε, hK, hKU, hεc, hε, hN⟩
      exact ⟨K, k, ε, hK, hKU, hεc, hε, fun q hq => hN q (hT hq)⟩
    · rintro T T' ⟨K, k, ε, hK, hKU, hεc, hε, hN⟩ ⟨K', k', ε', hK', hKU', hεc', hε', hN'⟩
      refine ⟨K ∪ K', max k k', fun x => min (ε x) (ε' x), hK.union hK', union_subset hKU hKU',
        hεc.min hεc', fun x => lt_min (hε x) (hε' x), ?_⟩
      rintro q (hq | hq) N hNM
      · exact hN q hq N (ClosedSubmanifold.basicNhd_mono subset_union_left (le_max_left _ _)
          (fun x => min_le_left _ _) hNM)
      · exact hN' q hq N (ClosedSubmanifold.basicNhd_mono subset_union_right (le_max_right _ _)
          (fun x => min_le_right _ _) hNM)
    · obtain ⟨K, k, ε, hK, hKU, hεc, hε, hev⟩ := h q M s hs (hM q hq)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, K, k, ε, hK, hKU, hεc, hε, fun _ h => h⟩
  exact mem_of_superset (prod_mem_nhds hC (hW.mem_nhds fun q hq =>
    hCs hq M₀ (self_mem_basicNhd M₀ K₀ k₀ hε₀))) fun _ h => h.2 _ h.1

/-- The translate `M + v` depends continuously on the vector `v` and the submanifold `M`. -/
theorem continuous_shift : Continuous (Y := SubmanifoldSpace (univ : Set V) d)
    fun p : V × SubmanifoldSpace (univ : Set V) d => shift p.1 p.2 := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine continuous_of_forall_basicNhd fun v M s hs hM => ?_
  obtain ⟨K, k, ε, hK, -, hεc, hε, hsub⟩ := hs _ hM
  obtain ⟨K', ε', hK', hεc', hε', hev⟩ := exists_shift_mem_basicNhd v M hK k hεc hε
  exact ⟨K', k, ε', hK', subset_univ _, hεc', hε', hev.mono fun w hw N hN => hsub (hw N hN)⟩

omit [FiniteDimensional ℝ V] in
/-- A family of closed submanifolds that leaves each compact set tends to the empty submanifold. -/
theorem tendsto_of_forall_disjoint {P : Type*} {l : Filter P}
    {f : P → SubmanifoldSpace (univ : Set V) d} {M : ClosedSubmanifold (univ : Set V) d}
    (hM : M.1 = ∅) (h : ∀ K : Set V, IsCompact K → ∀ᶠ p in l, Disjoint (Subtype.val (f p)) K) :
    Tendsto f l (@nhds (SubmanifoldSpace (univ : Set V) d) _ M) := by
  refine tendsto_nhds.2 fun s hs hMs => ?_
  obtain ⟨K, k, ε, hK, -, -, -, hsub⟩ := hs M hMs
  have : IsEmpty M.1 := isEmpty_coe_sort.2 hM
  filter_upwards [h K hK] with p hp
  refine hsub ⟨isEmptyElim, ⟨?_, ?_, isEmptyElim⟩, isEmptyElim, ?_⟩
  · exact .of_subsingleton _
  · simp
  · rw [range_eq_empty, empty_inter, hp.inter_eq]

end Published5
