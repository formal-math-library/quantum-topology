import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reparametrising the circle

An increasing smooth function of the angle which is a translation near both ends of a turn
descends to an orientation-preserving diffeomorphism of the circle, and an increasing map of an
interval of parameters can be made into a translation by such a function.

## Main results

* `exists_circle_reparam`: the diffeomorphism of the circle given by such a function;
* `exists_unit_speed_primitive`: a positive change of angle giving unit speed on given intervals.
-/

open Set Filter Function Real MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- The exponential is a local diffeomorphism from the line to the circle. -/
theorem isLocalDiffeomorph_circleExp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp :=
  isLocalDiffeomorph_of_bijective_mfderiv contMDiff_circleExp fun t =>
    (isOrientationPreserving_circleExp t).bijective

/-- The angle is smooth away from `-1`. -/
theorem contMDiffAt_circleArg {z : Circle} (hz : Complex.arg z ≠ π) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => Complex.arg w) z := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (-π) π, Circle.exp t = z :=
    ⟨_, ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne hz⟩, Circle.exp_arg z⟩
  refine (isLocalDiffeomorph_circleExp t).contMDiffAt_comp_iff_o.1 ?_
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact Circle.arg_exp hs.1 hs.2.le

/-- An increasing function of the angle which is the identity near the start of a turn and a
translation near its end gives an orientation-preserving diffeomorphism of the circle. -/
theorem exists_circle_reparam {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hpos : ∀ t, 0 < deriv G t)
    {ε T : ℝ} (hε : 0 < ε) (hε' : ε < π) (hlow : ∀ t ≤ -π + ε, G t = t)
    (hhigh : ∀ t, π - ε ≤ t → G t = t + T) :
    0 < 2 * π + T ∧ ∃ Γ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation Γ ∧
      ∀ t ∈ Icc (-π) π, Γ (Circle.exp t) = Circle.exp (2 * π / (2 * π + T) * G t) := by
  have hmono : StrictMono G := strictMono_of_deriv_pos hpos
  have hl : G (-π) = -π := hlow _ (by linarith)
  have hh : G π = π + T := hhigh _ (by linarith)
  have hL : 0 < 2 * π + T := by
    have := hmono (show (-π : ℝ) < π by linarith [pi_pos]); linarith
  refine ⟨hL, ?_⟩
  set l := 2 * π / (2 * π + T) with hl_def
  have hlpos : 0 < l := by positivity
  have hlT : l * (2 * π + T) = 2 * π := div_mul_cancel₀ _ hL.ne'
  set g : ℝ → Circle := fun t => Circle.exp (l * G t)
  set Φ : Circle → Circle := fun z => g (Complex.arg z)
  have hkey : ∀ t ∈ Ioo (-π - ε) (π + ε), Φ (Circle.exp t) = g t := by
    intro t ht
    rcases le_or_gt t (-π) with h | h
    · have ha : Complex.arg (Circle.exp t) = t + 2 * π := by
        rw [show Circle.exp t = Circle.exp (t + 2 * π) from Circle.exp_eq_exp.2
          ⟨-1, by push_cast; ring⟩]
        exact Circle.arg_exp (by linarith [ht.1]) (by linarith)
      simp only [Φ, g, ha]
      rw [hhigh _ (by linarith [ht.1]), hlow t (by linarith), Circle.exp_eq_exp]
      exact ⟨1, by linear_combination hlT⟩
    rcases le_or_gt t π with h' | h'
    · simp only [Φ]; rw [Circle.arg_exp h h']
    · have ha : Complex.arg (Circle.exp t) = t - 2 * π := by
        rw [show Circle.exp t = Circle.exp (t - 2 * π) from Circle.exp_eq_exp.2
          ⟨1, by push_cast; ring⟩]
        exact Circle.arg_exp (by linarith) (by linarith [ht.2])
      simp only [Φ, g, ha]
      rw [hlow _ (by linarith [ht.2]), hhigh t (by linarith), Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; linear_combination -hlT⟩
  have hlin : ∀ t, HasDerivAt (fun s => l * G s) (l * deriv G t) t := fun t =>
    ((hG.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul l
  have hinner : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s => l * G s :=
    (contDiff_const.mul hG).contMDiff
  have hgor : IsOrientationPreserving ManifoldOrientation.real circleOrientation g :=
    isOrientationPreserving_circleExp.comp
      (fun t => preservesOrientationAt_line_of_deriv_pos
        (by rw [(hlin t).deriv]; exact mul_pos hlpos (hpos t)))
      (contMDiff_circleExp.mdifferentiable one_ne_zero)
      (hinner.mdifferentiable (by simp))
  have hgd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ g := contMDiff_circleExp.comp hinner
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g :=
    isLocalDiffeomorph_of_bijective_mfderiv hgd fun t => (hgor t).bijective
  have hcov : ∀ z, ∃ t ∈ Ioo (-π - ε) (π + ε), Circle.exp t = z := fun z =>
    ⟨_, ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ)], by linarith [Complex.arg_le_pi (z : ℂ)]⟩,
      Circle.exp_arg z⟩
  have hev : ∀ t ∈ Ioo (-π - ε) (π + ε), Φ ∘ Circle.exp =ᶠ[𝓝 t] g := fun t ht =>
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) hkey
  have hΦl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ Φ := fun z => by
    obtain ⟨t, ht, rfl⟩ := hcov z
    exact (isLocalDiffeomorph_circleExp t).of_comp_right
      ((hgl t).congr_of_eventuallyEq (hev t ht))
  have hbij : Bijective Φ := by
    refine ⟨fun z w h => ?_, fun x => ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have hb : ∀ v : Circle, l * G (Complex.arg v) ∈ Ioc (l * -π) (l * (π + T)) := fun v =>
        ⟨mul_lt_mul_of_pos_left (hl ▸ hmono (Complex.neg_pi_lt_arg _)) hlpos,
          mul_le_mul_of_nonneg_left (hh ▸ hmono.monotone (Complex.arg_le_pi _)) hlpos.le⟩
      have hz := hb z
      have hw := hb w
      have hm1 : (m : ℝ) < 1 := by
        by_contra! h1
        nlinarith [hz.1, hz.2, hw.1, hw.2, pi_pos]
      have hm2 : (-1 : ℝ) < m := by
        by_contra! h1
        nlinarith [hz.1, hz.2, hw.1, hw.2, pi_pos]
      have hm0 : m = 0 := by
        have h1 : m < 1 := by exact_mod_cast hm1
        have h2 : -1 < m := by exact_mod_cast hm2
        omega
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
      exact Circle.injective_arg (hmono.injective (mul_left_cancel₀ hlpos.ne' hm))
    · obtain ⟨r, hr⟩ := Circle.exp_surjective x
      set y := toIcoMod two_pi_pos (l * -π) r with hy
      have hy' := toIcoMod_mem_Ico two_pi_pos (l * -π) r
      rw [← hy] at hy'
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (show (-π : ℝ) ≤ π by linarith [pi_pos])
        hG.continuous.continuousOn (show y / l ∈ Icc (G (-π)) (G π) by
          rw [hl, hh]
          refine ⟨(le_div_iff₀ hlpos).2 (by linarith [hy'.1]), (div_le_iff₀ hlpos).2 ?_⟩
          nlinarith [hy'.2])
      refine ⟨Circle.exp t, (hkey t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_⟩
      simp only [g, hGt, mul_div_cancel₀ _ hlpos.ne']
      rw [← hr, Circle.exp_eq_exp]
      refine ⟨-toIcoDiv two_pi_pos (l * -π) r, ?_⟩
      have := self_sub_toIcoDiv_zsmul two_pi_pos (l * -π) r
      rw [zsmul_eq_mul] at this
      rw [hy, ← this]; push_cast; ring
  refine ⟨hΦl.diffeomorphOfBijective hbij, fun z => ?_, fun t ht =>
    hkey t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨t, ht, rfl⟩ := hcov z
  refine (isOrientationPreserving_circleExp t).of_comp_right ?_
  have hcomp : differential 𝓘(ℝ, ℝ) (𝓡 1) g t =
      (differential (𝓡 1) (𝓡 1) Φ (Circle.exp t)).comp
        (differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
    (hev t ht).mfderiv_eq.symm.trans
      (mfderiv_comp t ((hΦl _).mdifferentiableAt (by simp))
        (contMDiff_circleExp.mdifferentiableAt one_ne_zero))
  have h := hgor t
  rw [hcomp] at h
  show PreservesOrientation _ _ (circleOrientation.orient (Φ (Circle.exp t)))
  rw [hkey t ht]
  exact h

/-- Finitely many separated intervals of angle, each carrying an increasing inverse parameter
`w i`, have a common smooth change of angle with positive derivative which has the speed of each
`w i` on its inner interval and unit speed outside all outer intervals. -/
theorem exists_unit_speed_primitive {ι : Type*} [Fintype ι] (p q p' q' : ι → ℝ)
    (w : ι → ℝ → ℝ) (hpq : ∀ i, p' i < p i ∧ p i ≤ q i ∧ q i < q' i)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) (Ioo (p' i) (q' i)))
    (hw' : ∀ i, ∀ t ∈ Ioo (p' i) (q' i), 0 < deriv (w i) t)
    (hdisj : Pairwise fun i j => Disjoint (Icc (p' i) (q' i)) (Icc (p' j) (q' j)))
    (hmem : ∀ i, -π < p' i ∧ q' i < π) :
    ∃ (F : ℝ → ℝ) (T : ℝ), ContDiff ℝ ∞ F ∧ (∀ t, -1 < deriv F t) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ t ≤ -π + ε, F t = 0) ∧ ∀ t, π - ε ≤ t → F t = T) ∧
      ∀ i, ∃ C, ∀ t ∈ Icc (p i) (q i), t + F t = w i t + C := by
  classical
  have hB : ∀ i, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (p i) (q i), β t = 1) ∧ tsupport β ⊆ Ioo (p' i) (q' i) := by
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := hpq i
    set a := (p i + p' i) / 2
    set a' := (q i + q' i) / 2
    refine ⟨fun t => smoothTransition ((t - a) / (p i - a)) *
        smoothTransition ((a' - t) / (a' - q i)), ?_, fun t => ?_, fun t ht => ?_, ?_⟩
    · exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    · exact ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
        mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
          (smoothTransition.le_one _)⟩
    · show _ * _ = (1 : ℝ)
      rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
      · rw [le_div_iff₀ (by simp only [a']; linarith)]; linarith [ht.2]
      · rw [le_div_iff₀ (by simp only [a]; linarith)]; linarith [ht.1]
    · refine (closure_minimal (t := Icc a a') (fun t ht => ?_) isClosed_Icc).trans
        (Icc_subset_Ioo (by simp only [a]; linarith) (by simp only [a']; linarith))
      simp only [mem_support, ne_eq, mul_eq_zero, not_or] at ht
      constructor
      · by_contra! hlt
        exact ht.1 (smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith) (by simp only [a]; linarith)))
      · by_contra! hlt
        exact ht.2 (smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith) (by simp only [a']; linarith)))
  choose β hβ hβ01 hβ1 hβs using hB
  set s : ι → ℝ → ℝ := fun i t => β i t * (deriv (w i) t - 1)
  set h : ℝ → ℝ := fun t => ∑ i, s i t
  have hs0 : ∀ i t, t ∉ Ioo (p' i) (q' i) → s i t = 0 := fun i t ht => by
    simp [s, image_eq_zero_of_notMem_tsupport fun h => ht (hβs i h)]
  have hsd : ∀ i, ContDiff ℝ ∞ (s i) := fun i => by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t ∈ tsupport (β i)
    · have hn := isOpen_Ioo.mem_nhds (hβs i ht)
      exact (hβ i).contDiffAt.mul
        ((((hw i).deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt hn).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ht] with x hx
      simp [s, image_eq_zero_of_notMem_tsupport hx]
  have hh : ContDiff ℝ ∞ h := ContDiff.sum fun i _ => hsd i
  have hone : ∀ i, ∀ t ∈ Icc (p' i) (q' i), h t = s i t := fun i t ht =>
    Finset.sum_eq_single i (fun j _ hji => hs0 j t fun hj =>
      disjoint_left.1 (hdisj hji) (Ioo_subset_Icc_self hj) ht) (by simp)
  have hgt : ∀ t, -1 < h t := fun t => by
    by_cases ht : ∃ i, t ∈ Ioo (p' i) (q' i)
    · obtain ⟨i, hi⟩ := ht
      rw [hone i t (Ioo_subset_Icc_self hi)]
      have h₁ := hw' i t hi
      have h₂ := hβ01 i t
      rcases eq_or_lt_of_le h₂.2 with h₃ | h₃
      · simp [s, h₃, h₁]
      · simp only [s]; nlinarith [mul_nonneg h₂.1 h₁.le]
    · push Not at ht
      simp [h, fun i => hs0 i t (ht i)]
  set F : ℝ → ℝ := fun t => ∫ u in (-π)..t, h u
  have hFd : ∀ t, HasDerivAt F (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2
    ⟨fun t => (hFd t).differentiableAt, by
      rwa [show deriv F = h from funext fun t => (hFd t).deriv]⟩
  refine ⟨F, F π, hF, fun t => (hFd t).deriv.symm ▸ hgt t, ?_, fun i => ?_⟩
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, -π + ε < p' i ∧ q' i < π - ε :=
      eventually_all.2 fun i => nhdsWithin_le_nhds (by
        have h1 : ContinuousAt (fun ε : ℝ => -π + ε) 0 := by fun_prop
        have h2 : ContinuousAt (fun ε : ℝ => π - ε) 0 := by fun_prop
        filter_upwards [h1.eventually_lt continuousAt_const (by simpa using (hmem i).1),
          continuousAt_const.eventually_lt h2 (by simpa using (hmem i).2)] with ε a b
        exact ⟨a, b⟩)
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        intervalIntegral.integral_zero
      refine Finset.sum_eq_zero fun i _ => hs0 i u fun hi => ?_
      have : u ≤ -π + ε := hu.2.trans (max_le (by linarith) ht)
      linarith [(hε i).1, hi.1]
    · rw [← sub_eq_zero]
      show F t - F π = 0
      rw [intervalIntegral.integral_interval_sub_left (hh.continuous.intervalIntegrable _ _)
        (hh.continuous.intervalIntegrable _ _)]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        intervalIntegral.integral_zero
      refine Finset.sum_eq_zero fun i _ => hs0 i u fun hi => ?_
      have : π - ε ≤ u := (le_min (by linarith) ht).trans hu.1
      linarith [(hε i).2, hi.2]
  · refine ⟨p i + F (p i) - w i (p i), fun t ht => ?_⟩
    have hsub : Icc (p i) (q i) ⊆ Ioo (p' i) (q' i) :=
      Icc_subset_Ioo (hpq i).1 (hpq i).2.2
    have hd : ∀ x ∈ Icc (p i) (q i), HasDerivAt (fun x => x + F x - w i x) 0 x := fun x hx => by
      have hwd := (((hw i).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub hx))).hasDerivAt
      have := ((hasDerivAt_id x).add (hFd x)).sub hwd
      rw [hone i x (Ioo_subset_Icc_self (hsub hx))] at this
      refine (this.congr_deriv (by simp [s, hβ1 i x hx])).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun y => rfl
    have := constant_of_has_deriv_right_zero
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) t ht
    linarith

end Canon.TQFT
