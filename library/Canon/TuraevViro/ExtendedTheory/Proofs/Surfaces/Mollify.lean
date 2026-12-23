/-
Smoothing a reparametrisation of the interval away from one side.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.UnitInterval

/-!
# Smoothing a reparametrisation

A reparametrisation `h` of the unit interval is the member at height `0` of a continuous family
of reparametrisations which is of class `C¹`, with positive derivative, at every other height,
and which moves only points whose distances from the two ends are large compared with the height:
the averages of `h`, extended by the identity, over intervals of radius `r`, pressed together
towards the middle of the unit interval and faded out as `r` grows.

## Main definitions

* `TuraevViro.Surfaces.IsNarrow`: these families.

## Main results

* `TuraevViro.Surfaces.exists_narrow`: **every reparametrisation is the member at height `0` of
  such a family.**
-/

open Function Set MeasureTheory
open scoped unitInterval

noncomputable section

namespace TuraevViro.Surfaces

/-- An increasing homeomorphism of the unit interval extended by the identity. -/
theorem exists_extension {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMonoOn h I) (h0 : h 0 = 0)
    (h1 : h 1 = 1) :
    ∃ H : ℝ → ℝ, Continuous H ∧ StrictMono H ∧ EqOn H h I ∧ ∀ x ∉ Ioo (0 : ℝ) 1, H x = x := by
  refine ⟨fun x => h (projIcc 0 1 zero_le_one x) + (x - projIcc (0 : ℝ) 1 zero_le_one x),
    (hc.comp (continuous_subtype_val.comp continuous_projIcc)).add
      (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc)), fun x y hxy => ?_,
    fun x hx => by simp [projIcc_of_mem zero_le_one hx], fun x hx => ?_⟩
  · simp only [coe_projIcc]
    have key : ∀ z : ℝ, max 0 (min 1 z) ∈ I := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rcases lt_or_ge (max 0 (min 1 x)) (max 0 (min 1 y)) with hlt | hge
    · have hg := hm (key x) (key y) hlt
      have : x - max 0 (min 1 x) ≤ y - max 0 (min 1 y) := by
        rcases le_total 1 x with a | a <;> rcases le_total 1 y with b | b <;>
          rcases le_total 0 x with c | c <;> rcases le_total 0 y with d | d <;>
          simp [*] <;> linarith
      linarith
    · have he : max 0 (min 1 x) = max 0 (min 1 y) :=
        le_antisymm (max_le_max le_rfl (min_le_min le_rfl hxy.le)) hge
      rw [he]
      linarith
  · rcases le_or_gt x 0 with h | h
    · simp [projIcc_of_le_left zero_le_one h, h0]
    · simp [projIcc_of_right_le zero_le_one (not_lt.1 fun h' => hx ⟨h, h'⟩), h1]

/-- The mean of `H` over the interval of radius `r` around `s`. -/
def mollify (H : ℝ → ℝ) (r s : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, H (s + (2 * u - 1) * r)

variable {H : ℝ → ℝ}

theorem continuous_mollify (hH : Continuous H) : Continuous (uncurry (mollify H)) := by
  have hc' : Continuous (uncurry fun (q : ℝ × ℝ) (u : ℝ) => H (q.2 + (2 * u - 1) * q.1)) := by
    simp only [uncurry_def]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc' 0 1

theorem strictMono_mollify (hH : Continuous H) (hm : StrictMono H) (r : ℝ) :
    StrictMono (mollify H r) := fun s t hst => by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop) (by fun_prop) (fun u _ => hm.monotone (by linarith))
    ⟨0, by simp, hm (by linarith)⟩

theorem mollify_zero (H : ℝ → ℝ) (s : ℝ) : mollify H 0 s = H s := by simp [mollify]

theorem mollify_add_period (hH : Continuous H) {c d : ℝ} (h : ∀ t, H (t + c) = H t + d) (r s : ℝ) :
    mollify H r (s + c) = mollify H r s + d := by
  have e : ∀ u, H (s + c + (2 * u - 1) * r) = H (s + (2 * u - 1) * r) + d := fun u => by
    rw [← h]; ring_nf
  simp only [mollify, e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u => H (s + (2 * u - 1) * r))
    |>.intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- Off radius `0` the mean is of class `C¹`, with positive derivative in the centre. -/
theorem mollify_regular (hH : Continuous H) (hm : StrictMono H) {r s : ℝ} (hr : 0 < r) :
    ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry (mollify H)) (r, s) ∧
      HasDerivAt (mollify H r) D s := by
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, H t
  have hP : ∀ x, HasDerivAt P (H x) x := fun x => hH.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hP1 : ContDiff ℝ 1 P := contDiff_one_iff_deriv.2 ⟨fun x => (hP x).differentiableAt, by
    rwa [funext fun x => (hP x).deriv]⟩
  have hGP : ∀ r s, r ≠ 0 → mollify H r s = (P (s + r) - P (s - r)) / (2 * r) := fun r s hr => by
    have e : ∀ u, s + (2 * u - 1) * r = (2 * r) * u + (s - r) := fun u => by ring
    simp only [mollify, e]
    rw [intervalIntegral.integral_comp_mul_add H (by positivity : (2 * r) ≠ 0),
      intervalIntegral.integral_interval_sub_left (hH.intervalIntegrable _ _)
        (hH.intervalIntegrable _ _), smul_eq_mul, div_eq_inv_mul]
    simp only [mul_zero, zero_add, mul_one, show 2 * r + (s - r) = s + r by ring]
  refine ⟨(H (s + r) - H (s - r)) / (2 * r),
    div_pos (sub_pos.2 (hm (by linarith))) (by linarith), ?_, ?_⟩
  · have hev : uncurry (mollify H) =ᶠ[nhds (r, s)]
        fun q => (P (q.2 + q.1) - P (q.2 - q.1)) / (2 * q.1) := by
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hr.ne')] with q hq
        using hGP _ _ hq
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ((hP1.comp (contDiff_snd.add contDiff_fst)).contDiffAt.sub
      (hP1.comp (contDiff_snd.sub contDiff_fst)).contDiffAt).div
        (contDiffAt_const.mul contDiffAt_fst) (by simp [hr.ne'])
  · rw [show mollify H r = fun x => (P (x + r) - P (x - r)) / (2 * r) from
      funext fun x => hGP r x hr.ne']
    exact (((hP _).comp_add_const s r).sub ((hP _).comp_sub_const s r)).div_const _

/-- The mean over an interval on which the function is the identity. -/
theorem mollify_eq_self {r s : ℝ} (hr : 0 ≤ r) (h : ∀ x, s - r ≤ x → x ≤ s + r → H x = x) :
    mollify H r s = s := by
  have e : EqOn (fun u : ℝ => H (s + (2 * u - 1) * r)) (fun u => (s - r) + (2 * r) * u)
      (uIcc (0 : ℝ) 1) := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    exact (h _ (by nlinarith [hu.1]) (by nlinarith [hu.2])).trans (by ring)
  rw [mollify, intervalIntegral.integral_congr e, intervalIntegral.integral_add (by simp)
    ((by fun_prop : Continuous fun u : ℝ => 2 * r * u).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp
  ring

/-- A family of reparametrisations of the unit interval, one for every height: it is regular off
height `0`, and it moves only the points whose distances from the two ends are large compared with
the height. -/
structure IsNarrow (F : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (uncurry F)
  map_zero : ∀ r, F r 0 = 0
  map_one : ∀ r, F r 1 = 1
  strictMono : ∀ r, StrictMono (F r)
  regular : ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry F) (r, s) ∧
    HasDerivAt (F r) D s
  narrow : ∀ r s, 0 ≤ r → F r s ≠ s → r < (1 - r) * s ∧ r < (1 - r) * (1 - s)

/-- **Every reparametrisation is the member at height `0` of a narrow family.** -/
theorem exists_narrow {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMonoOn h I) (h0 : h 0 = 0)
    (h1 : h 1 = 1) : ∃ F, IsNarrow F ∧ EqOn (F 0) h I := by
  obtain ⟨H, hHc, hHm, hHe, hHo⟩ := exists_extension hc hm h0 h1
  let χ : ℝ → ℝ := fun r => Real.smoothTransition (1 - 6 * r)
  let A : ℝ → ℝ → ℝ := fun r s => 1 / 2 + (1 + 8 * r) * (s - 1 / 2)
  let G : ℝ → ℝ → ℝ := fun r s => s + χ r * ((mollify H r (A r s) - A r s) / (1 + 8 * r))
  have hμ : ∀ r : ℝ, 0 ≤ r → 0 < 1 + 8 * r := fun r hr => by linarith
  have hχ : ∀ r, χ r ∈ I := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hG : ∀ r s, 0 ≤ r → A r s ≤ -r ∨ 1 + r ≤ A r s → G r s = s := fun r s hr ho => by
    have : mollify H r (A r s) = A r s := mollify_eq_self hr fun x hx hx' => hHo x fun hI => by
      rcases ho with ho | ho
      · linarith [hI.1]
      · linarith [hI.2]
    simp only [G, this, sub_self, zero_div, mul_zero, add_zero]
  have hmono : ∀ r, 0 ≤ r → StrictMono (G r) := fun r hr s t hst => by
    have hA : A r t - A r s = (1 + 8 * r) * (t - s) := by simp only [A]; ring
    have hM := strictMono_mollify hHc hHm r
      (show A r s < A r t by nlinarith [mul_pos (hμ r hr) (sub_pos.2 hst)])
    have key : G r t - G r s = (1 - χ r) * (t - s) +
        χ r * ((mollify H r (A r t) - mollify H r (A r s)) / (1 + 8 * r)) := by
      have hne := (hμ r hr).ne'
      simp only [G]
      field_simp
      linear_combination (-χ r) * hA
    have hpos : 0 < (mollify H r (A r t) - mollify H r (A r s)) / (1 + 8 * r) :=
      div_pos (sub_pos.2 hM) (hμ r hr)
    have hts := sub_pos.2 hst
    rcases (hχ r).1.eq_or_lt with h | h
    · rw [← h] at key; linarith
    · have := mul_pos h hpos
      have := mul_nonneg (sub_nonneg.2 (hχ r).2) hts.le
      linarith
  refine ⟨fun r => G (max r 0), ⟨?_, fun r => ?_, fun r => ?_, fun r => hmono _ (le_max_right _ _),
    fun r s hr => ?_, fun r s hr hne => ?_⟩, fun s hs => ?_⟩
  · have hM := continuous_mollify hHc
    have h8 : Continuous fun q : ℝ × ℝ => 1 + 8 * max q.1 0 := by fun_prop
    have hA : Continuous fun q : ℝ × ℝ => A (max q.1 0) q.2 := by simp only [A]; fun_prop
    have h9 : Continuous fun q : ℝ × ℝ => χ (max q.1 0) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    exact continuous_snd.add (h9.mul (((hM.comp ((continuous_fst.max continuous_const).prodMk
      hA)).sub hA).div h8 fun q => (hμ _ (le_max_right _ _)).ne'))
  · refine hG _ _ (le_max_right _ _) (Or.inl ?_)
    simp only [A]
    linarith [le_max_right r 0]
  · refine hG _ _ (le_max_right _ _) (Or.inr ?_)
    simp only [A]
    linarith [le_max_right r 0]
  · obtain ⟨D, hD, hC, hd⟩ := mollify_regular hHc hHm (s := A r s) hr
    have hne := (hμ r hr.le).ne'
    refine ⟨1 + χ r * ((D * (1 + 8 * r) - (1 + 8 * r)) / (1 + 8 * r)), ?_, ?_, ?_⟩
    · rw [← sub_one_mul, mul_div_cancel_right₀ _ hne]
      rcases (hχ r).1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [(hχ r).2, mul_pos h hD]
    · have hev : uncurry (fun r => G (max r 0)) =ᶠ[nhds (r, s)] uncurry G := by
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hr)] with q hq
        simp only [uncurry, max_eq_left hq.le]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hA : ContDiff ℝ 1 fun q : ℝ × ℝ => A q.1 q.2 := by simp only [A]; fun_prop
      have h9 : ContDiff ℝ 1 fun q : ℝ × ℝ => χ q.1 :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact contDiffAt_snd.add (h9.contDiffAt.mul (((hC.comp (r, s)
        (f := fun q : ℝ × ℝ => (q.1, A q.1 q.2)) (contDiffAt_fst.prodMk hA.contDiffAt)).sub
        hA.contDiffAt).div (by fun_prop) hne))
    · rw [max_eq_left hr.le]
      have hA : HasDerivAt (A r) (1 + 8 * r) s := by
        exact ((((hasDerivAt_id s).sub_const (1 / 2)).const_mul (1 + 8 * r)).const_add
          (1 / 2)).congr_deriv (mul_one _)
      exact (hasDerivAt_id s).add ((((hd.comp s hA).sub hA).div_const _).const_mul _)
  · rw [max_eq_left hr] at hne
    have h6 : r < 1 / 6 := by
      by_contra hle
      refine hne ?_
      have : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [G, this, zero_mul, add_zero]
    have hA : -r < A r s ∧ A r s < 1 + r := by
      by_contra ho
      rw [not_and_or, not_lt, not_lt] at ho
      exact hne (hG r s hr ho)
    simp only [A] at hA
    have hp := hμ r hr
    constructor <;> refine lt_of_mul_lt_mul_left ?_ hp.le <;> nlinarith
  · have hχ0 : χ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [max_self, G, hχ0, mollify_zero, A]
    rw [← hHe hs]
    ring_nf

end TuraevViro.Surfaces
