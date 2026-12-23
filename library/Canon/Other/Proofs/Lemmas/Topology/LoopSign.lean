import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeros
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The parity of the winding of a loop in the circle

A loop of period one in the circle winds an even or an odd number of times. The sign of this
parity is invariant under homotopy and is `(-1)` to the number of preimages of any regular value.
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Canon

open Classical in
/-- The sign of the winding number of a loop of period one in the circle. -/
def loopSign (g : ℝ → Circle) : ℤˣ :=
  if ∃ k : ℤ, Even k ∧ HasLogShift (fun t => (g t : ℂ)) k then 1 else -1

variable {g : ℝ → Circle} {θ : ℝ → ℝ}

/-- A loop of period one has a continuous angle, which grows by a multiple of `2π` in each
period. -/
theorem exists_angle (hc : Continuous g) (hp : Function.Periodic g 1) :
    ∃ θ : ℝ → ℝ, ∃ k : ℤ, Continuous θ ∧ (∀ t, Circle.exp (θ t) = g t) ∧
      ∀ t, θ (t + 1) = θ t + k * (2 * π) := by
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift hc
  have hd : ∀ t : ℝ, ∃ n : ℤ, θ (t + 1) - θ t = n * (2 * π) := fun t => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (θ (t + 1)) = Circle.exp (θ t) by rw [hl, hl, hp t])
    exact ⟨n, by linarith⟩
  obtain ⟨k, hk⟩ := hd 0
  refine ⟨θ, k, hθ, hl, fun t => ?_⟩
  have := eq_of_forall_mem_two_pi_multiples (by fun_prop) hd t 0
  linarith

theorem hasLogShift_of_angle (hθ : Continuous θ) (hl : ∀ t, Circle.exp (θ t) = g t) {k : ℤ}
    (hk : ∀ t, θ (t + 1) = θ t + k * (2 * π)) : HasLogShift (fun t => (g t : ℂ)) k :=
  ⟨fun t => (θ t : ℂ) * Complex.I, by fun_prop, fun t => by rw [← Circle.coe_exp, hl],
    fun t => by simp only [hk t]; push_cast; ring⟩

theorem loopSign_eq_negOnePow {k : ℤ} (h : HasLogShift (fun t => (g t : ℂ)) k) :
    loopSign g = k.negOnePow := by
  rcases Int.even_or_odd k with hk | hk
  · rw [loopSign, if_pos ⟨k, hk, h⟩, Int.negOnePow_even k hk]
  · rw [loopSign, Int.negOnePow_odd k hk, if_neg fun ⟨l, hl, hs⟩ =>
      Int.not_even_iff_odd.2 hk (h.unique hs ▸ hl)]

theorem loopSign_eq_of_homotopy {G : ℝ × ℝ → Circle} (hG : Continuous G)
    (hp : ∀ s, Function.Periodic (fun t => G (s, t)) 1) (a b : ℝ) :
    loopSign (fun t => G (a, t)) = loopSign (fun t => G (b, t)) := by
  obtain ⟨θ, k, hθ, hl, hk⟩ := exists_angle (hG.comp (by fun_prop : Continuous fun t => (a, t)))
    (hp a)
  have ha := hasLogShift_of_angle hθ hl hk
  have hb := hasLogShift_of_homotopy (F := fun s t => (G (s, t) : ℂ)) (by fun_prop)
    (fun s t => congrArg Subtype.val (hp s t)) (fun s t => Circle.coe_ne_zero _) ha b
  exact (loopSign_eq_negOnePow ha).trans (loopSign_eq_negOnePow hb).symm

theorem loopSign_comp_neg (hc : Continuous g) (hp : Function.Periodic g 1) :
    loopSign (fun t => g (-t)) = loopSign g := by
  obtain ⟨θ, k, hθ, hl, hk⟩ := exists_angle hc hp
  have h := hasLogShift_of_angle hθ hl hk
  rw [loopSign_eq_negOnePow h,
    loopSign_eq_negOnePow (g := fun t => g (-t)) (k := -k) h.comp_neg, Int.negOnePow_neg]

/-- Where a loop in the circle is differentiable, so is its angle. -/
theorem exists_hasDerivAt_angle (hθ : Continuous θ) (hl : ∀ t, Circle.exp (θ t) = g t) {t : ℝ}
    (hd : DifferentiableAt ℝ (fun s => (g s : ℂ)) t) :
    ∃ d : ℝ, HasDerivAt θ d t ∧ deriv (fun s => (g s : ℂ)) t = g t * (d * Complex.I) := by
  have he : ∀ s, (g s : ℂ) / g t = Complex.exp (((θ s - θ t : ℝ) : ℂ) * Complex.I) := fun s => by
    rw [← hl s, ← hl t, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_sub]
    push_cast
    rw [sub_mul]
  have hslit : (g t : ℂ) / g t ∈ Complex.slitPlane := by simp
  have hlog := (hd.hasDerivAt.div_const (g t : ℂ)).clog_real hslit
  have hnear : ∀ᶠ s in 𝓝 t, θ s - θ t ∈ Ioo (-π) π :=
    (hθ.sub continuous_const).continuousAt.eventually_mem
      (Ioo_mem_nhds (by simp [pi_pos]) (by simp [pi_pos]))
  have heq : (fun s => θ t + (Complex.log ((g s : ℂ) / g t)).im) =ᶠ[𝓝 t] θ := by
    filter_upwards [hnear] with s hs
    rw [he, Complex.log_exp (by simpa using hs.1) (by simpa using hs.2.le)]
    simp
  obtain ⟨d, hθd⟩ : ∃ d, HasDerivAt θ d t :=
    ⟨_, (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog).const_add (θ t))).congr_of_eventuallyEq
      heq.symm⟩
  refine ⟨d, hθd, ?_⟩
  have hg : (fun s => (g s : ℂ)) = fun s => Complex.exp ((θ s : ℂ) * Complex.I) :=
    funext fun s => by rw [← hl s, Circle.coe_exp]
  rw [hg]
  exact (((hθd.ofReal_comp.mul_const Complex.I)).cexp).deriv.trans (by rw [← hl t, Circle.coe_exp])

/-- The sign of the winding is `(-1)` to the number of preimages of a regular value in a period. -/
theorem loopSign_eq_neg_one_pow_ncard (hd : Differentiable ℝ fun t => (g t : ℂ))
    (hp : Function.Periodic g 1) {c : Circle} {a : ℝ} (ha : g a ≠ c)
    (hreg : ∀ t, g t = c → deriv (fun s => (g s : ℂ)) t ≠ 0) :
    {t ∈ Ioo a (a + 1) | g t = c}.Finite ∧
      loopSign g = (-1) ^ {t ∈ Ioo a (a + 1) | g t = c}.ncard := by
  have hc : Continuous g := Topology.IsInducing.subtypeVal.continuous_iff.2 hd.continuous
  obtain ⟨θ, k, hθ, hl, hk⟩ := exists_angle hc hp
  obtain ⟨α, rfl⟩ : ∃ α, Circle.exp α = c := ⟨Complex.arg c, Circle.exp_arg c⟩
  let f : ℝ → ℝ := fun t => Real.sin ((θ t - α) / 2)
  have hzero : ∀ t, f t = 0 ↔ g t = Circle.exp α := fun t => by
    rw [← hl, Circle.exp_eq_exp, Real.sin_eq_zero_iff]
    exact exists_congr fun n => by constructor <;> intro h <;> linarith
  have hset : {t ∈ Ioo a (a + 1) | g t = Circle.exp α} = {t ∈ Ioo a (a + 1) | f t = 0} := by
    simp only [hzero]
  have hsimple : ∀ t ∈ Icc a (a + 1), f t = 0 → deriv f t ≠ 0 := by
    intro t _ ht
    obtain ⟨d, hdt, hderiv⟩ := exists_hasDerivAt_angle hθ hl (hd t)
    have hd0 : d ≠ 0 := fun h => hreg t ((hzero t).1 ht) (by rw [hderiv, h]; simp)
    have hf : HasDerivAt f _ t := ((hdt.sub_const α).div_const 2).sin
    rw [hf.deriv]
    refine mul_ne_zero (fun hcos => ?_) (div_ne_zero hd0 two_ne_zero)
    have hsc := Real.sin_sq_add_cos_sq ((θ t - α) / 2)
    rw [hcos, show Real.sin ((θ t - α) / 2) = 0 from ht] at hsc
    norm_num at hsc
  have hfa : f a ≠ 0 := fun h => ha ((hzero a).1 h)
  have hfb : f (a + 1) = (-1 : ℝ) ^ k * f a := by
    simp only [f]
    rw [hk a, ← Real.sin_add_int_mul_pi]
    ring_nf
  have hfc : Continuous f := Real.continuous_sin.comp ((hθ.sub continuous_const).div_const 2)
  have hiff := even_ncard_zeros_iff (lt_add_one a) hfc.continuousOn hfa
    (by rw [hfb]; exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hfa) hsimple
  rw [hset]
  refine ⟨(finite_zeros_of_deriv_ne_zero hfc.continuousOn hsimple).subset fun t ht =>
    ⟨Ioo_subset_Icc_self ht.1, ht.2⟩, ?_⟩
  rw [loopSign_eq_negOnePow (hasLogShift_of_angle hθ hl hk)]
  have hpos : 0 < f a * f (a + 1) ↔ Even k := by
    rw [hfb]
    rcases Int.even_or_odd k with he | ho
    · rw [he.neg_one_zpow, one_mul]
      exact iff_of_true (mul_self_pos.2 hfa) he
    · rw [ho.neg_one_zpow]
      exact iff_of_false (by nlinarith [mul_self_pos.2 hfa]) (Int.not_even_iff_odd.2 ho)
  rcases Int.even_or_odd k with he | ho
  · rw [Int.negOnePow_even k he, (hiff.2 (hpos.2 he)).neg_one_pow]
  · rw [Int.negOnePow_odd k ho, (Nat.not_even_iff_odd.1 fun h =>
      Int.not_even_iff_odd.2 ho (hpos.1 (hiff.1 h))).neg_one_pow]

/-- Finitely many differentiable loops have a common regular value in every non-empty open subset
of the circle. -/
theorem exists_common_regular_value_mem {ι : Type*} [Finite ι] (g : ι → ℝ → Circle)
    (hd : ∀ i, Differentiable ℝ fun t => (g i t : ℂ)) (hp : ∀ i, Function.Periodic (g i) 1)
    {S : Set Circle} (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ c : Circle, c ∈ S ∧ ∀ i t, g i t = c → deriv (fun s => (g i s : ℂ)) t ≠ 0 := by
  have hc : ∀ i, Continuous (g i) := fun i =>
    Topology.IsInducing.subtypeVal.continuous_iff.2 (hd i).continuous
  choose θ k hθ hl hk using fun i => exists_angle (hc i) (hp i)
  let crit : ι → Set ℝ := fun i => {t | deriv (fun s => (g i s : ℂ)) t = 0}
  have hnull : ∀ i, volume (θ i '' crit i) = 0 := fun i => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => ?_) (fun _ _ => by simp [ContinuousLinearMap.det])
    obtain ⟨d, hdt, hderiv⟩ := exists_hasDerivAt_angle (hθ i) (hl i) (hd i t)
    have hd0 : d = 0 := by
      have h0 : (g i t : ℂ) * (d * Complex.I) = 0 := hderiv.symm.trans ht
      simpa using h0
    subst hd0
    simpa using hdt.hasFDerivAt.hasFDerivWithinAt
  let bad : Set ℝ :=
    ⋃ (i : ι) (n : ℤ), (fun x => x + (n : ℝ) * (2 * π)) '' (θ i '' crit i)
  have hbad : volume bad = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun n => ?_
    rw [Set.image_add_right, measure_preimage_add_right]
    exact hnull i
  obtain ⟨α, hαS, hα⟩ : ∃ α, Circle.exp α ∈ S ∧ α ∉ bad := by
    by_contra hall
    push Not at hall
    obtain ⟨c₀, hc₀⟩ := hne
    refine ((hS.preimage Circle.exp.continuous).measure_pos volume
      ⟨Complex.arg c₀, by simpa [Circle.exp_arg] using hc₀⟩).ne' ?_
    exact measure_mono_null (fun x hx => hall x hx) hbad
  refine ⟨Circle.exp α, hαS, fun i t ht h0 => ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hl i t).trans ht).symm
  exact hα (mem_iUnion₂.2 ⟨i, n, θ i t, ⟨t, h0, rfl⟩, hn.symm⟩)

/-- Finitely many differentiable loops have a common regular value different from one. -/
theorem exists_common_regular_value {ι : Type*} [Finite ι] (g : ι → ℝ → Circle)
    (hd : ∀ i, Differentiable ℝ fun t => (g i t : ℂ)) (hp : ∀ i, Function.Periodic (g i) 1) :
    ∃ c : Circle, c ≠ 1 ∧ ∀ i t, g i t = c → deriv (fun s => (g i s : ℂ)) t ≠ 0 :=
  exists_common_regular_value_mem g hd hp isOpen_ne
    ⟨Circle.exp π, show Circle.exp π ≠ 1 from fun h => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
      have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      have := (Int.cast_inj (α := ℝ)).1 ((Int.cast_one).trans h2)
      omega⟩

end Canon

end
