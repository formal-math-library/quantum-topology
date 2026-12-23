import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Leading parts of sequences of power series

For a sequence of power series `F m` in `h` the leading part is the series whose coefficient of
`h ^ d` is the limit of that of `F m` divided by `m ^ d`: the series seen at `h = t / m` as `m`
grows. It is compatible with sums and products, a constant sequence has its value at `0` as
leading part, and `(1 + hK) ^ (k m)` has the exponential series of `k K 0`.
A series is majorized by a real one if the norms of its coefficients are bounded by it.
-/

noncomputable section

open PowerSeries Filter Finset
open scoped Topology Nat

namespace Canon.LoopOperator

variable {B : Type*} [NormedRing B]

/-- The coefficient of `h ^ d` of a power of `1 + hK`. -/
theorem coeff_one_add_X_mul_pow {R : Type*} [Semiring R] (K : R⟦X⟧) (N d : ℕ) :
    coeff d ((1 + X * K) ^ N) = ∑ l ∈ range (d + 1), N.choose l • coeff (d - l) (K ^ l) := by
  rw [add_comm (1 : R⟦X⟧), (Commute.one_right (X * K)).add_pow' N]
  rw [map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset (s₁ := range (min d N + 1)) (s₂ := range (N + 1))]
  · rw [← Finset.sum_subset (s₁ := range (min d N + 1)) (s₂ := range (d + 1))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      rw [map_nsmul, one_pow, mul_one, (commute_X K).symm.mul_pow,
        show coeff d (X ^ l * K ^ l) = coeff (d - l) (K ^ l) by
          conv_lhs => rw [← Nat.sub_add_cancel (show l ≤ d by omega), coeff_X_pow_mul]]
    · exact range_subset_range.2 (by omega)
    · intro l hl h
      rw [mem_range] at hl h
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  · exact range_subset_range.2 (by omega)
  · intro l hl h
    rw [mem_range] at hl h
    rw [map_nsmul, one_pow, mul_one, (commute_X K).symm.mul_pow, coeff_X_pow_mul',
      if_neg (by omega), smul_zero]

/-- A series is majorized by a real one. -/
def Majorized (F : B⟦X⟧) (g : ℝ⟦X⟧) : Prop :=
  ∀ d, ‖coeff d F‖ ≤ coeff d g

namespace Majorized

variable {F G : B⟦X⟧} {f g : ℝ⟦X⟧}

/-- The majorant has non-negative coefficients. -/
theorem nonneg (h : Majorized F f) (d : ℕ) : 0 ≤ coeff d f :=
  (norm_nonneg _).trans (h d)

/-- A larger series majorizes too. -/
theorem mono (h : Majorized F f) (hfg : ∀ d, coeff d f ≤ coeff d g) : Majorized F g :=
  fun d => (h d).trans (hfg d)

/-- A sum is majorized by the sum. -/
theorem add (h : Majorized F f) (h' : Majorized G g) : Majorized (F + G) (f + g) := fun d => by
  simpa using norm_add_le_of_le (h d) (h' d)

/-- A difference is majorized by the sum. -/
theorem sub (h : Majorized F f) (h' : Majorized G g) : Majorized (F - G) (f + g) := fun d => by
  simpa using norm_sub_le_of_le (h d) (h' d)

/-- Zero is majorized by zero. -/
theorem zero : Majorized (0 : B⟦X⟧) 0 := fun d => by simp

/-- A product is majorized by the product. -/
theorem mul (h : Majorized F f) (h' : Majorized G g) : Majorized (F * G) (f * g) := fun d => by
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul (h _) (h' _) (norm_nonneg _) (h.nonneg _))

/-- One is majorized by one. -/
theorem one (hB : ‖(1 : B)‖ ≤ 1) : Majorized (1 : B⟦X⟧) 1 := fun d => by
  rw [coeff_one, coeff_one]
  split
  · exact hB
  · simp

/-- The product of a list is majorized by a power. -/
theorem list_prod (hB : ‖(1 : B)‖ ≤ 1) :
    ∀ {l : List B⟦X⟧}, (∀ F ∈ l, Majorized F g) → Majorized l.prod (g ^ l.length)
  | [], _ => by simpa using one hB
  | F :: l, h => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (h F (by simp)).mul (list_prod hB fun G hG => h G (by simp [hG]))

end Majorized

/-- The powers of a real series with constant term one grow polynomially in each degree. -/
theorem coeff_pow_le (K : ℝ⟦X⟧) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |coeff d ((1 + X * K) ^ N)| ≤ C * ((N : ℝ) + 1) ^ d := by
  refine ⟨∑ l ∈ range (d + 1), |coeff (d - l) (K ^ l)|, sum_nonneg fun _ _ => abs_nonneg _,
    fun N => ?_⟩
  rw [coeff_one_add_X_mul_pow, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [nsmul_eq_mul, abs_mul, Nat.abs_cast, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc (N.choose l : ℝ) ≤ (N : ℝ) ^ l := by exact_mod_cast Nat.choose_le_pow N l
    _ ≤ ((N : ℝ) + 1) ^ l := by gcongr; linarith
    _ ≤ ((N : ℝ) + 1) ^ d := by
      refine pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) ?_
      rw [mem_range] at hl
      omega

variable [NormedAlgebra ℝ B]

/-- The series `G` is the leading part of the sequence `F`. -/
def HasTop (F : ℕ → B⟦X⟧) (G : B⟦X⟧) : Prop :=
  ∀ d, Tendsto (fun m : ℕ => ((m : ℝ) ^ d)⁻¹ • coeff d (F m)) atTop (𝓝 (coeff d G))

namespace HasTop

variable {F F' : ℕ → B⟦X⟧} {G G' : B⟦X⟧}

/-- The leading part depends on the sequence only eventually. -/
theorem congr' (h : HasTop F G) (e : ∀ᶠ m in atTop, F m = F' m) : HasTop F' G := fun d =>
  (h d).congr' (e.mono fun m hm => by rw [hm])

/-- The leading part of a sum is the sum. -/
theorem add (h : HasTop F G) (h' : HasTop F' G') :
    HasTop (fun m => F m + F' m) (G + G') := fun d => by
  simpa [smul_add] using (h d).add (h' d)

/-- The zero sequence has leading part zero. -/
theorem zero : HasTop (fun _ => (0 : B⟦X⟧)) 0 := fun d => by
  simp only [map_zero, smul_zero]; exact tendsto_const_nhds

/-- The leading part of a finite sum is the sum. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → B⟦X⟧} {G : ι → B⟦X⟧}
    (h : ∀ i ∈ s, HasTop (F i) (G i)) :
    HasTop (fun m => ∑ i ∈ s, F i m) (∑ i ∈ s, G i) := fun d => by
  simpa [Finset.smul_sum] using tendsto_finsetSum s fun i hi => h i hi d

/-- The leading part of a product is the product. -/
theorem mul (h : HasTop F G) (h' : HasTop F' G') :
    HasTop (fun m => F m * F' m) (G * G') := fun d => by
  simp only [coeff_mul, Finset.smul_sum]
  refine tendsto_finsetSum _ fun p hp => ((h p.1).mul (h' p.2)).congr fun m => ?_
  rw [← mem_antidiagonal.1 hp, pow_add, mul_inv, smul_mul_smul_comm]

/-- A constant sequence has its value at zero as leading part. -/
theorem const (K : B⟦X⟧) : HasTop (fun _ => K) (C (constantCoeff K)) := fun d => by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [coeff_C, if_neg hd.ne']
    have := ((tendsto_pow_atTop (α := ℝ) hd.ne').comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using this.smul_const (coeff d K)

/-- The product of a list has the product of the leading parts as leading part. -/
theorem list_prod {ι : Type*} {F : ι → ℕ → B⟦X⟧} {G : ι → B⟦X⟧} :
    ∀ {l : List ι}, (∀ i ∈ l, HasTop (F i) (G i)) →
      HasTop (fun m => (l.map fun i => F i m).prod) (l.map G).prod
  | [], _ => by simpa using const (1 : B⟦X⟧)
  | i :: l, h => by
    simpa using (h i (by simp)).mul (list_prod fun j hj => h j (by simp [hj]))

/-- A sequence that agrees with one of known leading part up to lower order has the same one. -/
theorem of_bound (h : HasTop F G)
    (hd : ∀ d, 0 < d → ∃ C : ℝ, ∀ᶠ m in atTop,
      ‖coeff d (F' m) - coeff d (F m)‖ ≤ C * (m : ℝ) ^ (d - 1))
    (h0 : ∀ᶠ m in atTop, coeff 0 (F' m) = coeff 0 (F m)) : HasTop F' G := fun d => by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact (h 0).congr' (h0.mono fun m hm => by simp only [hm])
  · obtain ⟨C, hC⟩ := hd d hd0
    have hlim : Tendsto (fun m : ℕ => C * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have hdiff : Tendsto (fun m : ℕ => ((m : ℝ) ^ d)⁻¹ • (coeff d (F' m) - coeff d (F m)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hC, eventually_gt_atTop 0] with m hm hm0
      have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
      rw [norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hm0']
      refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd0
      rw [show Nat.succ 0 = 1 from rfl, Nat.add_sub_cancel_left, pow_add, pow_one]
      field_simp
    simpa [smul_sub] using hdiff.add (h d)

/-- A continuous linear map carries leading parts to leading parts. -/
theorem map {B' : Type*} [NormedRing B'] [NormedAlgebra ℝ B'] (L : B →L[ℝ] B') (h : HasTop F G) :
    HasTop (fun m => mk fun d => L (coeff d (F m))) (mk fun d => L (coeff d G)) := fun d => by
  simpa [Function.comp_def] using (L.continuous.tendsto _).comp (h d)

/-- The product of a finite family has the product of the leading parts as leading part. -/
theorem finset_prod {B' : Type*} [NormedCommRing B'] [NormedAlgebra ℝ B'] {ι : Type*}
    (s : Finset ι) {F : ι → ℕ → B'⟦X⟧} {G : ι → B'⟦X⟧} (h : ∀ i ∈ s, HasTop (F i) (G i)) :
    HasTop (fun m => ∏ i ∈ s, F i m) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1 : B'⟦X⟧)
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

end HasTop

/-- The exponential series of an element. -/
def expSeries (x : B) : B⟦X⟧ := mk fun d => ((d ! : ℝ))⁻¹ • x ^ d

/-- The binomial coefficient of `k m` over `l`, divided by `m ^ l`, tends to `k ^ l / l!`. -/
theorem tendsto_choose_mul_div_pow (k l : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ l)⁻¹ * ((k * m).choose l : ℝ)) atTop
      (𝓝 ((l ! : ℝ)⁻¹ * (k : ℝ) ^ l)) := by
  have h : Tendsto (fun m : ℕ => (l ! : ℝ)⁻¹ * ∏ i ∈ range l, ((k : ℝ) - i * (m : ℝ)⁻¹)) atTop
      (𝓝 ((l ! : ℝ)⁻¹ * ∏ i ∈ range l, ((k : ℝ) - (i : ℝ) * 0))) :=
    (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _)).const_mul _
  simp only [mul_zero, sub_zero, prod_const, card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range,
    show ((m : ℝ) ^ l)⁻¹ = ∏ _i ∈ range l, (m : ℝ)⁻¹ by simp, div_eq_mul_inv,
    ← mul_assoc, ← prod_mul_distrib, mul_comm (∏ _ ∈ range l, _)]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  push_cast
  field_simp

/-- The powers `(1 + hK) ^ (k m)` have the exponential of `k K 0` as leading part. -/
theorem HasTop.one_add_X_mul_pow (K : B⟦X⟧) (k : ℕ) :
    HasTop (fun m => (1 + X * K) ^ (k * m)) (expSeries ((k : ℝ) • constantCoeff K)) := fun d => by
  simp only [coeff_one_add_X_mul_pow, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [expSeries, coeff_mk, _root_.smul_pow, smul_smul]
  have hterm : ∀ l ∈ range (d + 1), Tendsto
      (fun m : ℕ => (((m : ℝ) ^ d)⁻¹ * ((k * m).choose l : ℝ)) • coeff (d - l) (K ^ l)) atTop
      (𝓝 (if l = d then ((d ! : ℝ)⁻¹ * (k : ℝ) ^ d) • constantCoeff K ^ d else 0)) := by
    intro l hl
    rw [mem_range] at hl
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hl) with rfl | hlt
    · rw [if_pos rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]
      exact (tendsto_choose_mul_div_pow k l).smul_const _
    · rw [if_neg hlt.ne]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hlt
      have h0 : Tendsto (fun m : ℕ => ((m : ℝ)⁻¹) ^ (e + 1) *
          (((m : ℝ) ^ l)⁻¹ * ((k * m).choose l : ℝ))) atTop (𝓝 0) := by
        simpa using (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (e + 1)).mul
          (tendsto_choose_mul_div_pow k l))
      have h1 := h0.smul_const (coeff (l + 1 + e - l) (K ^ l))
      rw [zero_smul] at h1
      refine h1.congr fun m => ?_
      rw [inv_pow, ← mul_assoc, ← mul_inv, ← pow_add, show e + 1 + l = l + 1 + e by ring]
  simpa using tendsto_finsetSum _ hterm

end Canon.LoopOperator
