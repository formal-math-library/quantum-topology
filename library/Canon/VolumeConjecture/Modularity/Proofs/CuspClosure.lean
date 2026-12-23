import Canon.VolumeConjecture.Modularity.Proofs.CuspData

/-!
# Closure of expansions at the cusps

An expansion at the cusps passes to the conjugate function, with the conjugate rate, and to the
product with `exp (2 π i p x)` for an integer `p`, with the rate moved by `-2 π i p`.

## Main results

* `VolumeConjecture.ModularityAux.HasCuspExpansion.conj`
* `VolumeConjecture.ModularityAux.HasCuspExpansion.exp_mul`
-/

noncomputable section

open Complex Finset Filter Asymptotics Topology
open scoped Real ComplexConjugate

namespace VolumeConjecture.ModularityAux

/-- Two expansions in powers of `u → 0` multiply. -/
theorem isBigO_mul_sub_antidiagonal {α : Type*} {l : Filter α} {u f g : α → ℂ} {a b : ℕ → ℂ}
    (hu : Tendsto u l (𝓝 0))
    (hf : ∀ m, (fun x => f x - ∑ i ∈ range m, a i * u x ^ i) =O[l] fun x => u x ^ m)
    (hg : ∀ m, (fun x => g x - ∑ i ∈ range m, b i * u x ^ i) =O[l] fun x => u x ^ m) (m : ℕ) :
    (fun x => f x * g x - ∑ k ∈ range m, (∑ p ∈ antidiagonal k, a p.1 * b p.2) * u x ^ k) =O[l]
      fun x => u x ^ m := by
  set s := (range m ×ˢ range m).filter fun p : ℕ × ℕ => p.1 + p.2 < m with hs
  have hlow : ∀ x, ∑ k ∈ range m, (∑ p ∈ antidiagonal k, a p.1 * b p.2) * u x ^ k =
      ∑ p ∈ s, a p.1 * b p.2 * u x ^ (p.1 + p.2) := fun x => by
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_mul]
    refine sum_congr (ext fun p => ?_) fun p hp => ?_
    · simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
      have := mem_range.1 hk
      omega
    · rw [(mem_filter.1 hp).2]
  have hpow : ∀ {i j : ℕ}, i ≤ j → (fun x => u x ^ j) =O[l] fun x => u x ^ i := fun {i j} hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    simpa [pow_add, mul_comm] using
      ((hu.pow d).isBigO_one ℂ).mul (isBigO_refl (fun x => u x ^ i) l)
  have hhigh : (fun x => ∑ p ∈ (range m ×ˢ range m) \ s, a p.1 * b p.2 * u x ^ (p.1 + p.2))
      =O[l] fun x => u x ^ m := by
    refine IsBigO.fun_sum fun p hp => (hpow ?_).const_mul_left _
    simp only [hs, Finset.mem_sdiff, mem_filter, not_and, not_lt] at hp
    exact hp.2 hp.1
  have hgt : g =O[l] fun _ => (1 : ℂ) := by simpa using hg 0
  have ha : (fun x => ∑ i ∈ range m, a i * u x ^ i) =O[l] fun _ => (1 : ℂ) :=
    (tendsto_finsetSum _ fun i _ => (hu.pow i).const_mul (a i)).isBigO_one ℂ
  have h1 := (hf m).mul hgt
  have h2 := ha.mul (hg m)
  simp only [mul_one, one_mul] at h1 h2
  refine ((h1.add h2).add hhigh).congr_left fun x => ?_
  have hAB : (∑ i ∈ range m, a i * u x ^ i) * ∑ j ∈ range m, b j * u x ^ j =
      (∑ p ∈ (range m ×ˢ range m) \ s, a p.1 * b p.2 * u x ^ (p.1 + p.2)) +
        ∑ p ∈ s, a p.1 * b p.2 * u x ^ (p.1 + p.2) := by
    rw [sum_sdiff (filter_subset _ _), sum_mul_sum, sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [hlow]
  linear_combination -hAB

/-- The exponential series of `w u` at `u → 0`. -/
theorem isBigO_exp_mul_sub_sum {α : Type*} {l : Filter α} {u : α → ℂ} (hu : Tendsto u l (𝓝 0))
    (w : ℂ) (m : ℕ) :
    (fun x => exp (w * u x) - ∑ i ∈ range m, w ^ i / (i.factorial : ℂ) * u x ^ i) =O[l]
      fun x => u x ^ m := by
  have h : Tendsto (fun x => w * u x) l (𝓝 0) := by simpa using hu.const_mul w
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using ((continuous_exp.tendsto 0).comp h).isBigO_one ℂ
  have hx : ∀ᶠ x in l, ‖w * u x‖ ≤ 1 := by
    have := h.norm
    simp only [norm_zero] at this
    exact this.eventually_le_const zero_lt_one
  refine IsBigO.of_bound (‖w‖ ^ m * (m.succ * (m.factorial * m : ℝ)⁻¹)) ?_
  filter_upwards [hx] with x hx
  have := Complex.exp_bound hx hm
  calc ‖exp (w * u x) - ∑ i ∈ range m, w ^ i / (i.factorial : ℂ) * u x ^ i‖
      = ‖exp (w * u x) - ∑ i ∈ range m, (w * u x) ^ i / (i.factorial : ℂ)‖ := by
        congr 2
        exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    _ ≤ ‖w * u x‖ ^ m * (m.succ * (m.factorial * m : ℝ)⁻¹) := by simpa using this
    _ = _ := by rw [norm_mul, mul_pow, norm_pow]; ring

/-- The level of the progression `ρ + k` tends to infinity. -/
theorem tendsto_cuspLevel {c : ℕ} (hc : 0 < c) (e : ℤ) (ρ : ℚ) :
    Tendsto (fun k : ℕ => ((c * (ρ + k) + e : ℚ) : ℝ)) atTop atTop := by
  push_cast
  exact tendsto_atTop_add_const_right _ _ <| Tendsto.const_mul_atTop (Nat.cast_pos.2 hc) <|
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

/-- The form of the remainder of a cusp expansion as a power of `1/M`. -/
theorem isBigO_inv_pow_ofReal {α : Type*} {l : Filter α} {M : α → ℝ} {f : α → ℂ} {m : ℕ} :
    (f =O[l] fun x => ((M x) ^ m)⁻¹) ↔ f =O[l] fun x => (((M x : ℝ) : ℂ)⁻¹) ^ m := by
  rw [← isBigO_norm_right, ← isBigO_norm_right (g' := fun x => (((M x : ℝ) : ℂ)⁻¹) ^ m)]
  simp

variable {J : ℚ → ℂ} {r : ℂ}

/-- **The expansions of the conjugate function.** -/
theorem HasCuspExpansion.conj (h : HasCuspExpansion J r) :
    HasCuspExpansion (fun x => conj (J x)) (conj r) := fun a b e c hc hdet => by
  obtain ⟨κ, hκ, h⟩ := h a b e c hc hdet
  refine ⟨fun i => conj (κ i), by simpa using hκ, fun ρ m => ?_⟩
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun k => le_of_eq ?_)) (h ρ m)
  rw [one_mul, ← Complex.norm_conj (J _ / _ - _)]
  congr 1
  simp only [map_sub, map_div₀, map_mul, map_sum, map_pow, ← exp_conj, conj_ofReal, map_natCast]

/-- At a point of a progression the exponential factor of `γ x` is that of `ρ`, of the level and
of its inverse. -/
theorem exp_mul_cuspPoint (p : ℤ) {a b e : ℤ} {c : ℕ} (hc : 0 < c) (hdet : a * e - b * c = 1)
    (ρ : ℚ) (k : ℕ) {M : ℝ} (hM : ((c * (ρ + k) + e : ℚ) : ℝ) = M) (hM0 : M ≠ 0) :
    exp (2 * π * I * p * ((((a * (ρ + k) + b) / (c * (ρ + k) + e) : ℚ)) : ℂ)) =
      exp (2 * π * I * p * (a + e) / c) * exp (-(2 * π * I * p) / c * (M : ℂ)⁻¹) *
        exp (2 * π * I * p * ρ) * exp (-(2 * π * I * p) * M / c) := by
  have hMC : (M : ℂ) = c * ((ρ : ℂ) + k) + e := by rw [← hM]; push_cast; rfl
  have hM0' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM0
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hd : (a : ℂ) * e - b * c = 1 := by exact_mod_cast hdet
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨p * k, ?_⟩
  push_cast
  rw [← hMC]
  field_simp
  linear_combination (-(p : ℂ)) * hd + ((p : ℂ) * M - p * a) * hMC

/-- **The expansions of the product with `exp (2 π i p x)`.** -/
theorem HasCuspExpansion.exp_mul (h : HasCuspExpansion J r) (p : ℤ) :
    HasCuspExpansion (fun x => exp (2 * π * I * p * x) * J x) (r - 2 * π * I * p) := by
  intro a b e c hc hdet
  obtain ⟨κ, hκ, h⟩ := h a b e c hc hdet
  set w : ℂ := -(2 * π * I * p) / c
  set C : ℂ := exp (2 * π * I * p * (a + e) / c)
  refine ⟨fun i => C * ∑ q ∈ antidiagonal i, κ q.1 * (w ^ q.2 / (q.2.factorial : ℂ)),
    by simpa [C] using hκ, fun ρ m => ?_⟩
  have hu : Tendsto (fun k : ℕ => ((((c * (ρ + k) + e : ℚ) : ℝ) : ℂ))⁻¹) atTop (𝓝 0) :=
    ((continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
      (tendsto_cuspLevel hc e ρ).inv_tendsto_atTop).congr fun k => by simp
  have hf : ∀ n, (fun k : ℕ => J ((a * (ρ + k) + b) / (c * (ρ + k) + e)) /
            (J ρ * exp (r * (((c * (ρ + k) + e : ℚ) : ℝ) : ℂ) / c) *
              ((((c * (ρ + k) + e : ℚ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) -
          ∑ i ∈ range n, κ i * ((((c * (ρ + k) + e : ℚ) : ℝ) : ℂ))⁻¹ ^ i) =O[atTop]
        fun k : ℕ => ((((c * (ρ + k) + e : ℚ) : ℝ) : ℂ))⁻¹ ^ n := fun n => by
    refine (isBigO_inv_pow_ofReal.1 (h ρ n)).congr_left fun k => ?_
    simp only [inv_pow, div_eq_mul_inv]
  refine isBigO_inv_pow_ofReal.2 <| ((isBigO_mul_sub_antidiagonal hu hf
    (isBigO_exp_mul_sub_sum hu w) m).const_mul_left C).congr' ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_cuspLevel hc e ρ).eventually_gt_atTop 0] with k hk
  have key := exp_mul_cuspPoint p hc hdet ρ k rfl hk.ne'
  generalize ((c * (ρ + k) + e : ℚ) : ℝ) = M at hk key ⊢
  generalize J ((a * (ρ + k) + b) / (c * (ρ + k) + e)) = A
  rw [mul_sub, mul_sum]
  congr 1
  · rw [key, show (r - 2 * π * I * p) * (M : ℂ) / c = r * M / c + -(2 * π * I * p) * M / c by ring,
      Complex.exp_add]
    simp only [C, w]
    field_simp
  · exact sum_congr rfl fun i _ => by rw [inv_pow, div_eq_mul_inv]; ring

end VolumeConjecture.ModularityAux

end
