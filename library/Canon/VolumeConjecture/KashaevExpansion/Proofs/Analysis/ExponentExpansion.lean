import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Dominated
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exponents with an expansion in inverse powers of the level

The exponents of the sums in question are sums of functions `g N (l z + s / N)`, where `g N` has
an expansion in inverse powers of `N` on an open set of the complex plane.  The rules below
produce the expansion of such an exponent from that of `g N`.

## Main definitions

* `VolumeConjecture.Expansion.HasExponentExpansion U h f a`: on every compact subset of `U`,
  `h N = N f + ∑ aᵢ N⁻ⁱ` to every order, uniformly.
* `VolumeConjecture.Expansion.translateCoeff s F b`: the coefficients of `g N (w + s / N)` when
  `g N` has leading term `F` and coefficients `b`.

## Main results

* `VolumeConjecture.Expansion.exists_norm_translate_sub_sum_le`: Taylor's formula at `w + s / L`
  for a real level `L`.
* `VolumeConjecture.Expansion.HasExponentExpansion.shift`: the expansion of a shifted exponent.
* `VolumeConjecture.Expansion.HasExponentExpansion.comp`: composition with a continuous map.
-/

noncomputable section

open Filter Topology Metric Set
open scoped Nat

namespace VolumeConjecture.Expansion

/-- On compact subsets of `U` the exponents `h N` are uniformly `N f + ∑ aᵢ N⁻ⁱ` to every
order. -/
def HasExponentExpansion {E : Type*} [TopologicalSpace E] (U : Set E) (h : ℕ → E → ℂ) (f : E → ℂ)
    (a : ℕ → E → ℂ) : Prop :=
  ∀ Z ⊆ U, IsCompact Z → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z,
    ‖h N z - N * f z - ∑ i ∈ Finset.range (m + 1), a i z / (N : ℂ) ^ i‖ ≤ C / (N : ℝ) ^ (m + 1)

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {U : Set E}
  {h h' : ℕ → E → ℂ} {f f' : E → ℂ} {a a' : ℕ → E → ℂ}

namespace HasExponentExpansion

theorem mono (hh : HasExponentExpansion U h f a) {V : Set E} (hV : V ⊆ U) :
    HasExponentExpansion V h f a := fun Z hZ => hh Z (hZ.trans hV)

theorem congr (hh : HasExponentExpansion U h f a) (he : ∀ᶠ N in atTop, EqOn (h N) (h' N) U)
    (hf : EqOn f f' U) (ha : ∀ i, EqOn (a i) (a' i) U) : HasExponentExpansion U h' f' a' := by
  intro Z hZ hc m
  obtain ⟨C, hC⟩ := hh Z hZ hc m
  refine ⟨C, ?_⟩
  filter_upwards [hC, he] with N h1 h2 z hz
  simpa [← h2 (hZ hz), ← hf (hZ hz), ← fun i => ha i (hZ hz)] using h1 z hz

theorem add (hh : HasExponentExpansion U h f a) (hh' : HasExponentExpansion U h' f' a') :
    HasExponentExpansion U (fun N z => h N z + h' N z) (fun z => f z + f' z)
      (fun i z => a i z + a' i z) := by
  intro Z hZ hc m
  obtain ⟨C, hC⟩ := hh Z hZ hc m
  obtain ⟨C', hC'⟩ := hh' Z hZ hc m
  refine ⟨C + C', ?_⟩
  filter_upwards [hC, hC'] with N h1 h2 z hz
  rw [add_div]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (h1 z hz) (h2 z hz))
  simp only [add_div, Finset.sum_add_distrib]
  ring

theorem const_mul (hh : HasExponentExpansion U h f a) (c : ℂ) :
    HasExponentExpansion U (fun N z => c * h N z) (fun z => c * f z) (fun i z => c * a i z) := by
  intro Z hZ hc m
  obtain ⟨C, hC⟩ := hh Z hZ hc m
  refine ⟨‖c‖ * C, ?_⟩
  filter_upwards [hC] with N h1 z hz
  simp only [mul_div_assoc, ← Finset.mul_sum]
  rw [show ∀ y : ℂ, c * h N z - N * (c * f z) - c * y = c * (h N z - N * f z - y) from
    fun y => by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left (h1 z hz) (norm_nonneg c)

theorem sub (hh : HasExponentExpansion U h f a) (hh' : HasExponentExpansion U h' f' a') :
    HasExponentExpansion U (fun N z => h N z - h' N z) (fun z => f z - f' z)
      (fun i z => a i z - a' i z) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hh.add (hh'.const_mul (-1))

/-- A finite sum of exponents. -/
theorem sum {ι : Type*} (S : Finset ι) {H : ι → ℕ → E → ℂ} {G : ι → E → ℂ}
    {A : ι → ℕ → E → ℂ} (hH : ∀ j ∈ S, HasExponentExpansion U (H j) (G j) (A j)) :
    HasExponentExpansion U (fun N z => ∑ j ∈ S, H j N z) (fun z => ∑ j ∈ S, G j z)
      (fun i z => ∑ j ∈ S, A j i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun Z _ _ m => ⟨0, Eventually.of_forall fun N z _ => by simp⟩
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hH j (Finset.mem_insert_self j S)).add
      (ih fun k hk => hH k (Finset.mem_insert_of_mem hk))

/-- The composition with a continuous map. -/
theorem comp (hh : HasExponentExpansion U h f a) {U' : Set E'} {l : E' → E}
    (hl : ContinuousOn l U') (hm : MapsTo l U' U) :
    HasExponentExpansion U' (fun N z => h N (l z)) (fun z => f (l z)) (fun i z => a i (l z)) := by
  intro Z hZ hc m
  obtain ⟨C, hC⟩ := hh (l '' Z) ((image_mono hZ).trans hm.image_subset)
    (hc.image_of_continuousOn (hl.mono hZ)) m
  exact ⟨C, hC.mono fun N hN z hz => hN (l z) (mem_image_of_mem l hz)⟩

end HasExponentExpansion

/-- An exponent affine in the level. -/
theorem hasExponentExpansion_mul_add (U : Set E) (f g : E → ℂ) :
    HasExponentExpansion U (fun N z => N * f z + g z) f (Pi.single 0 g) := by
  intro Z _ _ m
  refine ⟨0, Eventually.of_forall fun N z _ => le_of_eq ?_⟩
  rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- A constant multiple of `N⁻¹`. -/
theorem hasExponentExpansion_const_div (U : Set E) (c : ℂ) :
    HasExponentExpansion U (fun N _ => c / N) 0 (Pi.single 1 fun _ => c) := by
  intro Z _ _ m
  refine ⟨‖c‖, Eventually.of_forall fun N z _ => ?_⟩
  rcases m with - | m
  · simp
  · rw [Finset.sum_eq_single 1 (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Pi.zero_apply, mul_zero, sub_zero, Pi.single_eq_same, pow_one, sub_self, norm_zero]
    positivity

/-- The translates by `s / N` of a compact subset of an open set eventually stay in it. -/
theorem eventually_add_div_mem {V Z : Set ℂ} (hV : IsOpen V) (hc : IsCompact Z) (hZ : Z ⊆ V)
    (s : ℂ) : ∀ᶠ N : ℕ in atTop, ∀ w ∈ Z, w + s / N ∈ V := by
  obtain ⟨R, hR, hsub⟩ := hc.exists_cthickening_subset_open hV hZ
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1
    (tendsto_const_div_atTop_nhds_zero_nat s)).eventually_le_const hR] with N hN w hw
  exact hsub (mem_cthickening_of_dist_le _ w R Z hw (by simpa [dist_eq_norm] using hN))

/-- The coefficients of `g N (w + s / N)` for exponents `g N` with leading term `F` and
coefficients `b`. -/
def translateCoeff (s : ℂ) (F : ℂ → ℂ) (b : ℕ → ℂ → ℂ) (i : ℕ) (w : ℂ) : ℂ :=
  s ^ (i + 1) / (i + 1)! * iteratedDeriv (i + 1) F w +
    ∑ j ∈ Finset.range (i + 1), s ^ (i - j) / (i - j)! * iteratedDeriv (i - j) (b j) w

variable {V : Set ℂ} {g : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {b : ℕ → ℂ → ℂ}

/-- The coefficients of a shifted exponent are holomorphic. -/
theorem differentiableOn_translateCoeff (hV : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hb : ∀ i, DifferentiableOn ℂ (b i) V) (s : ℂ) (i : ℕ) :
    DifferentiableOn ℂ (translateCoeff s F b i) V := by
  have hd : ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G V → ∀ k,
      DifferentiableOn ℂ (iteratedDeriv k G) V := fun G hG k => by
    rw [iteratedDeriv_eq_iterate]
    exact ((hG.analyticOnNhd hV).iterated_deriv k).differentiableOn
  unfold translateCoeff
  exact ((hd F hF _).const_mul _).add
    (DifferentiableOn.fun_sum fun j _ => (hd _ (hb j) _).const_mul _)

/-- Taylor's formula, uniformly on a compact subset of the domain. -/
theorem exists_norm_sub_taylor_le_of_isCompact {G : ℂ → ℂ} {Z : Set ℂ} (hV : IsOpen V)
    (hG : DifferentiableOn ℂ G V) (hZ : IsCompact Z) (hZV : Z ⊆ V) (M : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ w ∈ Z, ∀ t : ℂ, ‖t‖ ≤ R →
      ‖G (w + t) - ∑ k ∈ Finset.range M, iteratedDeriv k G w / k ! * t ^ k‖ ≤ C * ‖t‖ ^ M := by
  obtain ⟨R, hR, hsub⟩ := hZ.exists_cthickening_subset_open hV hZV
  obtain ⟨B, hB⟩ := hZ.cthickening.exists_bound_of_continuousOn (hG.continuousOn.mono hsub)
  refine ⟨2 * B / R ^ M, R / 2, half_pos hR, fun w hw t ht => ?_⟩
  have hmem : ∀ u : ℂ, ‖u‖ ≤ R → w + u ∈ cthickening R Z := fun u hu =>
    mem_cthickening_of_dist_le (w + u) w R Z hw (by simpa [dist_eq_norm] using hu)
  have hdiff : DiffContOnCl ℂ (fun u => G (w + u)) (ball 0 R⁻¹⁻¹) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [inv_inv, closure_ball 0 hR.ne']
    exact hG.comp (differentiable_id.const_add w).differentiableOn fun u hu =>
      hsub (hmem u (mem_closedBall_zero_iff.1 hu))
  have h := norm_sub_taylor_le (F := fun t u => G (u + t)) (b := fun _ => B) (D := fun _ => R⁻¹)
    (u := w) (inv_pos.2 hR) hdiff (fun u hu => hB _ (hmem u (by simpa using hu)))
    (t := t) (by rw [← div_eq_mul_inv, div_le_iff₀ hR]; linarith) M
  simp only [taylorCoeff, iteratedDeriv_comp_const_add, add_zero, ← div_eq_inv_mul] at h
  exact h.trans_eq (by rw [mul_pow, inv_pow]; ring)

/-- Taylor's formula for `L F + ∑ bⱼ L⁻ʲ` at `w + s / L`, uniformly in a real level `L` and on a
compact subset of the domain. -/
theorem exists_norm_translate_sub_sum_le {Z : Set ℂ} (hV : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hb : ∀ i, DifferentiableOn ℂ (b i) V) (hZ : IsCompact Z) (hZV : Z ⊆ V) (s : ℂ) (m : ℕ) :
    ∃ C L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ w ∈ Z,
      ‖(L : ℂ) * F (w + s / L) + ∑ j ∈ Finset.range (m + 1), b j (w + s / L) / (L : ℂ) ^ j -
          ((L : ℂ) * F w + ∑ i ∈ Finset.range (m + 1), translateCoeff s F b i w / (L : ℂ) ^ i)‖ ≤
        C / L ^ (m + 1) := by
  obtain ⟨CF, RF, hRF, hTF⟩ := exists_norm_sub_taylor_le_of_isCompact hV hF hZ hZV (m + 2)
  choose Cb Rb hRb hTb using
    fun j => exists_norm_sub_taylor_le_of_isCompact hV (hb j) hZ hZV (m + 1 - j)
  obtain ⟨R, hR, hle, hleb⟩ : ∃ R > 0, R ≤ RF ∧ ∀ j ∈ Finset.range (m + 1), R ≤ Rb j :=
    ⟨min RF ((Finset.range (m + 1)).inf' Finset.nonempty_range_add_one Rb),
      lt_min hRF ((Finset.lt_inf'_iff _).2 fun j _ => hRb j), min_le_left _ _,
      fun j hj => (min_le_right _ _).trans (Finset.inf'_le _ hj)⟩
  refine ⟨CF * ‖s‖ ^ (m + 2) + ∑ j ∈ Finset.range (m + 1), Cb j * ‖s‖ ^ (m + 1 - j),
    max 1 (‖s‖ / R), lt_max_of_lt_left one_pos, fun L hL w hw => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL0.ne'
  set t := s / (L : ℂ) with ht
  have hnt : ‖t‖ = ‖s‖ / L := by
    rw [ht, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
  have htR : ‖t‖ ≤ R := by
    rw [hnt, div_le_iff₀ hL0, ← div_le_iff₀' hR]
    exact (le_max_right _ _).trans hL
  have key := Finset.sum_range_diag_flip (m + 1)
    fun j k => s ^ k / k ! * iteratedDeriv k (b j) w / (L : ℂ) ^ (j + k)
  have e : (L : ℂ) * F w + ∑ i ∈ Finset.range (m + 1), translateCoeff s F b i w / (L : ℂ) ^ i =
      (L : ℂ) * (∑ k ∈ Finset.range (m + 2), iteratedDeriv k F w / k ! * t ^ k) +
        ∑ j ∈ Finset.range (m + 1),
          (∑ k ∈ Finset.range (m + 1 - j), iteratedDeriv k (b j) w / k ! * t ^ k) /
            (L : ℂ) ^ j := by
    simp only [translateCoeff, add_div, Finset.sum_add_distrib, Finset.sum_div]
    rw [Finset.sum_range_succ' _ (m + 1), mul_add, Finset.mul_sum]
    have e1 : ∀ i ∈ Finset.range (m + 1),
        (L : ℂ) * (iteratedDeriv (i + 1) F w / (i + 1)! * t ^ (i + 1)) =
          s ^ (i + 1) / (i + 1)! * iteratedDeriv (i + 1) F w / (L : ℂ) ^ i := fun i _ => by
      rw [ht, div_pow, pow_succ (L : ℂ) i]
      field_simp
    have e2 : ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
        iteratedDeriv k (b j) w / k ! * t ^ k / (L : ℂ) ^ j =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
          s ^ (i - j) / (i - j)! * iteratedDeriv (i - j) (b j) w / (L : ℂ) ^ i := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
        (key.symm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_))
      · rw [ht, div_pow, pow_add]
        field_simp
      · rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
    rw [Finset.sum_congr rfl e1, e2]
    simp
    ring
  rw [e, add_div, Finset.sum_div]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le
    (?_ : ‖(L : ℂ) * (F (w + t) -
      ∑ k ∈ Finset.range (m + 2), iteratedDeriv k F w / k ! * t ^ k)‖ ≤ _)
    (?_ : ‖∑ j ∈ Finset.range (m + 1), (b j (w + t) -
      ∑ k ∈ Finset.range (m + 1 - j), iteratedDeriv k (b j) w / k ! * t ^ k) / (L : ℂ) ^ j‖ ≤ _))
  · simp only [sub_div, Finset.sum_sub_distrib]
    ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    refine (mul_le_mul_of_nonneg_left (hTF w hw t (htR.trans hle)) hL0.le).trans_eq ?_
    rw [hnt, div_pow, pow_succ L (m + 1)]
    field_simp
  · refine norm_sum_le_of_le _ fun j hj => ?_
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    refine (div_le_div_of_nonneg_right (hTb j w hw t (htR.trans (hleb j hj)))
      (by positivity)).trans_eq ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hj).le
    rw [hnt, div_pow, hk, Nat.add_sub_cancel_left, pow_add]
    field_simp

/-- The expansion of a shifted exponent. -/
theorem HasExponentExpansion.shift (hg : HasExponentExpansion V g F b) (hV : IsOpen V)
    (hF : DifferentiableOn ℂ F V) (hb : ∀ i, DifferentiableOn ℂ (b i) V) (s : ℂ) :
    HasExponentExpansion V (fun N w => g N (w + s / N)) F (translateCoeff s F b) := by
  intro Z hZ hc m
  obtain ⟨R, hR, hsub⟩ := hc.exists_cthickening_subset_open hV hZ
  obtain ⟨C, hC⟩ := hg _ hsub hc.cthickening m
  obtain ⟨C', L₀, -, hT⟩ := exists_norm_translate_sub_sum_le hV hF hb hc hZ s m
  have hlim : Tendsto (fun N : ℕ => ‖s / (N : ℂ)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_const_div_atTop_nhds_zero_nat s)
  refine ⟨C + C', ?_⟩
  filter_upwards [hC, hlim.eventually_le_const hR,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop L₀] with N h0 h1 h2 w hw
  have hw' : w + s / N ∈ cthickening R Z :=
    mem_cthickening_of_dist_le _ w R Z hw (by simpa [dist_eq_norm] using h1)
  rw [add_div, sub_sub]
  refine le_trans (le_of_eq (congrArg _ ?_))
    (norm_add_le_of_le (h0 _ hw') (by simpa using hT N h2 w hw))
  ring

end VolumeConjecture.Expansion

end
