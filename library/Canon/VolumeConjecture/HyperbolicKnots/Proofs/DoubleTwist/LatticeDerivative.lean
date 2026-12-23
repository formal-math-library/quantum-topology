import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.CellSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexTerm

/-!
# The terms of a double twist knot at the lattice points

At a lattice point of the simplex the mixed derivative of the terms in the two colours is at most a
power of the level times the inverse squares of the four products of sines.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.cornerIndex`: the lengths of the products of sines.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_norm_mixedDeriv_simplexTerm_le`: the bound.
-/

noncomputable section

open Complex Filter Set Topology
open KashaevVolumeConjecture.LatticeSaddle (mixedDeriv)
open VolumeConjecture.Expansion (cellCenter complexPoint)
open WRT.FigureEightAsymptotics (factorExponent factor_eq sineProduct)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

/-- The difference equation of the second derivative of the exponent. -/
theorem deriv_deriv_factorExponent_sub {r : ℕ} (hr : 2 ≤ r) {α : ℂ} (h₀ : π / r < α.re)
    (h₁ : α.re < π - π / r) :
    deriv (deriv (factorExponent r)) (α - π / r) =
      deriv (deriv (factorExponent r)) (α + π / r) - 1 / Complex.sin α ^ 2 := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hε : 0 < π / (r : ℝ) := by positivity
  have hre : ((π : ℂ) / r).re = π / r := by rw [← ofReal_natCast, ← ofReal_div, ofReal_re]
  have hd : ∀ z ∈ angleStrip, HasDerivAt (deriv (factorExponent r))
      (deriv (deriv (factorExponent r)) z) z := fun z hz =>
    (((WRT.FigureEightAsymptotics.differentiableOn_factorExponent hr).deriv
      isOpen_angleStrip).differentiableAt (isOpen_angleStrip.mem_nhds hz)).hasDerivAt
  have hm : α - π / r ∈ angleStrip := by
    constructor <;> rw [sub_re, hre] <;> linarith
  have hp : α + π / r ∈ angleStrip := by
    constructor <;> rw [add_re, hre] <;> linarith
  have hsin : Complex.sin α ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_sin_pos (α := α) (by linarith) (by linarith)
    rw [h, zero_re] at this
    exact this.false
  have h1 := (hd _ hm).comp_sub_const α (π / r)
  have h2 := ((Complex.hasDerivAt_cos α).div (Complex.hasDerivAt_sin α) hsin).add
    ((hd _ hp).comp_add_const α (π / r))
  have heq : (fun z => deriv (factorExponent r) (z - π / r)) =ᶠ[𝓝 α]
      fun z => Complex.cos z / Complex.sin z + deriv (factorExponent r) (z + π / r) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h₀,
      (isOpen_lt continuous_re continuous_const).mem_nhds h₁] with z hz₀ hz₁
    exact deriv_factorExponent_sub hr hz₀ hz₁
  rw [h1.unique (h2.congr_of_eventuallyEq heq)]
  have h3 := Complex.sin_sq_add_cos_sq α
  field_simp
  linear_combination -h3

/-- The second derivative of the exponent is `O(N)` on a compact part of the strip. -/
theorem exists_norm_deriv_deriv_factorExponent_le {Z : Set ℂ} (hZ : IsCompact Z)
    (hZs : Z ⊆ angleStrip) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ α ∈ Z,
      ‖deriv (deriv (factorExponent (2 * N))) α‖ ≤ C * N := by
  obtain ⟨δ, hδ, hZδ⟩ := hZ.exists_cthickening_subset_open isOpen_angleStrip hZs
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_factorExponent_le hZ.cthickening hZδ
  refine ⟨C / δ, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1 α hα
  have hball : Metric.closedBall α δ ⊆ Metric.cthickening δ Z :=
    Metric.closedBall_subset_cthickening hα δ
  have hd : DiffContOnCl ℂ (deriv (factorExponent (2 * N))) (Metric.ball α δ) :=
    (((WRT.FigureEightAsymptotics.differentiableOn_factorExponent (by omega)).deriv
      isOpen_angleStrip).mono (hball.trans hZδ)).diffContOnCl_ball subset_rfl
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd fun z hz =>
    hN z (hball (Metric.sphere_subset_closedBall hz))).trans_eq ?_
  ring

/-- A sequence with small steps. -/
theorem norm_le_of_norm_sub_le {N : ℕ} {g : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ a, a + 1 < N → ‖g a - g (a + 1)‖ ≤ D) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ‖g a‖ ≤ ‖g b‖ + N * D := by
  have key : ∀ m n, m ≤ n → n < N → dist (g m) (g n) ≤ N * D := fun m n hmn hn => by
    refine (dist_le_Ico_sum_of_dist_le hmn (d := fun _ => D) fun {k} _ hk => ?_).trans ?_
    · rw [dist_eq_norm]
      exact hg k (by omega)
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      gcongr
      exact_mod_cast (by omega : n - m ≤ N)
  have h : dist (g a) (g b) ≤ N * D := by
    rcases le_total a b with h | h
    · exact key a b h hb
    · rw [dist_comm]
      exact key b a h ha
  rw [dist_eq_norm] at h
  linarith [norm_le_norm_sub_add (g a) (g b)]

/-- The first two derivatives of the exponent at the lattice points. -/
theorem exists_norm_deriv_factorExponent_lattice_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ a < N, ‖deriv (factorExponent (2 * N)) (π * (2 * a + 1) / (2 * N))‖ ≤ C * N ^ 3 ∧
      ‖deriv (deriv (factorExponent (2 * N))) (π * (2 * a + 1) / (2 * N))‖ ≤ C * N ^ 3 := by
  have hπ := Real.pi_pos
  have hZ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4)) :=
    isCompact_Icc.image continuous_ofReal
  have hZs : (fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4) ⊆ angleStrip := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [ofReal_re]; linarith [hx.1], by rw [ofReal_re]; linarith [hx.2]⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_factorExponent_le hZ hZs
  obtain ⟨C', hC0', hC'⟩ := exists_norm_deriv_deriv_factorExponent_le hZ hZs
  refine ⟨C + C' + 1, by positivity, ?_⟩
  filter_upwards [hC, hC', eventually_ge_atTop 4] with N hN hN' hN4 a ha
  have hN0 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmem : (π * (2 * (N / 2 : ℕ) + 1) / (2 * N) : ℂ) ∈
      (fun x : ℝ => (x : ℂ)) '' Icc (π / 4) (3 * π / 4) := by
    have h1 : (N : ℝ) ≤ 2 * (N / 2 : ℕ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    have h2 : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    refine ⟨π * (2 * (N / 2 : ℕ) + 1) / (2 * N), ⟨?_, ?_⟩, by push_cast; rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hstep : ∀ a, a + 1 < N →
      ‖deriv (factorExponent (2 * N)) (π * (2 * a + 1) / (2 * N)) -
        deriv (factorExponent (2 * N)) (π * (2 * (a + 1 : ℕ) + 1) / (2 * N))‖ ≤ (N : ℝ) ^ 2 ∧
      ‖deriv (deriv (factorExponent (2 * N))) (π * (2 * a + 1) / (2 * N)) -
        deriv (deriv (factorExponent (2 * N))) (π * (2 * (a + 1 : ℕ) + 1) / (2 * N))‖ ≤
          (N : ℝ) ^ 2 := by
    intro a ha
    have haN : (a : ℝ) + 2 ≤ N := by exact_mod_cast ha
    have h0 : π / (2 * N : ℕ) < ((π * (a + 1) / N : ℝ) : ℂ).re := by
      rw [ofReal_re, Nat.cast_mul, Nat.cast_ofNat, div_lt_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_nonneg (mul_pos hπ (by linarith : (0 : ℝ) < N)).le
        (Nat.cast_nonneg (α := ℝ) a)]
    have h1 : ((π * (a + 1) / N : ℝ) : ℂ).re < π - π / (2 * N : ℕ) := by
      rw [ofReal_re, Nat.cast_mul, Nat.cast_ofNat,
        show π - π / (2 * (N : ℝ)) = π * (N - 1 / 2) / N by field_simp,
        div_lt_div_iff_of_pos_right (by linarith)]
      nlinarith
    have e1 : ((π * (a + 1) / N : ℝ) : ℂ) - π / (2 * N : ℕ) = π * (2 * a + 1) / (2 * N) := by
      push_cast
      field_simp
      ring
    have e2 : ((π * (a + 1) / N : ℝ) : ℂ) + π / (2 * N : ℕ) =
        π * (2 * (a + 1 : ℕ) + 1) / (2 * N) := by
      push_cast
      field_simp
    have h2 := deriv_factorExponent_sub (by omega) h0 h1
    have h3 := deriv_deriv_factorExponent_sub (by omega) h0 h1
    rw [e1, e2] at h2 h3
    have h4 := two_div_le_sin (N := N) (m := a + 1) (by omega) ha
    push_cast at h4
    have h5 : 0 < 2 / (N : ℝ) := by positivity
    have h6 : 1 / Real.sin (π * (a + 1) / N) ≤ N := by
      rw [div_le_iff₀ (h5.trans_le h4)]
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ N)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have h7 : 0 < 1 / Real.sin (π * (a + 1) / N) := one_div_pos.2 (h5.trans_le h4)
    rw [h2, h3, add_sub_cancel_right, sub_right_comm, sub_self, zero_sub, norm_neg, ← ofReal_cot,
      ← ofReal_sin, norm_real, Real.norm_eq_abs, Real.cot_eq_cos_div_sin]
    constructor
    · rw [abs_div, abs_of_pos (h5.trans_le h4)]
      refine (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (h5.trans_le h4).le).trans
        (h6.trans ?_)
      nlinarith
    · rw [norm_div, norm_one, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (h5.trans_le h4),
        ← one_div_pow]
      gcongr
  have h1 := norm_le_of_norm_sub_le (by positivity) (fun a ha => (hstep a ha).1) ha
    (by omega : N / 2 < N)
  have h2 := norm_le_of_norm_sub_le (by positivity) (fun a ha => (hstep a ha).2) ha
    (by omega : N / 2 < N)
  have h3 := hN _ hmem
  have h4 := hN' _ hmem
  have h5 : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  constructor <;> nlinarith

/-- The exponentials of the exponents at the lattice points. -/
theorem norm_exp_factorExponent_sq {N n : ℕ} (hn : n < N) :
    ‖cexp (factorExponent (2 * N) (π * (2 * n + 1) / (2 * N)))‖ ^ 2 =
      N * (sineProduct (2 * N) n ^ 2)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h := congrArg (fun z => ‖z‖ ^ 2) (WRT.FigureEightAsymptotics.factor_lattice (r := 2 * N)
    (a := n) (by omega))
  simp only [factor_eq, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rw [Real.sq_sqrt (by positivity), inv_pow] at h
  rw [← h]
  push_cast
  field_simp

/-- The four indices of a lattice point of the simplex. -/
def cornerIndex (N : ℕ) (κ : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![κ 2 - κ 0, κ 2 - κ 1, κ 0 + κ 1 - κ 2, N - 1 - κ 2]

/-- The sum of the four indices. -/
theorem sum_cornerIndex (N : ℕ) (κ : Fin 3 → ℤ) : ∑ i, cornerIndex N κ i = N - 1 := by
  simp only [cornerIndex, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The angles at a lattice point. -/
theorem simplexAngle_cellCenter {N : ℕ} (hN : N ≠ 0) (κ : Fin 3 → ℤ) (i : Fin 4) :
    simplexAngle N (complexPoint (cellCenter N κ) 0) i =
      π * (2 * cornerIndex N κ i + 1) / (2 * N) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  fin_cases i <;> simp [simplexAngle, cornerOffset, corner, cellCenter, cornerIndex] <;>
    field_simp <;> ring

/-- The exponentials at a lattice point. -/
theorem norm_exp_simplexExponent_cellCenter {N : ℕ} (hN : N ≠ 0) (k l : ℤ) {κ : Fin 3 → ℤ}
    (hκ : ∀ i, 0 ≤ cornerIndex N κ i) :
    ‖cexp (simplexExponent N k l (complexPoint (cellCenter N κ) 0))‖ =
      ∏ i, (N * (sineProduct (2 * N) (cornerIndex N κ i).toNat ^ 2)⁻¹) := by
  have h1 : ∀ i, (cornerIndex N κ i).toNat < N := fun i => by
    have h := sum_cornerIndex N κ
    have h2 := Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ i)
    omega
  have h2 : ∀ i, ‖cexp (factorExponent (2 * N)
      (simplexAngle N (complexPoint (cellCenter N κ) 0) i))‖ ^ 2 =
        N * (sineProduct (2 * N) (cornerIndex N κ i).toNat ^ 2)⁻¹ := fun i => by
    have h3 : ((cornerIndex N κ i).toNat : ℂ) = cornerIndex N κ i := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hκ i)]
    rw [← norm_exp_factorExponent_sq (h1 i), simplexAngle_cellCenter hN, h3]
  have h3 : π * I * N * (k * (complexPoint (cellCenter N κ) 0 0 - 1 / 2) ^ 2 +
      l * (complexPoint (cellCenter N κ) 0 1 - 1 / 2) ^ 2) =
        ((π * N * (k * (cellCenter N κ 0 - 1 / 2) ^ 2 + l * (cellCenter N κ 1 - 1 / 2) ^ 2) : ℝ) :
          ℂ) * I := by
    simp only [VolumeConjecture.Expansion.complexPoint_apply, Pi.zero_apply]
    push_cast
    ring
  rw [simplexExponent, exp_add, Finset.mul_sum, exp_sum, norm_mul, norm_prod, h3,
    norm_exp_ofReal_mul_I, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h2, ← norm_pow, ← exp_nat_mul]
  push_cast
  rfl

/-- The mixed derivative of the terms at the lattice points. -/
theorem exists_norm_mixedDeriv_simplexTerm_le (k l : ℤ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ κ : Fin 3 → ℤ, (∀ i, 0 ≤ cornerIndex N κ i) →
      ‖mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0)‖ ≤ D * N ^ 6 *
        ∏ i, (N * (sineProduct (2 * N) (cornerIndex N κ i).toNat ^ 2)⁻¹) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_factorExponent_lattice_le
  refine ⟨(2 * π * (1 + |k| + |l| + 2 * C)) ^ 2 + 2 * π ^ 2 * C, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1 κ hκ
  have hN0 : N ≠ 0 := by omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [← norm_exp_simplexExponent_cellCenter hN0 k l hκ]
  have hn : ∀ i, (cornerIndex N κ i).toNat < N := fun i => by
    have h := sum_cornerIndex N κ
    have h2 := Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ i)
    omega
  have hangle : ∀ i, simplexAngle N (complexPoint (cellCenter N κ) 0) i =
      π * (2 * (cornerIndex N κ i).toNat + 1) / (2 * N) := fun i => by
    have h3 : ((cornerIndex N κ i).toNat : ℂ) = cornerIndex N κ i := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hκ i)]
    rw [simplexAngle_cellCenter hN0, h3]
  have hre : ∀ j, complexPoint (cellCenter N κ) 0 j = (cellCenter N κ j : ℝ) := fun j => by simp
  have hhalf : ∀ j, (j = 0 ∨ j = 1) → |cellCenter N κ j - 1 / 2| ≤ 1 := fun j hj => by
    have h0 := hκ 0
    have h1 := hκ 1
    have h2 := hκ 2
    have h3 := hκ 3
    simp only [cornerIndex, Matrix.cons_val] at h0 h1 h2 h3
    have h4 : 0 ≤ κ j ∧ κ j + 1 ≤ N := by rcases hj with rfl | rfl <;> constructor <;> omega
    have h5 : (0 : ℝ) ≤ κ j := by exact_mod_cast h4.1
    have h6 : (κ j : ℝ) + 1 ≤ N := by exact_mod_cast h4.2
    have h7 : (2 * (κ j : ℝ) + 1) / (2 * N) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h8 : 0 ≤ (2 * (κ j : ℝ) + 1) / (2 * N) := by positivity
    rw [cellCenter, abs_le]
    constructor <;> linarith
  set z := complexPoint (cellCenter N κ) 0
  have hz : ![z 0, z 1, z 2] = z := by
    ext i
    fin_cases i <;> rfl
  have hstrip : ∀ i, simplexAngle N z i ∈ angleStrip := fun i => by
    have h2 : (2 * ((cornerIndex N κ i).toNat : ℝ) + 2) ≤ 2 * N := by
      exact_mod_cast (by have := hn i; omega : 2 * (cornerIndex N κ i).toNat + 2 ≤ 2 * N)
    rw [hangle, show (π * (2 * (cornerIndex N κ i).toNat + 1) / (2 * N) : ℂ) =
      ((π * (2 * (cornerIndex N κ i).toNat + 1) / (2 * N) : ℝ) : ℂ) by push_cast; rfl]
    constructor <;> rw [ofReal_re]
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
  have h1 := deriv_deriv_simplexTerm (k := k) (l := l) (u := z 0) (v := z 1) (s := z 2) hN0
    (by rwa [hz])
  rw [hz] at h1
  rw [mixedDeriv, h1, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hcos : ∀ j, ‖cos (2 * π * z j)‖ ≤ 1 := fun j => by
    rw [hre, show (2 * π * (cellCenter N κ j : ℝ) : ℂ) = ((2 * π * cellCenter N κ j : ℝ) : ℂ) by
      push_cast; rfl, ← ofReal_cos, norm_real]
    exact Real.abs_cos_le_one _
  have hsin : ∀ j, ‖sin (2 * π * z j)‖ ≤ 1 := fun j => by
    rw [hre, show (2 * π * (cellCenter N κ j : ℝ) : ℂ) = ((2 * π * cellCenter N κ j : ℝ) : ℂ) by
      push_cast; rfl, ← ofReal_sin, norm_real]
    exact Real.abs_sin_le_one _
  have hφ : ∀ i, ‖deriv (factorExponent (2 * N)) (simplexAngle N z i)‖ ≤ C * N ^ 3 := fun i => by
    rw [hangle]
    exact (hN _ (hn i)).1
  have hφ' : ‖deriv (deriv (factorExponent (2 * N))) (simplexAngle N z 2)‖ ≤ C * N ^ 3 := by
    rw [hangle]
    exact (hN _ (hn 2)).2
  have hpow : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ hN' (by norm_num)
  have hlin : ∀ (m : ℤ) (j : Fin 3), (j = 0 ∨ j = 1) → ‖I * N * (m * (z j - 1 / 2))‖ ≤
      |(m : ℝ)| * N ^ 3 := fun m j hj => by
    rw [hre, show ((cellCenter N κ j : ℝ) : ℂ) - 1 / 2 = ((cellCenter N κ j - 1 / 2 : ℝ) : ℂ) by
      push_cast; rfl, norm_mul, norm_mul, norm_mul, norm_I, norm_natCast, norm_intCast, norm_real,
      Real.norm_eq_abs, one_mul, mul_comm]
    have := mul_le_mul_of_nonneg_left (hhalf j hj) (abs_nonneg (m : ℝ))
    rw [mul_one] at this
    exact mul_le_mul this hpow (by positivity) (abs_nonneg _)
  have key : ∀ (m : ℤ) (j : Fin 3) (i : Fin 4) (w : Fin 3 → ℂ), (j = 0 ∨ j = 1) →
      |(m : ℝ)| ≤ |(k : ℝ)| + |(l : ℝ)| → simplexSlope N k l z w =
        2 * π * (I * N * (m * (z j - 1 / 2)) +
          (deriv (factorExponent (2 * N)) (simplexAngle N z 2) -
            deriv (factorExponent (2 * N)) (simplexAngle N z i))) →
      ‖2 * π * cos (2 * π * z j) + sin (2 * π * z j) * simplexSlope N k l z w‖ ≤
        2 * π * (1 + |k| + |l| + 2 * C) * N ^ 3 := by
    intro m j i w hj hm hw
    set ξ := I * N * (m * (z j - 1 / 2)) + (deriv (factorExponent (2 * N)) (simplexAngle N z 2) -
          deriv (factorExponent (2 * N)) (simplexAngle N z i))
    have h3 : ‖ξ‖ ≤ (|(k : ℝ)| + |(l : ℝ)| + 2 * C) * N ^ 3 := by
      refine (norm_add_le_of_le (hlin m j hj) (norm_sub_le_of_le (hφ 2) (hφ i))).trans ?_
      have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ N ^ 3)
      linarith
    have h4 : ‖cos (2 * π * z j) + sin (2 * π * z j) * ξ‖ ≤ 1 + ‖ξ‖ := by
      refine norm_add_le_of_le (hcos j) ((norm_mul_le _ _).trans ?_)
      exact mul_le_of_le_one_left (norm_nonneg _) (hsin j)
    have h5 : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    rw [hw, show 2 * π * cos (2 * π * z j) + sin (2 * π * z j) * (2 * π * ξ) =
      2 * π * (cos (2 * π * z j) + sin (2 * π * z j) * ξ) by ring, norm_mul, h5, mul_assoc (2 * π)]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have h0 := key k 0 0 ![1, 0, 0] (Or.inl rfl) (by linarith [abs_nonneg (l : ℝ)])
    (by simp [simplexSlope, corner, Fin.sum_univ_four]; ring)
  have h2 := key l 1 1 ![0, 1, 0] (Or.inr rfl) (by linarith [abs_nonneg (k : ℝ)])
    (by simp [simplexSlope, corner, Fin.sum_univ_four]; ring)
  have h3 : ‖2 * π ^ 2 * sin (2 * π * z 0) * sin (2 * π * z 1) *
      deriv (deriv (factorExponent (2 * N))) (simplexAngle N z 2)‖ ≤ 2 * π ^ 2 * (C * N ^ 3) := by
    have h4 : ‖(2 * π ^ 2 : ℂ)‖ = 2 * π ^ 2 := by
      rw [norm_mul, norm_ofNat, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    rw [mul_assoc, mul_assoc, norm_mul, h4, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_of_le_one_left (by positivity) (hsin 0)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hsin 1)).trans hφ')
  refine (norm_add_le_of_le (norm_mul_le_of_le h0 h2) h3).trans ?_
  have h4 : (N : ℝ) ^ 3 ≤ N ^ 6 := pow_le_pow_right₀ hN' (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * π ^ 2 * C)
  linarith

end KashaevVolumeConjecture.DoubleTwist

end
