import Canon.Other.Proofs.Lemmas.Algebra.ConjugateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Semisimple

/-!
# Eigenvalue mass read from a cyclic expansion

Averaging a cyclic expansion over the Galois conjugates of the root extracts a coefficient of its
Laurent polynomial, up to an error that tends to zero. If the values are normalised traces of
operators of finite order times `A ^ k`, the coefficient of `T ^ m` is hence carried by the
eigenvalues `z` with `z ^ N = A ^ ((m - k) * N)` for one `N` independent of the level: the other
eigenvalues average to almost nothing, their Galois orbits being large.

## Main results

* `Canon.CyclicExpansion.exists_conjugateSum_approx`
* `Canon.exists_eigenMass`
* `Canon.exists_finrank_ker_aeval`
* `Canon.CyclicExpansion.eq_of_eventually`
-/

noncomputable section

open scoped LaurentPolynomial
open Finset

namespace Canon

namespace CyclicExpansion

/-- A weighted sum of conjugate sums of powers of a primitive `2p`-th root with distinct exponents
of size `O(p)`: boundedly many exponents give a root of small order, the others give little. -/
theorem norm_sum_conjugateSum_le {M p : ℕ} [NeZero M] (hp : 0 < p) {a : ℂˣ}
    (ha : IsPrimitiveRoot a (2 * p)) (hM : 2 * p ∣ M) {κ : Type*} (S : Finset κ) (g : κ → ℤ)
    (hg : Set.InjOn g S) (G : ℕ) (hG : ∀ k ∈ S, |g k| ≤ G * p) (w : κ → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ k ∈ S, ‖w k‖ ≤ W) {B : ℕ} (hB : 0 < B) :
    ‖∑ k ∈ S, w k * conjugateSum M ((a ^ g k : ℂˣ) : ℂ)‖ ≤
      M.totient * W * ((2 * G * (2 * B).factorial + 1 : ℕ) + (S.card : ℝ) / B) := by
  classical
  set N := (2 * B).factorial
  have hpow : ∀ k : ℤ, ((a ^ k : ℂˣ) : ℂ) ^ M = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
      (ha.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
  set T := S.filter fun k => ((a ^ g k : ℂˣ) : ℂ) ^ N = 1
  have hT : T.card ≤ 2 * G * N + 1 := by
    refine le_trans (card_le_card_of_injOn (fun k => g k * N / (2 * p : ℤ))
      (t := Icc (-(G * N : ℤ)) (G * N)) (fun k hk => ?_) fun x hx y hy hxy => ?_) ?_
    · rw [mem_coe, mem_filter] at hk
      have h1 := abs_le.1 (hG k hk.1)
      rw [mem_coe, mem_Icc]
      constructor
      · rw [Int.le_ediv_iff_mul_le (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℤ) N, Nat.cast_nonneg (α := ℤ) G]
      · refine Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul (by positivity)).2 ?_)
        nlinarith [Nat.cast_nonneg (α := ℤ) N, Nat.cast_nonneg (α := ℤ) G]
    · rw [mem_coe, mem_filter] at hx hy
      have hd : ∀ k, ((a ^ g k : ℂˣ) : ℂ) ^ N = 1 → (2 * p : ℤ) ∣ g k * N := fun k h => by
        rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast, ← zpow_mul,
          ha.zpow_eq_one_iff_dvd] at h
        exact_mod_cast h
      have h3 : g x * N = g y * N := by
        simp only at hxy
        rw [← Int.mul_ediv_cancel' (hd x hx.2), ← Int.mul_ediv_cancel' (hd y hy.2), hxy]
      exact hg hx.1 hy.1 (mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _) h3)
    · rw [Int.card_Icc, show (G * N : ℤ) + 1 - -(G * N : ℤ) = ((2 * G * N + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
  refine (norm_sum_le_of_le S (n := fun k => (M.totient : ℝ) * W *
    ((if k ∈ T then 1 else 0) + (B : ℝ)⁻¹)) fun k hk => ?_).trans ?_
  · rw [norm_mul, mul_comm (M.totient : ℝ) W, mul_assoc]
    refine mul_le_mul (hw k hk) ?_ (norm_nonneg _) hW
    obtain ⟨h1, h2⟩ := norm_conjugateSum_le (hpow (g k)) B
    split_ifs with hkT
    · exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (le_add_of_nonneg_right (by positivity)))
    · rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h2 fun h => hkT (mem_filter.2 ⟨hk, h⟩)
  · rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
    exact_mod_cast le_trans (card_le_card fun k hk => (mem_filter.1 hk).2) hT

/-- Averaging a cyclic expansion over the conjugates of the root gives the coefficient of `T ^ m`,
up to an error as small as we please. -/
theorem exists_conjugateSum_approx {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Even p → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) → ∀ (M : ℕ) [NeZero M],
      2 * p ∣ M →
      ‖∑ s : (ZMod M)ˣ, t p (a ^ (s : ZMod M).val) *
          (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) - (P.coeff m : ℂ) * M.totient‖ ≤
        ε * M.totient := by
  classical
  obtain ⟨β, f, hf, C, p₁, hC⟩ := h
  choose Mb Rb hMb hRb using fun α => exists_bound (hf α)
  set R₀ := ∑ α, Rb α
  set M₀ := ∑ α, Mb α
  set L := ∑ l ∈ P.coeff.support, l.natAbs
  set A₀ := ∑ l ∈ P.coeff.support, (P.coeff l).natAbs
  set G := 2 * β * R₀ + 2 * β + L + m.natAbs + 2
  set E : ℝ := A₀ * (P.coeff.support.card + 1) + M₀ * (2 * β * (2 * R₀ + 1)) + 2 * |C|
  obtain ⟨B', hB'⟩ := exists_nat_gt (2 * E / ε)
  set B := B' + 1 with hBdef
  set N := (2 * B).factorial
  obtain ⟨p₂, hp₂⟩ := exists_nat_gt (2 * ((M₀ + |C|) * (2 * G * N + 1)) / ε)
  refine ⟨max (max p₁ p₂) ((L + m.natAbs) * N + 1), fun p hp hpe a ha M _ hM => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  have hp0 : 0 < p := by omega
  have hB0 : 0 < B := Nat.succ_pos _
  obtain ⟨c, hc, hta⟩ := hC p hp1 hpe
  have hprim : ∀ s : (ZMod M)ˣ, IsPrimitiveRoot (a ^ (s : ZMod M).val) (2 * p) := fun s =>
    ha.pow_of_coprime _ ((ZMod.val_coe_unit_coprime s).coprime_dvd_right hM)
  have hexp : ∀ (k : ℤ) (s : (ZMod M)ˣ), (((a ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) *
      (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) =
      ((a ^ (k - m) : ℂˣ) : ℂ) ^ (s : ZMod M).val := fun k s => by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast (a ^ (-m)), ← zpow_natCast (a ^ (k - m)), ← zpow_mul,
      ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
  set σ : Finset (Fin (2 * β) × ℤ) := univ ×ˢ Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ) with hσ
  have hcyc : ∀ b : ℂˣ, cyclicTerm β f p b = ∑ u ∈ σ, ((p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) *
      ((b ^ (2 * (β : ℤ) * u.2 + (u.1 : ℕ)) : ℂˣ) : ℂ) := fun b => by
    rw [cyclicTerm, mul_sum, hσ, sum_product]
    refine sum_congr rfl fun α _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ)), mul_sum]
    · exact sum_congr rfl fun n _ => by ring
    · intro n hn
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Units.ne_zero, false_or,
        Complex.ofReal_eq_zero] at hn
      have hle : |(n : ℝ) / p| ≤ Rb α := by
        by_contra hc'
        exact hn (hRb α _ (not_le.1 hc'))
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast hp0)] at hle
      have hRα : Rb α ≤ R₀ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ α)
      have : |(n : ℝ)| ≤ ((R₀ * p : ℤ) : ℝ) := by
        push_cast
        exact hle.trans (by gcongr)
      rw [← Int.cast_abs, Int.cast_le] at this
      simpa [mem_Icc] using abs_le.1 this
  have hval : ∑ s : (ZMod M)ˣ, t p (a ^ (s : ZMod M).val) *
      (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) =
      (∑ l ∈ P.coeff.support, (P.coeff l : ℂ) * conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) +
      (∑ u ∈ σ, ((p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) *
        conjugateSum M ((a ^ (2 * (β : ℤ) * u.2 + (u.1 : ℕ) - m) : ℂˣ) : ℂ)) +
      ∑ n : Fin (p + 1), (c n : ℂ) *
        conjugateSum M ((a ^ (((n : ℕ) : ℤ) - m) : ℂˣ) : ℂ) := by
    simp only [conjugateSum, mul_sum]
    rw [sum_comm, sum_comm (s := σ), sum_comm (s := (univ : Finset (Fin (p + 1)))),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hta _ (hprim s), bracketEval_eq_sum, hcyc, add_mul, add_mul, sum_mul, sum_mul, sum_mul]
    congr 1
    · congr 1
      · exact sum_congr rfl fun l _ => by rw [mul_assoc, hexp]
      · exact sum_congr rfl fun u _ => by rw [mul_assoc, hexp]
    · refine sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast (a ^ (s : ZMod M).val), hexp]
  have hzero : conjugateSum M ((a ^ (m - m) : ℂˣ) : ℂ) = M.totient := by
    simp [conjugateSum, ZMod.card_units_eq_totient]
  have hP : ‖(∑ l ∈ P.coeff.support, (P.coeff l : ℂ) *
      conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) - (P.coeff m : ℂ) * M.totient‖ ≤
      M.totient * (A₀ * (P.coeff.support.card + 1) / B) := by
    have he : (∑ l ∈ P.coeff.support, (P.coeff l : ℂ) *
        conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) - (P.coeff m : ℂ) * M.totient =
        ∑ l ∈ P.coeff.support.erase m, (P.coeff l : ℂ) *
          conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ) := by
      by_cases hm : m ∈ P.coeff.support
      · rw [← add_sum_erase _ _ hm, hzero]; ring
      · rw [erase_eq_of_notMem hm, Finsupp.notMem_support_iff.1 hm]; simp
    rw [he]
    refine (norm_sum_le_of_le _ (n := fun _ => (M.totient : ℝ) * A₀ / B) fun l hl => ?_).trans ?_
    · rw [mem_erase] at hl
      have hpow : ((a ^ (l - m) : ℂˣ) : ℂ) ^ M = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
          (ha.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
      have hb := (norm_conjugateSum_le hpow B).2 fun h => ?_
      · rw [norm_mul, mul_comm (M.totient : ℝ), mul_div_assoc, Complex.norm_intCast]
        refine mul_le_mul ?_ ((le_div_iff₀ (by positivity)).2 hb) (norm_nonneg _) (by positivity)
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_le]
        exact single_le_sum (f := fun l => (P.coeff l).natAbs) (fun _ _ => Nat.zero_le _) hl.2
      · rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast, ← zpow_mul,
          ha.zpow_eq_one_iff_dvd] at h
        have hne : (l - m) * (N : ℤ) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.2 hl.1) (by exact_mod_cast Nat.factorial_ne_zero _)
        have hlL : l.natAbs ≤ L :=
          single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hl.2
        have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natAbs_dvd_natAbs.2 h)
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
        have h3 : (l - m).natAbs * N ≤ (L + m.natAbs) * N :=
          Nat.mul_le_mul_right N (by omega)
        omega
    · rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_left_comm, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm]
      gcongr
      have := card_erase_le (s := P.coeff.support) (a := m)
      exact_mod_cast (show (P.coeff.support.erase m).card ≤ P.coeff.support.card + 1 by omega)
  have hprof := norm_sum_conjugateSum_le hp0 ha hM σ
    (fun u => 2 * (β : ℤ) * u.2 + (u.1 : ℕ) - m) ?_ G ?_
    (fun u => (p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) (W := (M₀ : ℝ) / p) (by positivity) ?_ hB0
  · have herr := norm_sum_conjugateSum_le hp0 ha hM (univ : Finset (Fin (p + 1)))
      (fun n => ((n : ℕ) : ℤ) - m) (fun x _ y _ h => Fin.ext (by simp only at h; omega)) G
          (fun n _ => ?_)
      (fun n => (c n : ℂ)) (W := |C| / p) (by positivity) (fun n _ => ?_) hB0
    · rw [hval, add_assoc, add_sub_right_comm]
      refine (norm_add_le _ _).trans
        ((add_le_add hP ((norm_add_le _ _).trans (add_le_add hprof herr))).trans ?_)
      have hσc : (σ.card : ℝ) ≤ (2 * β * (2 * R₀ + 1)) * p := by
        rw [hσ, card_product, card_univ, Fintype.card_fin, Int.card_Icc,
          show (R₀ * p : ℤ) + 1 - -(R₀ * p : ℤ) = ((2 * R₀ * p + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
        push_cast
        nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp0, Nat.cast_nonneg (α := ℝ) β]
      have hpc : ((univ : Finset (Fin (p + 1))).card : ℝ) ≤ 2 * p := by
        simp only [card_univ, Fintype.card_fin]
        exact_mod_cast (show p + 1 ≤ 2 * p by omega)
      have hBE : E / B ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hB'
        rw [hBdef]
        push_cast
        nlinarith
      have hpE : (M₀ + |C|) * (2 * G * N + 1) / (p : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hp₂
        have : (p₂ : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
      have hB'' : (0 : ℝ) < B := by exact_mod_cast hB0
      calc _ ≤ (M.totient : ℝ) * (A₀ * (P.coeff.support.card + 1) / B) +
            ((M.totient : ℝ) * (M₀ / p) * ((2 * G * N + 1 : ℕ) + 2 * β * (2 * R₀ + 1) * p / B) +
              (M.totient : ℝ) * (|C| / p) * ((2 * G * N + 1 : ℕ) + 2 * p / B)) := by
              gcongr
        _ = (M.totient : ℝ) * (E / B + (M₀ + |C|) * (2 * G * N + 1) / p) := by
              push_cast
              simp only [E]
              field_simp
              ring
        _ ≤ (M.totient : ℝ) * ε := by gcongr; linarith
        _ = ε * M.totient := mul_comm _ _
    · rw [abs_le]
      have := n.2
      have hG : ((m.natAbs : ℤ) + 2) * p ≤ (G : ℤ) * p :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hmp : (m.natAbs : ℤ) * 1 ≤ m.natAbs * p :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      rw [add_mul] at hG
      constructor <;> omega
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hc n).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
  · intro x hx y hy hxy
    have h1 : ((x.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast x.1.2
    have h2 : ((y.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast y.1.2
    have hmm : 2 * (β : ℤ) * x.2 + (x.1 : ℕ) = 2 * (β : ℤ) * y.2 + (y.1 : ℕ) := by
      simp only at hxy; linarith
    have e := congrArg (· % (2 * (β : ℤ))) hmm
    simp only [Int.mul_add_emod_self_left] at e
    rw [Int.emod_eq_of_lt (by positivity) h1, Int.emod_eq_of_lt (by positivity) h2] at e
    exact Prod.ext (Fin.ext (by exact_mod_cast e))
      (mul_left_cancel₀ (show 2 * (β : ℤ) ≠ 0 by omega) (by linarith))
  · intro u hu
    simp only [hσ, mem_product, mem_univ, true_and, mem_Icc] at hu
    have h1 : ((u.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast u.1.2
    have h2 : -(m.natAbs : ℤ) ≤ m ∧ m ≤ m.natAbs := ⟨by omega, by omega⟩
    have hG : (G : ℤ) = 2 * β * R₀ + 2 * β + L + m.natAbs + 2 := by simp [G]
    have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp0
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left hu.1 (show (0 : ℤ) ≤ 2 * β by positivity),
        mul_le_mul_of_nonneg_left hu.2 (show (0 : ℤ) ≤ 2 * β by positivity),
        Nat.cast_nonneg (α := ℤ) L]
  · intro u _
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv (M₀ : ℝ), mul_comm (M₀ : ℝ)]
    refine mul_le_mul le_rfl ((hMb _ _).trans ?_) (abs_nonneg _) (inv_nonneg.2 p.cast_nonneg)
    exact_mod_cast single_le_sum (f := Mb) (fun _ _ => Nat.zero_le _) (mem_univ u.1)

/-- A Laurent polynomial that is neither zero nor a unit has coefficients of absolute sum at
least two. -/
theorem two_le_sum_abs_coeff {P : ℤ[T;T⁻¹]} (h0 : P ≠ 0) (h1 : ¬ IsUnit P) :
    (2 : ℝ) ≤ ∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)| := by
  classical
  have hone : ∀ l ∈ P.coeff.support, (1 : ℝ) ≤ |(P.coeff l : ℝ)| := fun l hl => by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 hl)
  by_cases h2 : 2 ≤ P.coeff.support.card
  · refine le_trans ?_ (card_nsmul_le_sum _ _ _ hone)
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast h2
  have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h =>
    h0 (AddMonoidAlgebra.ext h)
  obtain ⟨l, hl⟩ := card_eq_one.1 (by have := hne.card_pos; omega : P.coeff.support.card = 1)
  rw [hl, sum_singleton]
  have hP : P = AddMonoidAlgebra.single l (P.coeff l) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
    rw [Finsupp.sum, hl, sum_singleton]
  have hl' : P.coeff l ≠ 0 := Finsupp.mem_support_iff.1 (hl ▸ mem_singleton_self l)
  have hu : ¬ IsUnit (P.coeff l) := fun hu => h1 <| by
    rw [hP, LaurentPolynomial.single_eq_C_mul_T]
    exact (hu.map _).mul (LaurentPolynomial.isUnit_T l)
  rw [← Int.cast_abs]
  exact_mod_cast (show (2 : ℤ) ≤ |P.coeff l| by
    rw [Int.isUnit_iff_abs_eq] at hu
    have := Int.one_le_abs hl'
    omega)

/-- The polynomial of a cyclic expansion of a sequence that is eventually the value of a Laurent
polynomial is that polynomial. -/
theorem eq_of_eventually {t : ℕ → ℂˣ → ℂ} {P Q : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P) (p₀ : ℕ)
    (hQ : ∀ p ≥ p₀, Even p → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) → t p a = bracketEval a Q) :
    P = Q := by
  refine unique h ⟨0, Fin.elim0, fun α => α.elim0, 0, p₀, fun p hp he =>
    ⟨0, fun n => by simp, fun a ha => ?_⟩⟩
  simp [hQ p hp he a ha, cyclicTerm]

end CyclicExpansion

open CyclicExpansion

/-- If the values of a sequence with a cyclic expansion are, up to a fixed power of the root, sums
of at most `B * D` roots of unity divided by `D`, compatibly with all automorphisms of `ℂ`, then
all but `ε * D` of the absolute sum of the coefficients, times `D`, is carried by the summands `z`
with `z ^ N = A ^ ((e - k) * N)` for an exponent `e` of the polynomial, with `N` independent of
the level. -/
theorem exists_eigenMass {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ (m : ℕ) (z : Fin m → ℂ) (D : ℝ), 0 < D → (m : ℝ) ≤ B * D → (∀ i, IsOfFinOrder (z i)) →
        (∀ σ : ℂ ≃+* ℂ, t (2 * r) (Units.map (σ : ℂ →* ℂ) A) =
          ((Units.map (σ : ℂ →* ℂ) A ^ k : ℂˣ) : ℂ) * (∑ i, σ (z i)) / D) →
        ((∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)|) - ε) * D ≤
          Nat.card {i : Fin m // ∃ e ∈ P.coeff.support, z i ^ N =
              ((A ^ ((e - k) * N) : ℂˣ) : ℂ)} := by
  classical
  set S := P.coeff.support
  set ε' := ε / (2 * (S.card + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  choose p₁ hp₁ using fun l => exists_conjugateSum_approx h l hε'
  obtain ⟨C', hC'⟩ := exists_nat_gt (|B| / ε')
  set C := C' + 1
  set N := (2 * C).factorial with hNdef
  set L := ∑ l ∈ S, l.natAbs
  refine ⟨N, Nat.factorial_pos _, max (∑ l ∈ S, p₁ l) (2 * L * N + 1),
    fun r hr A hA m z D hD hm hz ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  set M := Nat.lcm (4 * r) (∏ i, orderOf (z i)) with hMdef
  have : NeZero M := ⟨Nat.lcm_ne_zero (by omega)
    (prod_ne_zero_iff.2 fun i _ => (hz i).orderOf_pos.ne')⟩
  have ha : IsPrimitiveRoot A (2 * (2 * r)) := by rwa [← mul_assoc]
  have hM : 4 * r ∣ M := Nat.dvd_lcm_left _ _
  have hzM : ∀ i, z i ^ M = 1 := fun i => orderOf_dvd_iff_pow_eq_one.1
    ((dvd_prod_of_mem (fun i => orderOf (z i)) (mem_univ i)).trans (Nat.dvd_lcm_right _ _))
  have haM : ∀ l : ℤ, ((A ^ l : ℂˣ) : ℂ) ^ M = 1 := fun l => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
      (hA.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
  have hΦ : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos M)
  have hconj : ∀ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) * D =
      (((A ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) * ∑ i, z i ^ (s : ZMod M).val := fun s => by
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_pow s
    have hσA : Units.map (σ : ℂ →* ℂ) A = A ^ (s : ZMod M).val := by
      ext
      simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_pow_eq_pow_val]
      exact hσ _ (by simpa using haM 1)
    have h' := ht σ
    rw [hσA, eq_div_iff (by exact_mod_cast hD.ne'),
      sum_congr rfl fun i _ => hσ _ (hzM i)] at h'
    exact h'
  set Y : ℤ → Finset (Fin m) := fun l =>
    univ.filter fun i => z i ^ N = ((A ^ ((l - k) * N) : ℂˣ) : ℂ)
  have hY : ∀ l ∈ S, (|(P.coeff l : ℝ)| - 2 * ε') * D ≤ (Y l).card := by
    intro l hl
    have happ := hp₁ l (2 * r)
      (by have := single_le_sum (f := p₁) (fun _ _ => Nat.zero_le _) hl; omega)
      (even_two_mul r) A ha M (by rwa [← mul_assoc])
    have heq : ∑ i, conjugateSum M (z i * ((A ^ (k - l) : ℂˣ) : ℂ)) = (D : ℂ) *
        ∑ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) *
          (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ) := by
      simp only [conjugateSum, mul_pow, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      have he : ((A ^ (k - l) : ℂˣ) : ℂ) ^ (s : ZMod M).val =
          (((A ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) *
            (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast A,
          ← zpow_natCast (A ^ (-l)), ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
        ring_nf
      rw [← sum_mul, he, ← mul_assoc, mul_comm (∑ i, z i ^ _), ← hconj]
      ring
    have hbound : ‖∑ i, conjugateSum M (z i * ((A ^ (k - l) : ℂˣ) : ℂ))‖ ≤
        (M.totient : ℝ) * ((Y l).card + ε' * D) := by
      refine (norm_sum_le_of_le _ (n := fun i => (M.totient : ℝ) *
        ((if i ∈ Y l then 1 else 0) + (C : ℝ)⁻¹)) fun i _ => ?_).trans ?_
      · obtain ⟨h1, h2⟩ := norm_conjugateSum_le
          (show (z i * ((A ^ (k - l) : ℂˣ) : ℂ)) ^ M = 1 by rw [mul_pow, hzM, haM, one_mul]) C
        split_ifs with hi
        · exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
            (le_add_of_nonneg_right (by positivity)))
        · rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          refine h2 fun hpow => hi (mem_filter.2 ⟨mem_univ i, ?_⟩)
          rw [mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast (A ^ (k - l)), ← zpow_mul,
            ← neg_sub, neg_mul, zpow_neg, Units.val_inv_eq_inv_val] at hpow
          exact eq_of_div_eq_one (by rw [div_eq_mul_inv]; exact hpow)
      · rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · simp
        · rw [card_univ, mul_inv_le_iff₀ (by positivity), Fintype.card_fin]
          have hKB : |B| ≤ ε' * (C : ℝ) := by
            rw [div_lt_iff₀ hε'] at hC'
            simp only [C]
            push_cast
            nlinarith
          calc (m : ℝ) ≤ B * D := hm
            _ ≤ ε' * C * D := by gcongr; exact (le_abs_self B).trans hKB
            _ = _ := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD] at hbound
    have hlow := norm_sub_norm_le ((P.coeff l : ℂ) * M.totient)
      (∑ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) *
        (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ))
    rw [norm_sub_rev, norm_mul, Complex.norm_intCast, Complex.norm_natCast] at hlow
    refine le_of_mul_le_mul_right ?_ hΦ
    nlinarith
  have hdisj : (S : Set ℤ).PairwiseDisjoint Y := by
    intro l hl l' hl' hne
    refine disjoint_left.2 fun i hi hi' => hne ?_
    have h := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2
    rw [Units.val_inj] at h
    have h' : A ^ ((l - l') * (N : ℤ)) = 1 := by
      rw [show (l - l') * (N : ℤ) = (l - k) * N - (l' - k) * N by ring, zpow_sub, h, mul_inv_cancel]
    rw [hA.zpow_eq_one_iff_dvd] at h'
    by_contra hne'
    have hpos : (l - l') * (N : ℤ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hne') (by exact_mod_cast Nat.factorial_ne_zero _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hpos) (Int.natAbs_dvd_natAbs.2 h')
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    have h3 : (l - l').natAbs * N ≤ 2 * L * N := Nat.mul_le_mul_right N (by
      have := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) (mem_coe.1 hl)
      have := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) (mem_coe.1 hl')
      omega)
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (univ.filter fun i => ∃ l ∈ S, z i ^ N = ((A ^ ((l - k) * N) : ℂˣ) : ℂ)) = S.biUnion Y by
      ext i; simp [Y], card_biUnion hdisj, Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum hY)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  gcongr
  rw [hε'def, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- Operators of finite order whose normalised traces have a cyclic expansion: the kernel of the
product of the `U ^ N - A ^ ((e - k) * N)` over the exponents `e` of the polynomial has almost the
dimension of the normalisation times the absolute sum of the coefficients. -/
theorem exists_finrank_ker_aeval {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (U : Module.End ℂ V) (D : ℝ), 0 < D → (Module.finrank ℂ V : ℝ) ≤ B * D → IsOfFinOrder U →
        (∀ σ : ℂ ≃+* ℂ, t (2 * r) (Units.map (σ : ℂ →* ℂ) A) =
          ((Units.map (σ : ℂ →* ℂ) A ^ k : ℂˣ) : ℂ) * σ (LinearMap.trace ℂ V U) / D) →
        ((∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)|) - ε) * D ≤
          Module.finrank ℂ (LinearMap.ker (Polynomial.aeval U (∏ e ∈ P.coeff.support,
            (Polynomial.X ^ N - Polynomial.C ((A ^ ((e - k) * N) : ℂˣ) : ℂ))))) := by
  classical
  obtain ⟨N, hN, r₀, hmass⟩ := exists_eigenMass h hε B k
  refine ⟨N, hN, r₀, fun r hr A hA V _ _ _ U D hD hB hU ht => ?_⟩
  obtain ⟨o, ho, hUo⟩ := isOfFinOrder_iff_pow_eq_one.1 hU
  have hss : U.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.2 (by exact_mod_cast ho.ne') :
      (Polynomial.X ^ o - 1 : Polynomial ℂ).Separable).squarefree (by simp [hUo])
  have hint : DirectSum.IsInternal fun μ : U.Eigenvalues => U.eigenspace μ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨U.eigenspaces_iSupIndep.comp Subtype.coe_injective, ?_⟩
    refine le_antisymm le_top (hss.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ => ?_))
    by_cases hμ : U.HasEigenvalue μ
    · exact le_iSup (fun μ : U.Eigenvalues => U.eigenspace μ) ⟨μ, hμ⟩
    · rw [Module.End.hasEigenvalue_iff, not_not] at hμ
      exact hμ.trans_le bot_le
  set b := hint.collectedBasis fun μ : U.Eigenvalues => Module.finBasis ℂ (U.eigenspace μ)
  set z : (Σ μ : U.Eigenvalues, Fin (Module.finrank ℂ (U.eigenspace μ))) → ℂ := fun i => i.1
  have hbz : ∀ i, U (b i) = z i • b i := fun i =>
    Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem _ i)
  have hz : ∀ i, IsOfFinOrder (z i) := fun i => by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, ?_⟩
    have hv := Module.End.HasEigenvector.pow_apply (f := U)
      ⟨Module.End.mem_eigenspace_iff.2 (hbz i), b.ne_zero i⟩ o
    rw [hUo, Module.End.one_apply] at hv
    exact smul_left_injective ℂ (b.ne_zero i) (by simpa using hv.symm)
  have hsum : ∑ i, z i = LinearMap.trace ℂ V U := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    exact sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, hbz]
  set φ := Fintype.equivFin (Σ μ : U.Eigenvalues, Fin (Module.finrank ℂ (U.eigenspace μ)))
  refine le_trans (hmass r hr A hA _ (z ∘ φ.symm) D hD ?_ (fun i => hz _) fun σ => ?_)
    (Nat.cast_le.2 ?_)
  · rwa [← Module.finrank_eq_card_basis b]
  · rw [ht σ, ← hsum, map_sum, ← φ.symm.sum_comp]
    rfl
  set Q := ∏ e ∈ P.coeff.support,
    (Polynomial.X ^ N - Polynomial.C ((A ^ ((e - k) * N) : ℂˣ) : ℂ)) with hQ
  rw [Nat.card_eq_fintype_card]
  have hmem : ∀ i : {i // ∃ e ∈ P.coeff.support,
      (z ∘ φ.symm) i ^ N = ((A ^ ((e - k) * N) : ℂˣ) : ℂ)},
      b (φ.symm i) ∈ LinearMap.ker (Polynomial.aeval U Q) := by
    rintro ⟨i, l, hl, hil⟩
    rw [LinearMap.mem_ker, Module.End.aeval_apply_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hbz _), b.ne_zero _⟩, hQ, Polynomial.eval_prod,
      prod_eq_zero hl (by rw [Function.comp_apply] at hil; simp [hil]), zero_smul]
  have hli : LinearIndependent ℂ fun i : {i // ∃ e ∈ P.coeff.support,
      (z ∘ φ.symm) i ^ N = ((A ^ ((e - k) * N) : ℂˣ) : ℂ)} =>
      (⟨b (φ.symm i), hmem i⟩ : LinearMap.ker (Polynomial.aeval U Q)) :=
    LinearIndependent.of_comp (LinearMap.ker (Polynomial.aeval U Q)).subtype
      (b.linearIndependent.comp _ (φ.symm.injective.comp Subtype.val_injective))
  exact hli.fintype_card_le_finrank

end Canon

end
