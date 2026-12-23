import Canon.Lemmas.Links2.QuantumLoop.CurrentRelations
import Canon.Published2.QuantumLoop.Currents
import Canon.QuantumGroup.CartanSlTwo
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the relations between currents

* The elements `φ^±_{i,k}` and `x^±_{i,k}` of the quantum loop algebra satisfy the relations, and
  they are universal with them.
* The two-dimensional evaluation representation of the quantum loop algebra of `sl(2)`.
* Commuting currents: the relations leave only constant Cartan currents.
-/

namespace Published2.QuantumLoop.CurrentsSanity

open QuantumGroup

section Universal

open QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The elements `φ^±_{i,k}` and `x^±_{i,k}` of the quantum loop algebra satisfy the relations. -/
theorem currentRelations_generators :
    CurrentRelations C q (fun s i k => toLoop C q (phi C q s i k))
      fun s i k => toLoop C q (x C q s i k) :=
  currentRelations_phiGen_xgen

/-- For `q_i` of infinite order, families of elements of an algebra with the relations are the same
thing as algebra maps out of the quantum loop algebra. -/
theorem currentRelations_iff (hq : ∀ i, ¬ IsOfFinOrder (q ^ C.d i)) {A : Type*} [Ring A]
    [Algebra ℂ A] (ψ x' : ℤˣ → I → ℤ → A) :
    CurrentRelations C q ψ x' ↔ ∃! ρ : QuantumLoop C q →ₐ[ℂ] A,
      (∀ s i k, ρ (toLoop C q (phi C q s i k)) = ψ s i k) ∧
        ∀ s i k, ρ (toLoop C q (x C q s i k)) = x' s i k := by
  refine ⟨fun h => h.existsUnique_algHom hq, fun ⟨ρ, h, _⟩ => ?_⟩
  have := (currentRelations_generators (C := C) (q := q)).map ρ
  simpa only [h.1, h.2] using this

end Universal

section Evaluation

variable {K : Type*} [Field K] (q a : Kˣ)

/-- The first diagonal entry of the Cartan currents of the evaluation representation: the
coefficients of the expansions of `(q - q⁻¹ a z⁻¹) / (1 - a z⁻¹)` at `z = ∞` and `z = 0`. -/
def evalEntry (s : ℤˣ) (k : ℤ) : K :=
  if (s : ℤ) * k < 0 then 0 else if k = 0 then ((q ^ (s : ℤ) : Kˣ) : K)
  else ((s : ℤ) : K) * ((q : K) - (q⁻¹ : Kˣ)) * ((a ^ k : Kˣ) : K)

/-- The Cartan currents of the evaluation representation. -/
def evalCartan (s : ℤˣ) (_ : Fin 1) (k : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![evalEntry q a s k, 0; 0, evalEntry q⁻¹ a s k]

/-- The currents `x^±_k = a ^ k` times a matrix unit. -/
def evalRoot (s : ℤˣ) (_ : Fin 1) (k : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if s = 1 then !![0, ((a ^ k : Kˣ) : K); 0, 0] else !![0, 0; ((a ^ k : Kˣ) : K), 0]

variable {q}

/-- The exchange of the entries. -/
theorem evalEntry_exchange (s : ℤˣ) (k : ℤ) :
    evalEntry q a s (k + 1) - q ^ 2 * evalEntry q⁻¹ a s (k + 1) =
      a * (q ^ 2 * evalEntry q a s k - evalEntry q⁻¹ a s k) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have ha : (a : K) ≠ 0 := a.ne_zero
  have h4 : ((a ^ (k + 1) : Kˣ) : K) = ((a ^ k : Kˣ) : K) * a := by
    rw [zpow_add_one, Units.val_mul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rcases lt_trichotomy k (-1) with hk | rfl | hk
    · simp [evalEntry, show k < 0 by omega, show k + 1 < 0 by omega]
    · simp [evalEntry]
      field_simp
      simp
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp [evalEntry]
        field_simp
        ring
      · simp [evalEntry, show ¬ k < 0 by omega, show ¬ k + 1 < 0 by omega, hk0,
          show k + 1 ≠ 0 by omega, h4]
        ring
  · rcases lt_trichotomy k 0 with hk | rfl | hk
    · rcases eq_or_ne k (-1) with rfl | hk1
      · simp [evalEntry]
        field_simp
        ring
      · simp [evalEntry, show ¬ 0 < k by omega, show ¬ -1 < k by omega, show k ≠ 0 by omega,
          show k + 1 ≠ 0 by omega, h4]
        ring
    · simp [evalEntry]
      field_simp
      simp
    · simp [evalEntry, hk, show -1 < k by omega]

/-- The evaluation representation of dimension two of the quantum loop algebra of `sl(2)`. -/
theorem currentRelations_eval (hq : (q : K) - (q⁻¹ : Kˣ) ≠ 0) :
    CurrentRelations CartanDatum.slTwo q (evalCartan q a) (evalRoot a) where
  psi_eq_zero i h := by
    rw [evalCartan, evalEntry, evalEntry, if_pos h, if_pos h]
    exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  psi_zero_mul s i := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [evalCartan, evalEntry, Matrix.one_fin_two]
  psi_comm s t i j k l := by
    simp [evalCartan, Commute, SemiconjBy, mul_comm]
  psi_x ε s i j k l := by
    have hq0 : (q : K) ≠ 0 := q.ne_zero
    have h1 : CartanDatum.slTwo.cartan i j = 2 := by
      rw [Subsingleton.elim j i, CartanDatum.cartan_diag]
    have h2 : CartanDatum.slTwo.d i = 1 := rfl
    have h3 : ((a ^ (l + 1) : Kˣ) : K) = ((a ^ l : Kˣ) : K) * a := by
      rw [zpow_add_one, Units.val_mul]
    have e := evalEntry_exchange (q := q) a ε k
    rw [h1, h2, pow_one]
    rcases Int.units_eq_one_or s with rfl | rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [evalCartan, evalRoot, -Units.val_zpow_eq_zpow_val, h3]
      linear_combination ((a ^ l : Kˣ) : K) * e
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [evalCartan, evalRoot, -Units.val_zpow_eq_zpow_val, h3]
      have hq2 : ((q : K) ^ 2)⁻¹ * (q : K) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hq0)
      linear_combination -((q : K) ^ 2)⁻¹ * ((a ^ l : Kˣ) : K) * e - ((a ^ l : Kˣ) : K) *
        (a * evalEntry q a ε k + evalEntry q⁻¹ a ε (k + 1)) * hq2
  x_x s i j k l := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [evalRoot]
  commutator i k l := by
    have h2 : CartanDatum.slTwo.d i = 1 := rfl
    have h3 : ∀ p : Kˣ, evalEntry p a 1 (k + l) - evalEntry p a (-1) (k + l) =
        ((p : K) - (p⁻¹ : Kˣ)) * ((a ^ (k + l) : Kˣ) : K) := fun p => by
      rcases lt_trichotomy (k + l) 0 with h | h | h
      · simp [evalEntry, h, h.ne, show ¬ -l < k by omega]
        ring
      · simp [evalEntry, h]
      · simp [evalEntry, h.not_gt, h.ne', show -l < k by omega]
    have h4 : (a : K) ^ (k + l) = (a : K) ^ k * (a : K) ^ l := zpow_add₀ a.ne_zero k l
    rw [Units.val_inv_eq_inv_val] at hq
    rw [h2, pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalCartan, evalRoot, h3, h4]
    · rw [inv_mul_cancel_left₀ hq]
    · rw [← neg_sub (q : K), neg_mul, mul_neg, inv_mul_cancel_left₀ hq, mul_comm]
  commute_of_ne h := absurd (Subsingleton.elim _ _) h
  serre s i j h := absurd (Subsingleton.elim _ _) h

end Evaluation

section Commutative

variable {K : Type*} [Field K]

/-- Two geometric families of scalars have the exchange relation exactly for `t = 1` or opposite
ratios. -/
theorem exchangeRelation_zpow_iff (t : K) (a b : Kˣ) :
    ExchangeRelation t (fun k => ((a ^ k : Kˣ) : K)) (fun k => ((b ^ k : Kˣ) : K)) ↔
      t = 1 ∨ (b : K) = -a := by
  have key : ∀ k l : ℤ, ((a ^ (k + 1) : Kˣ) : K) * ((b ^ l : Kˣ) : K) -
      t * (((b ^ l : Kˣ) : K) * ((a ^ (k + 1) : Kˣ) : K)) -
      (t * (((a ^ k : Kˣ) : K) * ((b ^ (l + 1) : Kˣ) : K)) -
        ((b ^ (l + 1) : Kˣ) : K) * ((a ^ k : Kˣ) : K)) =
      ((a ^ k : Kˣ) : K) * ((b ^ l : Kˣ) : K) * ((1 - t) * (a + b)) := fun k l => by
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul]
    ring
  refine ⟨fun h => ?_, fun h k l => sub_eq_zero.1 ((key k l).trans ?_)⟩
  · have e := (key 0 0).symm.trans (sub_eq_zero.2 (h 0 0))
    rw [zpow_zero, zpow_zero, Units.val_one, one_mul, one_mul, mul_eq_zero] at e
    exact e.imp (fun h => (sub_eq_zero.1 h).symm) fun h => (neg_eq_of_add_eq_zero_right h).symm
  · rcases h with rfl | h
    · simp
    · simp [h]

/-- Scalars have the commutator relation exactly if both Cartan currents agree, or `v = v⁻¹`. -/
theorem commutatorRelation_line_iff (v : Kˣ) (ψ x : ℤˣ → ℤ → K) :
    CommutatorRelation v ψ x ↔ v = v⁻¹ ∨ ψ 1 = ψ (-1) := by
  have key : ∀ k l : ℤ, x 1 k * x (-1) l - x (-1) l * x 1 k = 0 := fun k l => by ring
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hv => funext fun k => ?_
    have e := (key k 0).symm.trans (h k 0)
    rw [add_zero, smul_eq_mul] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left
      (inv_ne_zero fun h => hv (Units.ext (sub_eq_zero.1 h))))
  · rintro (h | h) k l
    · rw [key, ← h, sub_self, inv_zero, zero_smul]
    · rw [key, h, sub_self, smul_zero]

/-- **One-dimensional representations.**  On a line the root currents of the quantum loop algebra of
`sl(2)` vanish and both Cartan currents are the same constant `c = ±1`. -/
theorem currentRelations_line_iff {q : Kˣ} (hq : q ^ 2 ≠ 1) (ψ x : ℤˣ → Fin 1 → ℤ → K) :
    CurrentRelations CartanDatum.slTwo q ψ x ↔
      x = 0 ∧ ∃ c : K, c ^ 2 = 1 ∧ ∀ s i k, ψ s i k = if k = 0 then c else 0 := by
  have hd : ∀ i, CartanDatum.slTwo.d i = 1 := fun _ => rfl
  have hC : ∀ i j, CartanDatum.slTwo.cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim j i, CartanDatum.cartan_diag]
  constructor
  · intro h
    have hψ : ∀ i, ψ 1 i 0 ≠ 0 := fun i h0 => by
      have e := h.psi_zero_mul 1 i
      rw [h0, zero_mul] at e
      exact zero_ne_one e
    have ht : ∀ s : ℤˣ, (((q ^ 1) ^ ((s : ℤ) * 2) : Kˣ) : K) ≠ 1 := fun s hs => hq <| by
      rw [Units.val_eq_one, pow_one] at hs
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact_mod_cast hs
      · rw [← inv_eq_one]
        exact_mod_cast hs
    have hx : x = 0 := by
      funext s i l
      have e := h.psi_x 1 s i i (-1) l
      rw [neg_add_cancel, h.psi_eq_zero (s := 1) (k := -1) i (by simp), hd, hC, zero_mul, mul_zero,
        smul_zero, sub_zero, smul_eq_mul, mul_comm (x s i l), ← one_sub_mul, ← mul_assoc,
        mul_eq_zero, mul_eq_zero, sub_eq_zero] at e
      exact (e.resolve_left fun e => e.elim (fun e => ht s e.symm) (hψ i))
    have hv : (q : K) - (q⁻¹ : Kˣ) ≠ 0 := fun e => hq <| by
      rw [sq, ← eq_inv_iff_mul_eq_one]
      exact Units.ext (sub_eq_zero.1 e)
    have hc : ∀ k, ψ 1 0 k = ψ (-1) 0 k := fun k => by
      have e := h.commutator 0 k 0
      simp only [hx, Pi.zero_apply, mul_zero, sub_zero, hd, pow_one, add_zero, smul_eq_mul] at e
      exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left (inv_ne_zero hv))
    have h0 : ∀ k, k ≠ 0 → ψ 1 0 k = 0 := fun k hk => by
      rcases lt_or_gt_of_ne hk with hk | hk
      · exact h.psi_eq_zero 0 (by simpa using hk)
      · rw [hc, h.psi_eq_zero 0 (by simpa using hk)]
    refine ⟨hx, ψ 1 0 0, ?_, fun s i k => ?_⟩
    · have e := h.psi_zero_mul 1 0
      rwa [← hc, ← sq] at e
    · rw [Subsingleton.elim i 0, show ψ s 0 k = ψ 1 0 k by
        rcases Int.units_eq_one_or s with rfl | rfl
        exacts [rfl, (hc k).symm]]
      split_ifs with hk
      exacts [by rw [hk], h0 k hk]
  · rintro ⟨rfl, c, hc, hψ⟩
    refine ⟨fun i h => ?_, fun s i => ?_, fun s t i j k l => Commute.all _ _,
      fun ε s i j k l => by simp, fun s i j k l => by simp, fun i k l => ?_,
      fun h => absurd (Subsingleton.elim _ _) h, fun s i j h => absurd (Subsingleton.elim _ _) h⟩
    · rw [hψ, if_neg]
      rintro rfl
      simp at h
    · rw [hψ, hψ, if_pos rfl, ← sq, hc]
    · simp [hψ]

end Commutative

section Serre

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] (v : Kˣ) (x y : ℤ → A)

/-- The Drinfeld–Serre sum for `a_ij = 0` is a commutator. -/
theorem serreSum_one (k l : ℤ) : serreSum v x y ![k] l = y l * x k - x k * y l := by
  simp [serreSum, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

/-- The Drinfeld–Serre sum for `a_ij = -1`. -/
theorem serreSum_two (k k' l : ℤ) : serreSum v x y ![k, k'] l =
    (y l * x k * x k' - ((v : K) + (v⁻¹ : Kˣ)) • (x k * y l * x k') + x k * x k' * y l) +
      (y l * x k' * x k - ((v : K) + (v⁻¹ : Kˣ)) • (x k' * y l * x k) + x k' * x k * y l) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [serreSum, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Finset.sum_range_succ, qBinomial, sub_eq_add_neg, ← neg_smul, add_comm (v⁻¹ : K), mul_assoc]

end Serre

section Rational

/-- Geometric families of rational numbers with the ratios `2` and `-2`. -/
theorem exchangeRelation_rat :
    ExchangeRelation (3 : ℚ) (fun k => (2 : ℚ) ^ k) fun k => (-2 : ℚ) ^ k := fun k l => by
  beta_reduce
  rw [zpow_add_one₀ two_ne_zero, zpow_add_one₀ (neg_ne_zero.2 two_ne_zero), smul_eq_mul, smul_eq_mul]
  ring

/-- Scalars commute, so equal Cartan currents satisfy the commutator relation with any scalars. -/
theorem commutatorRelation_rat :
    CommutatorRelation (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ _ => (5 : ℚ))
      fun s _ => ((s : ℤ) : ℚ) := fun k l => by
  simp

/-- Different Cartan currents do not satisfy the commutator relation with scalars. -/
theorem not_commutatorRelation_rat :
    ¬ CommutatorRelation (Units.mk0 (2 : ℚ) two_ne_zero) (fun s _ => ((s : ℤ) : ℚ))
      fun s _ => ((s : ℤ) : ℚ) := fun h => by
  have e := h 0 0
  norm_num at e

/-- A value of the Drinfeld–Serre sum: `2 (1 - (v + v⁻¹) + 1) = -1` for `v = 2`. -/
theorem serreSum_rat :
    serreSum (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => (1 : ℚ)) (fun _ => 1) ![0, 0] 0 = -1 := by
  rw [serreSum_two]
  norm_num

/-- The evaluation representation at `a = 1` for `q = 2`, with rational matrices. -/
theorem currentRelations_rat :
    CurrentRelations CartanDatum.slTwo (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun s _ k => if (s : ℤ) * k < 0 then (0 : Matrix (Fin 2) (Fin 2) ℚ)
        else if k = 0 then !![2 ^ (s : ℤ), 0; 0, 2 ^ (-(s : ℤ))]
        else !![(s : ℤ) * (3 / 2), 0; 0, -((s : ℤ) * (3 / 2))])
      fun s _ _ => if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] := by
  have h := currentRelations_eval (q := Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num)
  convert h using 1
  · funext s i k
    rw [evalCartan, evalEntry, evalEntry]
    split_ifs with h1 h2
    · exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
    · simp
    · norm_num
  · funext s i k
    simp [evalRoot]

end Rational

end Published2.QuantumLoop.CurrentsSanity
