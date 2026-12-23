import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Operators that satisfy the relations of quantum `sl₂`

Operators `e`, `f` that raise and lower a family of subspaces `W m` (`m : ℤ`) by two and whose
commutator on `W m` is `t * (p ^ m - p ^ (-m))`, with `t` non-zero and `p` of infinite order. The
statements cover both the generators of a quantum group on a weight module and a skew derivation
with a q-commutator on the half of a quantum group.
-/

noncomputable section

namespace Canon

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

lemma sub_zpow_neg_eq_zero_iff {p : kˣ} (hp : ¬ IsOfFinOrder p) {z : ℤ} :
    (p ^ z : kˣ) - ((p ^ (-z) : kˣ) : k) = 0 ↔ z = 0 := by
  refine ⟨fun e => ?_, fun e => by simp [e]⟩
  have := injective_zpow_iff_not_isOfFinOrder.2 hp (Units.ext (sub_eq_zero.1 e))
  omega

lemma sub_inv_ne_zero_of_not_isOfFinOrder {p : kˣ} (hp : ¬ IsOfFinOrder p) :
    (p : k) - (p⁻¹ : kˣ) ≠ 0 := by
  simpa using (sub_zpow_neg_eq_zero_iff hp (z := 1)).not.2 one_ne_zero

/-- The hypotheses on a pair of operators: they shift the subspaces by two and their commutator is
the scalar `t * (p ^ m - p ^ (-m))` on the `m`-th subspace. -/
structure IsQuantumSl2Action (p : kˣ) (t : k) (W : ℤ → Submodule k V) (e f : Module.End k V) :
    Prop where
  e_mem : ∀ {m : ℤ} {v : V}, v ∈ W m → e v ∈ W (m + 2)
  f_mem : ∀ {m : ℤ} {v : V}, v ∈ W m → f v ∈ W (m - 2)
  commutator : ∀ {m : ℤ} {v : V}, v ∈ W m →
    e (f v) = f (e v) + (t * ((p ^ m : kˣ) - (p ^ (-m) : kˣ))) • v

namespace IsQuantumSl2Action

variable {p : kˣ} {t : k} {W : ℤ → Submodule k V} {e f : Module.End k V}
  (h : IsQuantumSl2Action p t W e f)

include h

/-- The roles of `e` and `f` can be exchanged. -/
lemma swap : IsQuantumSl2Action p t (fun m => W (-m)) f e where
  e_mem {m v} hv := by
    have := h.f_mem hv
    rwa [show -m - 2 = -(m + 2) by ring] at this
  f_mem {m v} hv := by
    have := h.e_mem hv
    rwa [show -m + 2 = -(m - 2) by ring] at this
  commutator {m v} hv := by
    rw [h.commutator hv, neg_neg]
    module

lemma f_pow_mem {m : ℤ} {v : V} (hv : v ∈ W m) : ∀ n : ℕ, (f ^ n) v ∈ W (m - 2 * n)
  | 0 => by simpa using hv
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have := h.f_mem (f_pow_mem hv n)
    rwa [show m - 2 * (n : ℤ) - 2 = m - 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The commutation of `e` with a power of `f`, cleared of the denominator `p - p⁻¹`. -/
lemma e_f_pow {m : ℤ} {v : V} (hv : v ∈ W m) : ∀ n : ℕ,
    ((p : k) - (p⁻¹ : kˣ)) • e ((f ^ (n + 1)) v) =
      ((p : k) - (p⁻¹ : kˣ)) • (f ^ (n + 1)) (e v) +
        (t * ((p ^ (n + 1 : ℤ) : kˣ) - (p ^ (-(n + 1 : ℤ)) : kˣ)) *
          ((p ^ (m - n) : kˣ) - (p ^ (-(m - n)) : kˣ))) • (f ^ n) v
  | 0 => by
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, h.commutator hv,
      Nat.cast_zero, sub_zero, zpow_one, zpow_neg_one]
    module
  | n + 1 => by
    have ih := congrArg f (e_f_pow hv n)
    simp only [map_smul, map_add, ← Module.End.mul_apply, ← mul_assoc, ← pow_succ'] at ih
    simp only [Module.End.mul_apply] at ih
    rw [pow_succ' f (n + 1), Module.End.mul_apply, h.commutator (h.f_pow_mem hv (n + 1)),
      smul_add, ih, smul_smul, add_assoc, ← add_smul, Module.End.mul_apply]
    congr 2
    · rw [pow_succ', Module.End.mul_apply]
    have hk : (p : k) ≠ 0 := p.ne_zero
    rw [show m - 2 * ((n + 1 : ℕ) : ℤ) = m - n - ((n + 1 : ℤ) + 1) by push_cast; ring,
      show m - ((n + 1 : ℕ) : ℤ) = m - n - 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n + 1 : ℤ) + 1 by push_cast; ring]
    generalize (n + 1 : ℤ) = a
    generalize m - (n : ℤ) = c
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg, zpow_sub₀ hk,
      zpow_add₀ hk, zpow_one]
    field_simp
    ring

variable (hp : ¬ IsOfFinOrder p) (ht : t ≠ 0)

include hp ht

/-- A power of `f` does not kill a non-zero vector killed by `e`, as long as the weight does not
pass the coefficient's zero. -/
lemma eq_zero_of_f_pow_eq_zero {m : ℤ} {v : V} (hv : v ∈ W m) (he : e v = 0) : ∀ n : ℕ,
    (∀ j : ℕ, j < n → m ≠ j) → (f ^ n) v = 0 → v = 0
  | 0, _, hn => by simpa using hn
  | n + 1, hm, hn => by
    refine eq_zero_of_f_pow_eq_zero hv he n (fun j hj => hm j (by omega)) ?_
    have key := h.e_f_pow hv n
    rw [hn, he, map_zero, map_zero, smul_zero, zero_add] at key
    refine (smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero (mul_ne_zero ht ?_) ?_) <;>
      rw [Ne, sub_zpow_neg_eq_zero_iff hp]
    · omega
    · have := hm n (by omega); omega

/-- The weight of a non-zero vector that is killed by `e` and by a power of `f` is non-negative. -/
lemma nonneg_of_e_eq_zero {m : ℤ} {v : V} (hv : v ∈ W m) (he : e v = 0) (h0 : v ≠ 0) {n : ℕ}
    (hn : (f ^ n) v = 0) : 0 ≤ m := by
  by_contra hm
  exact h0 (h.eq_zero_of_f_pow_eq_zero hp ht hv he n (fun j _ => by omega) hn)

/-- For a natural weight `m`, the `m`-th power of `f` is injective on the vectors on which `e` is
nilpotent. -/
lemma eq_zero_of_f_pow_weight_eq_zero : ∀ (s : ℕ) (m : ℕ) {v : V}, v ∈ W m →
    (e ^ s) v = 0 → (f ^ m) v = 0 → v = 0
  | 0, _, _, _, he, _ => by simpa using he
  | s + 1, m, v, hv, he, hf => by
    rw [pow_succ, Module.End.mul_apply] at he
    have hev : e v = 0 := by
      refine eq_zero_of_f_pow_weight_eq_zero s (m + 2) (by simpa using h.e_mem hv) he ?_
      have key := h.e_f_pow hv m
      have hf' : (f ^ (m + 1)) v = 0 := by
        rw [pow_succ', Module.End.mul_apply, hf, map_zero]
      simp only [hf', hf, map_zero, smul_zero, add_zero] at key
      have := (smul_eq_zero.1 key.symm).resolve_left (sub_inv_ne_zero_of_not_isOfFinOrder hp)
      rw [pow_succ' f (m + 1), Module.End.mul_apply, this, map_zero]
    exact h.eq_zero_of_f_pow_eq_zero hp ht hv hev m (fun j hj => by omega) hf

end IsQuantumSl2Action

end Canon
