import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.FrozenShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TopStratum

/-!
# Quotients by frozen monomials

An element with a pointed expansion at `m` is non-zero and commutes with a frozen monomial `z^f`
up to the power of `v` of `m` and `f`. So when the powers of `v` are distinct, its quotient by
`z^f` with opposite powers of `v` on the two sides is unique: the Weyl shift by `-f`.

## Main statements

* `Canon.QuantumSeed.IsPointedExpansion.eq_weylShift_of_mul_M`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] {S : QuantumSeed v F ex} {m f₀ : ι → ℤ}
  {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {θ : F}

/-- An element with a pointed expansion is not zero. -/
lemma IsPointedExpansion.ne_zero (h : S.IsPointedExpansion m P θ) : θ ≠ 0 := by
  rintro rfl
  have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
  exact h.exponent_mem (T := ∅) (Submodule.zero_mem _) (n := 0) (by simp [h.1])

/-- When the powers of `v` are distinct, two of them agree on a non-zero element only if equal. -/
lemma zpow_smul_cancel (S : QuantumSeed v F ex) (hv : Function.Injective fun n : ℤ => v ^ n)
    {z : F} (hz : z ≠ 0) {a b : ℤ}
    (h : ((v ^ a : kˣ) : k) • z = ((v ^ b : kˣ) : k) • z) : a = b := by
  have h1 : ((v ^ a : kˣ) : k) • S.M 0 = ((v ^ b : kˣ) : k) • S.M 0 := by
    rw [Algebra.smul_def, Algebra.smul_def] at h ⊢
    rw [mul_right_cancel₀ hz h]
  exact hv (Units.ext (S.linearIndependent_M.smul_left_injective 0 h1))

/-- An element with a pointed expansion at `m` commutes with a frozen monomial up to a power. -/
lemma IsPointedExpansion.mul_M_frozen (hf : ∀ j ∈ ex, f₀ j = 0)
    (h : S.IsPointedExpansion m P θ) :
    θ * S.M f₀ = ((v ^ (2 * S.pairing m f₀) : kˣ) : k) • (S.M f₀ * θ) := by
  obtain ⟨-, s, -, rfl⟩ := h
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h0 : S.pairing (seriesExponent S.B n) f₀ = 0 := by
    rw [S.pairing_comm, neg_eq_zero]
    exact seriesPairing_frozen hf n
  rw [smul_mul_assoc, mul_smul_comm, smul_comm (((v ^ (2 * S.pairing m f₀) : kˣ) : k)), S.M_mul_M,
    smul_mul_assoc, mul_smul_comm, smul_comm (((v ^ (2 * S.pairing m f₀) : kˣ) : k)),
    S.M_mul_comm (m + seriesExponent S.B n) f₀, pairing_add_left, h0, add_zero]

/-- The quotient of an element pointed at `m` by a frozen monomial, with opposite powers of `v` on
the two sides, is the Weyl shift by the opposite exponent. -/
theorem IsPointedExpansion.eq_weylShift_of_mul_M (hv : Function.Injective fun n : ℤ => v ^ n)
    (hf : ∀ j ∈ ex, f₀ j = 0) (h : S.IsPointedExpansion m P θ) {x : F} {s : ℤ}
    (h₁ : x * S.M f₀ = ((v ^ s : kˣ) : k) • θ)
    (h₂ : S.M f₀ * x = ((v ^ (-s) : kˣ) : k) • θ) :
    x = ((v ^ (-S.pairing (-f₀) m) : kˣ) : k) • (S.M (-f₀) * θ) := by
  have hs : S.pairing m f₀ = s := by
    have e : ((v ^ s : kˣ) : k) • (S.M f₀ * θ) =
        ((v ^ (-s + 2 * S.pairing m f₀) : kˣ) : k) • (S.M f₀ * θ) := by
      rw [← mul_smul_comm, ← h₁, ← mul_assoc, h₂, smul_mul_assoc, h.mul_M_frozen hf,
        units_zpow_smul_smul]
    have := S.zpow_smul_cancel hv (mul_ne_zero (S.toricFrame.M_ne_zero f₀) h.ne_zero) e
    omega
  have hp : S.pairing (-f₀) m = s := by
    rw [S.pairing_comm, pairing_neg_right, neg_neg, hs]
  rw [hp, ← mul_smul_comm, ← h₂, ← mul_assoc, S.M_mul_M, neg_add_cancel, S.pairing_comm,
    pairing_neg_right, pairing_self, neg_zero, neg_zero, units_zpow_zero_smul,
    show S.M 0 = 1 from S.toricFrame.M_zero, one_mul]

end Canon.QuantumSeed
