import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Homogeneous
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The top stratum of Chebyshev polynomials in a quantum torus

Let `f` be additive on exponents with `f g = 0`, and let `x` be `z^g + z^(-g)` up to monomials on
which `f` is negative. Then the Chebyshev polynomial of the first kind `Tₙ(x)`, normalised by
`Tₙ(z + z⁻¹) = zⁿ + z⁻ⁿ`, is `z^(n g) + z^(-n g)` up to such monomials: on the top stratum only
the two extreme monomials survive. Top strata multiply, and the exponents of a pointed expansion
with a given top stratum lie in it.

## Main results

* `Canon.QuantumSeed.mul_sub_mul_mem`
* `Canon.QuantumSeed.aeval_chebyshevC_sub_mem`
* `Canon.QuantumSeed.mul_mem_span_lt_union`
* `Canon.QuantumSeed.aeval_chebyshevC_mem_span_lt_union`
* `Canon.QuantumSeed.IsPointedExpansion.exponent_mem`
-/

namespace Canon.QuantumSeed

open Submodule Polynomial Matrix
open scoped Pointwise

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : QuantumSeed v F ex} {f : (ι → ℤ) →+ ℤ}

/-- The product of two elements agrees with the product of their top strata up to lower
monomials. -/
theorem mul_sub_mul_mem {x x₀ y y₀ : F} {a b : ℤ}
    (hx : x - x₀ ∈ span k (S.M '' {α | f α < a})) (hx₀ : x₀ ∈ span k (S.M '' {α | f α ≤ a}))
    (hy : y - y₀ ∈ span k (S.M '' {α | f α < b})) (hy₀ : y₀ ∈ span k (S.M '' {α | f α ≤ b})) :
    x * y - x₀ * y₀ ∈ span k (S.M '' {α | f α < a + b}) := by
  have hle : span k (S.M '' {α | f α < b}) ≤ span k (S.M '' {α | f α ≤ b}) :=
    span_image_mono fun α (h : f α < b) => (le_of_lt h : f α ≤ b)
  rw [show x * y - x₀ * y₀ = (x - x₀) * (y - y₀ + y₀) + x₀ * (y - y₀) by
    rw [sub_add_cancel, sub_mul, mul_sub]; abel]
  refine add_mem (mul_mem_span_image ?_ hx (add_mem (hle hy) hy₀)) (mul_mem_span_image ?_ hx₀ hy)
  · intro α (hα : f α < a) β (hβ : f β ≤ b)
    simp only [Set.mem_ofPred_eq, map_add]
    omega
  · intro α (hα : f α ≤ a) β (hβ : f β < b)
    simp only [Set.mem_ofPred_eq, map_add]
    omega

/-- **Top stratum of `Tₙ`.** The Chebyshev polynomial in an element with top stratum
`z^g + z^(-g)` has top stratum `z^(n g) + z^(-n g)`. -/
theorem aeval_chebyshevC_sub_mem {g : ι → ℤ} (hg : f g = 0) {x : F}
    (hx : x - (S.M g + S.M (-g)) ∈ span k (S.M '' {α | f α < 0})) :
    ∀ n : ℕ, aeval x (Chebyshev.C k n) - (S.M ((n : ℤ) • g) + S.M (-((n : ℤ) • g))) ∈
      span k (S.M '' {α | f α < 0}) := by
  have hmem : ∀ m : ℤ, S.M (m • g) + S.M (-(m • g)) ∈ span k (S.M '' {α | f α ≤ 0}) := fun m =>
    have h : f (m • g) = 0 := by rw [map_zsmul, hg, smul_zero]
    add_mem (M_mem_span_image (show f (m • g) ≤ 0 from h.le))
      (M_mem_span_image (show f (-(m • g)) ≤ 0 by rw [map_neg, h, neg_zero]))
  suffices ∀ n : ℕ,
      (aeval x (Chebyshev.C k n) - (S.M ((n : ℤ) • g) + S.M (-((n : ℤ) • g))) ∈
        span k (S.M '' {α | f α < 0})) ∧
      (aeval x (Chebyshev.C k ((n + 1 : ℕ) : ℤ)) -
          (S.M (((n + 1 : ℕ) : ℤ) • g) + S.M (-(((n + 1 : ℕ) : ℤ) • g))) ∈
        span k (S.M '' {α | f α < 0})) from fun n => (this n).1
  intro n
  induction n with
  | zero => exact ⟨by simp [S.M_zero, one_add_one_eq_two, map_ofNat], by simpa using hx⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := mul_sub_mul_mem hx (by simpa using hmem 1) ih.2 (hmem _)
    rw [add_zero] at h
    have hu := S.M_ne_zero g
    have hprod : (S.M g + S.M (-g)) *
          (S.M (((n + 1 : ℕ) : ℤ) • g) + S.M (-(((n + 1 : ℕ) : ℤ) • g))) =
        (S.M (((n + 1 + 1 : ℕ) : ℤ) • g) + S.M (-(((n + 1 + 1 : ℕ) : ℤ) • g))) +
          (S.M ((n : ℤ) • g) + S.M (-((n : ℤ) • g))) := by
      rw [show (-g) = (-1 : ℤ) • g by simp]
      simp only [← neg_smul, M_zsmul, add_mul, mul_add, Nat.cast_add, Nat.cast_one]
      simp only [← zpow_add₀ hu, ← zpow_one_add₀ hu]
      ring_nf
      abel
    rw [hprod] at h
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two,
      map_sub, map_mul, aeval_X, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
    convert sub_mem h ih.1 using 1
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]
    abel

/-- The exponents on the top strata of two factors add up to those of the product. -/
theorem mul_mem_span_lt_union {T T' : Set (ι → ℤ)} {a b : ℤ} (hT : ∀ α ∈ T, f α ≤ a)
    (hT' : ∀ β ∈ T', f β ≤ b) {x y : F} (hx : x ∈ span k (S.M '' ({α | f α < a} ∪ T)))
    (hy : y ∈ span k (S.M '' ({α | f α < b} ∪ T'))) :
    x * y ∈ span k (S.M '' ({α | f α < a + b} ∪ (T + T'))) := by
  refine mul_mem_span_image (fun α hα β hβ => ?_) hx hy
  rcases hα with hα | hα <;> rcases hβ with hβ | hβ
  · refine Or.inl ?_
    simp only [Set.mem_ofPred_eq, map_add] at hα hβ ⊢
    omega
  · refine Or.inl ?_
    have := hT' β hβ
    simp only [Set.mem_ofPred_eq, map_add] at hα ⊢
    omega
  · refine Or.inl ?_
    have := hT α hα
    simp only [Set.mem_ofPred_eq, map_add] at hβ ⊢
    omega
  · exact Or.inr (Set.add_mem_add hα hβ)

/-- The exponents of `Tₙ(x)` on the top stratum are `n g` and `-n g`. -/
theorem aeval_chebyshevC_mem_span_lt_union {g : ι → ℤ} (hg : f g = 0) {x : F}
    (hx : x - (S.M g + S.M (-g)) ∈ span k (S.M '' {α | f α < 0})) (n : ℕ) :
    aeval x (Chebyshev.C k n) ∈
      span k (S.M '' ({α | f α < 0} ∪ {(n : ℤ) • g, -((n : ℤ) • g)})) := by
  rw [← sub_add_cancel (aeval x (Chebyshev.C k n))
    (S.M ((n : ℤ) • g) + S.M (-((n : ℤ) • g)))]
  exact add_mem (span_image_mono Set.subset_union_left (aeval_chebyshevC_sub_mem hg hx n))
    (add_mem (M_mem_span_image (Or.inr (Or.inl rfl))) (M_mem_span_image (Or.inr (Or.inr rfl))))

/-- An element whose monomials have exponents in `T` has in its pointed expansion only exponents
in `T`. -/
theorem IsPointedExpansion.exponent_mem {m : ι → ℤ} {P : (ex →₀ ℕ) → LaurentPolynomial ℤ} {x : F}
    {T : Set (ι → ℤ)} (h : S.IsPointedExpansion m P x) (hx : x ∈ span k (S.M '' T)) {n : ex →₀ ℕ}
    (hn : LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) ≠ 0) :
    m + seriesExponent S.B n ∈ T := by
  classical
  obtain ⟨-, s, hs, hf⟩ := h
  by_contra hT
  refine hn ?_
  have hns : n ∈ s := by_contra fun h' => hn (by rw [hs n h', map_zero])
  let c : (ex →₀ ℕ) → k := fun l => LaurentPolynomial.eval₂ (Int.castRingHom k) v (P l) *
    ((v ^ S.pairing m (seriesExponent S.B l) : kˣ) : k)
  have hxc : x = Finsupp.linearCombination k S.M
      (∑ l ∈ s, Finsupp.single (m + seriesExponent S.B l) (c l)) := by
    simp [hf, c, S.M_mul_M, smul_smul]
  have hmem := (Finsupp.mem_span_image_iff_linearCombination k).1 hx
  obtain ⟨d, hd, hdx⟩ := hmem
  have hval := congrArg (fun z => z (m + seriesExponent S.B n))
    (S.linearIndependent_M (hdx.trans hxc))
  simp only [Finsupp.notMem_support_iff.1 fun h' => hT ((Finsupp.mem_supported k d).1 hd h'),
    Finsupp.finsetSum_apply] at hval
  rw [Finset.sum_eq_single n (fun l _ hl => ?_) fun h' => absurd hns h', Finsupp.single_eq_same]
    at hval
  · exact (Units.mul_left_eq_zero _).1 hval.symm
  · exact Finsupp.single_eq_of_ne fun e => hl (S.seriesExponent_injective (add_left_cancel e)).symm

end Canon.QuantumSeed
