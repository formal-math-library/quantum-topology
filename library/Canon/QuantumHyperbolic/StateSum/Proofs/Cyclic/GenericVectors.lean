/-
Vectors in general position.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.PathHolonomy
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Vectors in general position

Finitely many pairs of distinct indices with an element of `PSL(2, ℂ)` each leave room for vectors
at the indices such that no vector is parallel to the one at the other end carried back: the
condition on vectors `(1, r p)` is that a product of non-zero polynomials in the `r p` does not
vanish.

## Main results

* `SpineCalculus.exists_vectors_det2_ne_zero`: the vectors.
* `SpineCalculus.exists_vectors_det2_ne_zero_avoiding`: vectors that also avoid given ones.
* `SpineCalculus.PathHolonomy.exists_bracket_ne_zero`: finitely many paths with distinct ends.
-/

noncomputable section

open QuantumHyperbolic MvPolynomial

namespace SpineCalculus

/-- Vectors at the indices of finitely many pairs of distinct indices, none parallel to its
partner moved by the element of the pair, and each avoiding finitely many given non-zero
vectors. -/
theorem exists_vectors_det2_ne_zero_avoiding {X ι κ : Type*} [Finite ι] [Finite κ] (x y : ι → X)
    (hne : ∀ i, x i ≠ y i) (g : ι → PSL2) (z : κ → X) (c : κ → Fin 2 → ℂ) (hc : ∀ k, c k ≠ 0) :
    ∃ u : X → Fin 2 → ℂ, (∀ i, det2 (u (x i)) (moveVec (g i) (u (y i))) ≠ 0) ∧
      ∀ k, det2 (c k) (u (z k)) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let A : ι → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
    (Quotient.out (g i) : Matrix.SpecialLinearGroup (Fin 2) ℂ)
  let p : ι → MvPolynomial X ℂ := fun i => C (A i 1 0) + C (A i 1 1) * .X (y i) -
    .X (x i) * (C (A i 0 0) + C (A i 0 1) * .X (y i))
  have hp : ∀ i, p i ≠ 0 := by
    intro i h
    have hz : ∀ a b : ℂ, A i 1 0 + A i 1 1 * b - a * (A i 0 0 + A i 0 1 * b) = 0 := fun a b => by
      have := congrArg (eval fun z => if z = x i then a else b) h
      simpa [p, (hne i).symm] using this
    have hdet := (Quotient.out (g i) : Matrix.SpecialLinearGroup (Fin 2) ℂ).2
    rw [Matrix.det_fin_two] at hdet
    refine one_ne_zero (α := ℂ) ?_
    linear_combination -hdet + A i 1 1 * (hz 0 0 - hz 1 0) -
      A i 1 0 * (hz 0 1 - hz 1 1 - (hz 0 0 - hz 1 0))
  let q : κ → MvPolynomial X ℂ := fun k => C (c k 0) * .X (z k) - C (c k 1)
  have hq : ∀ k, q k ≠ 0 := by
    intro k h
    have h0 := congrArg (eval fun _ => (0 : ℂ)) h
    have h1 := congrArg (eval fun _ => (1 : ℂ)) h
    simp only [q, map_sub, map_mul, eval_C, eval_X, mul_zero, zero_sub, map_zero, neg_eq_zero,
      mul_one] at h0 h1
    rw [h0, sub_zero] at h1
    refine hc k (funext fun i => ?_)
    fin_cases i <;> assumption
  obtain ⟨r, hr⟩ : ∃ r : X → ℂ, eval r ((∏ i, p i) * ∏ k, q k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => hp i)
      (Finset.prod_ne_zero_iff.2 fun k (_ : k ∈ Finset.univ) => hq k)
      (MvPolynomial.funext fun r => (hall r).trans (map_zero _).symm)
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hr
  refine ⟨fun z => ![1, r z], fun i => ?_, fun k => ?_⟩
  · have hi := hr.1 i (Finset.mem_univ i)
    simp only [p, map_add, map_sub, map_mul, eval_C, eval_X] at hi
    convert hi using 1
    simp only [det2, moveVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · have hk := hr.2 k (Finset.mem_univ k)
    simpa [q, det2] using hk

/-- Vectors at the indices of finitely many pairs of distinct indices, none parallel to its
partner moved by the element of the pair. -/
theorem exists_vectors_det2_ne_zero {X ι : Type*} [Finite ι] (x y : ι → X)
    (hne : ∀ i, x i ≠ y i) (g : ι → PSL2) :
    ∃ u : X → Fin 2 → ℂ, ∀ i, det2 (u (x i)) (moveVec (g i) (u (y i))) ≠ 0 :=
  (exists_vectors_det2_ne_zero_avoiding x y hne g (Empty.elim) (Empty.elim) fun k => k.elim).imp
    fun _ h => h.1

/-- Finitely many paths with distinct ends have non-zero brackets for some vectors of the
points. -/
theorem PathHolonomy.exists_bracket_ne_zero {M ι : Type*} [TopologicalSpace M] [Finite ι]
    (P : PathHolonomy M) (x y : ι → M) (hne : ∀ i, x i ≠ y i) (γ : ∀ i, Path (x i) (y i)) :
    ∃ u : M → Fin 2 → ℂ, ∀ i, P.bracket u (γ i) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_vectors_det2_ne_zero x y hne fun i => P.toFun (γ i)
  exact ⟨u, fun i => pow_ne_zero 2 (hu i)⟩

end SpineCalculus

end
