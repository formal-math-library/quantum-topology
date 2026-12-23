import Canon.Anyon.Basic
import Canon.Published3.FusionCategory.PrimeFusionRules

/-!
# Tests for the fusion rules of the prime modular categories of small rank

* There are two rules of rank two, three of rank three, three of rank four and four of rank five.
* Every rule is commutative and associative, has the unit `0` and has dual labels.
* No two of the rules are the same up to the names of the labels, and the rules of the product of
  two Fibonacci categories are none of them.
* The Ising anyons have one of the rules.
-/

namespace Published3.PrimeFusionRulesSanity

/-- The ranks of the twelve rules. -/
theorem map_rank :
    primeModularFusionRules.map (·.1) = [2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5] :=
  rfl

/-- The label `0` is a unit. -/
theorem unit :
    ∀ p ∈ primeModularFusionRules, ∃ h : 0 < p.1, ∀ j l,
      p.2 ⟨0, h⟩ j l = if j = l then 1 else 0 := by
  decide

/-- The product of labels is commutative. -/
theorem comm : ∀ p ∈ primeModularFusionRules, ∀ i j l, p.2 i j l = p.2 j i l := by
  decide

/-- The product of labels is associative. -/
theorem assoc :
    ∀ p ∈ primeModularFusionRules, ∀ i j k l,
      ∑ m, p.2 i j m * p.2 m k l = ∑ m, p.2 j k m * p.2 i m l := by
  decide +kernel

/-- Every label `i` has one dual label, the only one whose product with `i` contains the unit. The
multiplicity of `l` in the product of `i` and `j` is that of `j` in the product of `l` with the
dual of `i`. -/
theorem dual :
    ∀ p ∈ primeModularFusionRules, ∃ h : 0 < p.1, ∀ i, ∃ i',
      (∀ j, p.2 i j ⟨0, h⟩ = if j = i' then 1 else 0) ∧ ∀ j l, p.2 i j l = p.2 i' l j := by
  decide +kernel

/-- A relabelling keeps the sum of all multiplicities and the number of the pairs of a label `i`
and an idempotent label `j` in its square, counted with multiplicity. -/
theorem sum_eq_of_equiv {r s : ℕ} {N : Fin r → Fin r → Fin r → ℕ} {M : Fin s → Fin s → Fin s → ℕ}
    (e : Fin r ≃ Fin s) (he : ∀ i j l, N i j l = M (e i) (e j) (e l)) :
    ∑ i, ∑ j, ∑ l, N i j l = ∑ i, ∑ j, ∑ l, M i j l ∧
      ∑ i, ∑ j, N i i j * N j j j = ∑ i, ∑ j, M i i j * M j j j := by
  simp_rw [he]
  exact ⟨Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j =>
    Fintype.sum_equiv e _ _ fun l => rfl, Fintype.sum_equiv e _ _ fun i =>
    Fintype.sum_equiv e _ _ fun j => rfl⟩

/-- No two of the twelve rules agree up to the names of the labels. -/
theorem pairwise_not_equiv :
    primeModularFusionRules.Pairwise fun p q =>
      ¬ ∃ e : Fin p.1 ≃ Fin q.1, ∀ i j l, p.2 i j l = q.2 (e i) (e j) (e l) := by
  have h : primeModularFusionRules.Pairwise fun p q =>
      ¬ (p.1 = q.1 ∧ ∑ i, ∑ j, ∑ l, p.2 i j l = ∑ i, ∑ j, ∑ l, q.2 i j l ∧
        ∑ i, ∑ j, p.2 i i j * p.2 j j j = ∑ i, ∑ j, q.2 i i j * q.2 j j j) := by
    decide +kernel
  refine h.imp fun h' => ?_
  rintro ⟨e, he⟩
  exact h' ⟨Fin.equiv_iff_eq.1 ⟨e⟩, sum_eq_of_equiv e he⟩

/-- The rules of the product of two Fibonacci categories, which is not prime, are none of the
twelve. -/
theorem fibFib_not_equiv :
    ∀ p ∈ primeModularFusionRules,
      ¬ ∃ e : Fin 4 ≃ Fin p.1, ∀ i j l, FusionRules.fibFib i j l = p.2 (e i) (e j) (e l) := by
  have h : ∀ p ∈ primeModularFusionRules,
      ¬ (4 = p.1 ∧ ∑ i, ∑ j, ∑ l, FusionRules.fibFib i j l = ∑ i, ∑ j, ∑ l, p.2 i j l) := by
    decide +kernel
  rintro p hp ⟨e, he⟩
  exact h p hp ⟨Fin.equiv_iff_eq.1 ⟨e⟩, (sum_eq_of_equiv e he).1⟩

/-- The rules of the Ising anyons `1`, `σ` and `ε` are among the twelve. -/
theorem ising_mem :
    ⟨3, fun i j l => if Anyon.Ising.fusion (![.one, .σ, .ε] i) (![.one, .σ, .ε] j)
      (![.one, .σ, .ε] l) then 1 else 0⟩ ∈ primeModularFusionRules := by
  refine List.mem_iff_get.2 ⟨⟨3, by decide⟩, ?_⟩
  exact congrArg (Sigma.mk 3) (by decide)

end Published3.PrimeFusionRulesSanity
