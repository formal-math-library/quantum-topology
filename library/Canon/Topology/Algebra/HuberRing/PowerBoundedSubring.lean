import Canon.Topology.Algebra.HuberRing

universe u

/-- The ring `R°` of power-bounded elements of a nonarchimedean topological ring `R`: the `x` such
that `{xⁿ : n ∈ ℕ}` is bounded, i.e. every neighbourhood `U` of `0` contains `V · {xⁿ}` for some
neighbourhood `V` of `0`. The carrier is `powerBounded R`. Scholze–Weinstein state the
definition for a Huber ring `A`. In Scholze's torsion paper `R⁺ = R°` for the affinoid algebras
of a cover.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.8.
See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-def-power-bounded-element.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
def powerBoundedSubring (R : Type u) [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R] :
    Subring R where
  carrier := powerBounded R
  one_mem' := by
    simp only [powerBounded, IsPowerBounded, TopologicalRing.IsBounded, Set.mem_ofPred_eq,
      Set.forall_mem_range]
    exact fun U hU => ⟨U, hU, fun v hv n => by rwa [one_pow, mul_one]⟩
  zero_mem' := by
    simp only [powerBounded, IsPowerBounded, TopologicalRing.IsBounded, Set.mem_ofPred_eq,
      Set.forall_mem_range]
    refine fun U hU => ⟨U, hU, fun v hv n => ?_⟩
    rcases n with _ | n
    · rwa [pow_zero, mul_one]
    · rw [pow_succ, mul_zero, mul_zero]
      exact mem_of_mem_nhds hU
  mul_mem' := by
    intro x y hx hy
    simp only [powerBounded, IsPowerBounded, TopologicalRing.IsBounded, Set.mem_ofPred_eq,
      Set.forall_mem_range] at hx hy ⊢
    intro U hU
    obtain ⟨W, hW, hWy⟩ := hy U hU
    obtain ⟨V, hV, hVx⟩ := hx W hW
    exact ⟨V, hV, fun v hv n => by rw [mul_pow, ← mul_assoc]; exact hWy _ (hVx v hv n) n⟩
  add_mem' := by
    intro x y hx hy
    simp only [powerBounded, IsPowerBounded, TopologicalRing.IsBounded, Set.mem_ofPred_eq,
      Set.forall_mem_range] at hx hy ⊢
    intro U hU
    obtain ⟨U', hU'⟩ := NonarchimedeanRing.is_nonarchimedean U hU
    obtain ⟨W, hW, hWy⟩ := hy U' (U'.isOpen.mem_nhds (zero_mem U'))
    obtain ⟨W', hW'⟩ := NonarchimedeanRing.is_nonarchimedean W hW
    obtain ⟨V, hV, hVx⟩ := hx W' (W'.isOpen.mem_nhds (zero_mem W'))
    refine ⟨V, hV, fun v hv n => hU' ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm _ ((n.choose i : ℕ) : R), ← nsmul_eq_mul]
    exact nsmul_mem (hWy _ (hW' (hVx v hv i)) _) _
  neg_mem' := by
    intro x hx
    simp only [powerBounded, IsPowerBounded, TopologicalRing.IsBounded, Set.mem_ofPred_eq,
      Set.forall_mem_range] at hx ⊢
    intro U hU
    obtain ⟨U', hU'⟩ := NonarchimedeanRing.is_nonarchimedean U hU
    obtain ⟨V, hV, hVx⟩ := hx U' (U'.isOpen.mem_nhds (zero_mem U'))
    refine ⟨V, hV, fun v hv n => hU' ?_⟩
    rw [neg_pow, mul_left_comm]
    rcases neg_one_pow_eq_or R n with h | h <;> rw [h]
    · rw [one_mul]; exact hVx v hv n
    · rw [neg_one_mul]; exact neg_mem (hVx v hv n)
