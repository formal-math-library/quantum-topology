import Canon.YangBaxter.Invariant.Statements
import Canon.Braid.Markov.Proofs
import Canon.Lemmas.YangBaxter.Markov

/-!
# Turaev's theorem on the link invariant of an enhanced Yang–Baxter operator: proof

The number that an enhanced Yang–Baxter operator attaches to a braid is invariant under the
Markov moves, and by Markov's theorem braids with equivalent closures are related by Markov
moves.
-/

open scoped Manifold

namespace YangBaxter

namespace EnhancedYangBaxterOperator

attribute [local instance 100000] chartedSpaceSelf

/-- **Turaev's theorem.**  Let `(R, μ, a, b)` be an enhanced Yang–Baxter operator on a
finite-dimensional complex vector space, and let `β` and `β'` be braids, on `n ≥ 1` and on
`n' ≥ 1` strands. If a closure of `β` and a closure of `β'` are equivalent as oriented links,
then `T (β) = T (β')`.

Route: the sketch of the source. By Markov's theorem (its Theorem 2.2, here
`Braid.equivalent_closures_iff_markovEquiv_proved`) it suffices to show that `T` does not change
under the braid relations, conjugation and stabilisation. The braid relation is the Yang–Baxter
equation and is built into the representation `YangBaxter.EnhancedYangBaxterOperator.braidRep` of
the braid group. Conjugation is `YangBaxter.EnhancedYangBaxterOperator.invariant_conj`: the trace is
invariant under conjugation and `μ ⊗ μ` passes through a crossing
(`YangBaxter.EnhancedYangBaxterOperator.braidRep_commute_map_μ`). Stabilisation is
`YangBaxter.EnhancedYangBaxterOperator.invariant_stabilise` and
`YangBaxter.EnhancedYangBaxterOperator.invariant_stabilise_inv`, from
`Tr₂ (R^{±1} (id ⊗ μ)) = a^{±1} b id` and the formula for the iterated partial trace
(`YangBaxter.EnhancedYangBaxterOperator.trace_stabilise`). These are assembled in
`YangBaxter.EnhancedYangBaxterOperator.invariant_eq_of_markovEquiv`. No departure. -/
theorem invariant_eq_of_isClosure_proved {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : EnhancedYangBaxterOperator V) {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') (β : Braid.BraidGroup n) (β' : Braid.BraidGroup n') {m : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsClosure β L) (hL' : Braid.IsClosure β' L') (h : L.Equivalent L') :
    E.invariant β = E.invariant β' :=
  E.invariant_eq_of_markovEquiv (x := ⟨n, β⟩) (y := ⟨n', β'⟩)
    ((Braid.equivalent_closures_iff_markovEquiv_proved hn hn' β β' L L' hL hL').mp ⟨rfl, h⟩)

end EnhancedYangBaxterOperator

end YangBaxter
