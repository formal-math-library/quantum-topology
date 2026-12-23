import Canon.Braid.Closure
import Canon.YangBaxter.Invariant

/-!
# Turaev's theorem on the link invariant of an enhanced Yang–Baxter operator: statement

The number that an enhanced Yang–Baxter operator attaches to a braid only depends on the oriented
link obtained by closing the braid.
-/

open scoped Manifold

namespace YangBaxter

namespace EnhancedYangBaxterOperator

/-- Turaev's theorem: let `(R, μ, a, b)` be an enhanced Yang–Baxter operator on a
finite-dimensional complex vector space, and let `β` and `β'` be braids, on `n ≥ 1` and on
`n' ≥ 1` strands. If a closure of `β` and a closure of `β'` are equivalent as oriented links,
then `T (β) = T (β')`: the invariant of a braid is an invariant of the oriented link that the
braid closes to.

Catalogue: qt-thm-turaev-s-yang-baxter-link-invariant-theorem
First proved or stated (we believe): Turaev (1988), The Yang–Baxter equation and invariants of links. -/
theorem invariant_eq_of_isClosure {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : EnhancedYangBaxterOperator V) {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') (β : Braid.BraidGroup n) (β' : Braid.BraidGroup n') {m : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsClosure β L) (hL' : Braid.IsClosure β' L') (h : L.Equivalent L') :
    E.invariant β = E.invariant β' := sorry

end EnhancedYangBaxterOperator

end YangBaxter
