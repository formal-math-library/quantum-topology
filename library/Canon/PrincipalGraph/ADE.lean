import Canon.PrincipalGraph.Dynkin

/-!
# Simply laced Dynkin diagrams with a given Coxeter number

The diagrams `Aₙ`, `Dₙ`, `E₆`, `E₇` and `E₈` have the Coxeter numbers `n + 1`, `2n - 2`, `12`,
`18` and `30`.

## Main definitions

* `PointedGraph.IsADEDiagram h G`: `G` is, up to the base vertex, such a diagram of Coxeter
  number `h`.
-/

universe u

namespace PointedGraph

/-- The underlying graph of `G` is a simply laced Dynkin diagram of type `A`, `D` or `E` with
Coxeter number `h`: it is `Aₙ` with `n ≥ 1` and `n + 1 = h`, or `Dₙ` with `n ≥ 4` and
`2n - 2 = h`, or `E₆`, `E₇` or `E₈` with `h` equal to `12`, `18` or `30`.

Convention: a diagram of type A, D or E as in the classification on the cited page, hence without loops (the tadpoles there are of a fourth type T, outside this notion), and `Dₙ` from `n = 4` on, as `D₃` is `A₃`.

See more: ostrik-module-categories-weak p.21 -/
def IsADEDiagram {V : Type u} (h : ℕ) (G : PointedGraph V) : Prop :=
  (∃ n, 1 ≤ n ∧ n + 1 = h ∧ G.UnderlyingIsomorphic (dynkinTypeA n)) ∨
    (∃ n, 4 ≤ n ∧ 2 * n - 2 = h ∧ G.UnderlyingIsomorphic (dynkinTypeD n)) ∨
    (h = 12 ∧ G.UnderlyingIsomorphic (dynkinTypeE 6)) ∨
    (h = 18 ∧ G.UnderlyingIsomorphic (dynkinTypeE 7)) ∨
    (h = 30 ∧ G.UnderlyingIsomorphic (dynkinTypeE 8))

end PointedGraph
