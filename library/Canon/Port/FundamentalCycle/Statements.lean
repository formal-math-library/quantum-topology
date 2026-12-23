/-
Fundamental cycles of closed oriented topological manifolds: statement.
-/
import Canon.TopManifold.Closed
import Canon.TopManifold.OrientationFundamentalCycle

/-!
# Existence of fundamental cycles

## Main statements

* `PortFundamentalCycle.exists_orientationFundamentalCycle`: a closed oriented topological
  manifold of positive dimension has a fundamental cycle.
-/

universe u

namespace PortFundamentalCycle

/-- **Every closed oriented manifold has a fundamental cycle.**  If `M` is a closed topological
manifold of dimension `n ≥ 1` and `o` is an orientation of it, then some singular `n`-chain of
`M` with integer coefficients is a cycle whose class has at every point `x` the image `o_x` in
`H_n(M, M ∖ {x})`.

Catalogue: qt-thm-w-port-exists-isfundamentalcycle -/
theorem exists_orientationFundamentalCycle {n : ℕ} (hn : 1 ≤ n) {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold n M) (o : TopManifold.ROrientation ℤ n M) :
    Nonempty (TopManifold.OrientationFundamentalCycle o) :=
  sorry

end PortFundamentalCycle
