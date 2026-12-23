import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Chain

/-- An increasing walk (monotone lattice path) on `ℤ²` from `a` to `b`: the sequence of lattice
points it visits, starting at `a`, ending at `b`, each obtained from the previous one by a unit
step right, `(x, y) ↦ (x + 1, y)`, or up, `(x, y) ↦ (x, y + 1)`. The walk from `a` to `a` is
the one-point walk `[a]`; there is no walk from `a` to `b` unless `a ≤ b` in both coordinates.
This is only the increasing walk: the walks in bijection with link states are the smaller set
`DiagonalAvoidingWalk`.
See more: ridout-saint-aubin-temperley-lieb, §2, unnumbered (p. 6).
Catalogue: qt-def-monotone-lattice-path. -/
@[ext]
structure MonotoneLatticePath (a b : ℤ × ℤ) where
  /-- The lattice points visited, in order. -/
  points : List (ℤ × ℤ)
  head?_points : points.head? = some a
  getLast?_points : points.getLast? = some b
  isChain_points : points.IsChain fun p q => q = p + (1, 0) ∨ q = p + (0, 1)

/-- An increasing walk is never above the diagonal when every point `(x, y)` it visits has
`y ≤ x`. This is how the source's condition on walks is read here; touching the diagonal is
allowed.
See more: ridout-saint-aubin-temperley-lieb, §2, unnumbered (p. 6).
Catalogue: qt-def-monotone-lattice-path. -/
def MonotoneLatticePath.NeverAboveDiagonal {a b : ℤ × ℤ} (γ : MonotoneLatticePath a b) :
    Prop :=
  ∀ q ∈ γ.points, q.2 ≤ q.1

/-- The walks on `ℤ²` that are increasing, go from `(0, 0)` to `(n - p, p)` and do not cross the diagonal:
the set that the source puts in bijection with the `(n, p)`-link states. In the source `p` is the
number of links of such a state, so that `n - 2 p` of its `n` points are defects. Not claimed here:
that bijection, or the count.
See more: ridout-saint-aubin-temperley-lieb, §2, unnumbered (p. 6).
Catalogue: qt-def-monotone-lattice-path. -/
def DiagonalAvoidingWalk (n p : ℕ) : Type :=
  {γ : MonotoneLatticePath (0, 0) ((n : ℤ) - p, (p : ℤ)) // γ.NeverAboveDiagonal}
