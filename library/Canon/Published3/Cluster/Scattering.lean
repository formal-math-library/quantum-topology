/-
Initial walls, general points and generic paths.
-/
import Canon.Lemmas.Cluster.Scattering.Cells

/-!
# Initial walls, general points and generic paths

A cluster scattering diagram is built from the initial walls of its seed. Its path-ordered products
are taken along paths that cross the walls transversally and at general points. A generic path does
so for all rational hyperplanes, and can be used for every scattering diagram. Consistent diagrams
are defined in `Canon.Cluster.Scattering.Consistent`, and the function of a diagram at a general
point in `Canon.Published3.Cluster.WallCrossing`.

## Main definitions

* `Published3.Cluster.initialWall`: the initial wall of an exchangeable index.
* `Published3.Cluster.IsGeneral`: general points.
* `Published3.Cluster.IsGenericPath`: generic paths.
-/

open scoped ContDiff

namespace Published3.Cluster

open _root_.Cluster (Wall intPairing)

variable {ι : Type*} [Fintype ι]

/-- The initial wall of the exchangeable index `j` in the scattering diagram of a seed with the
exchange matrix `B`: its support is the whole hyperplane `e_j^⊥`, and its wall function is `1 + X`,
where `X` is the monomial of exponent `p*(e_j)`, the column `j` of `B`.

See more: ghkk-canonical-bases-cluster p.21 -/
noncomputable def initialWall {ex : Finset ι} {k : Type*} [CommRing k] {B : Matrix ι ex ℤ}
    (skew : ∀ i l : ex, B i l = -B l i) (injective : Function.Injective B.mulVec) (j : ex) :
    Wall B k :=
  _root_.Cluster.initialWall skew injective j

/-- A point `x` of `M_ℝ` is **general** when there is at most one rational hyperplane through it:
the covectors with integer coordinates that vanish at `x`, apart from `0`, all have the same
hyperplane.

See more: ghkk-canonical-bases-cluster p.21 -/
def IsGeneral (x : ι → ℝ) : Prop :=
  ∀ c c' : ι → ℤ, c ≠ 0 → c' ≠ 0 → intPairing c x = 0 → intPairing c' x = 0 →
    {y : ι → ℝ | intPairing c y = 0} = {y : ι → ℝ | intPairing c' y = 0}

/-- A path `γ` in `M_ℝ`, over the times from `0` to `1`, is **generic** when it is a smooth
immersion through general points, its end points lie on no rational hyperplane, and it crosses every
rational hyperplane transversally. Path-ordered products along a generic path are defined for all
scattering diagrams.

See more: standard textbooks
See more: ghkk-canonical-bases-cluster p.20
See more: ghkk-canonical-bases-cluster p.21
Convention: the source asks of a path what one diagram needs; here the walls of the diagram are replaced by all rational hyperplanes. -/
def IsGenericPath (γ : ℝ → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0 ∧ IsGeneral (γ t)) ∧
    ∀ c : ι → ℤ, c ≠ 0 → intPairing c (γ 0) ≠ 0 ∧ intPairing c (γ 1) ≠ 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, intPairing c (γ t) = 0 → intPairing c (deriv γ t) ≠ 0

end Published3.Cluster
