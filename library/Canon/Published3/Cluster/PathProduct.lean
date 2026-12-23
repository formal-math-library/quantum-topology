import Canon.Cluster.Scattering.Consistent

/-!
# The path-ordered product of a scattering diagram

Along a path that crosses the walls of a scattering diagram transversally the wall-crossing
automorphisms are composed in the order of the crossings. To each degree only finitely many
crossings count, and the path-ordered product is the limit over all degrees.

## Main definition

* `Published3.Cluster.pathProduct`: the path-ordered product along a path.
-/

namespace Published3.Cluster

open _root_.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- The **path-ordered product** of the scattering diagram `𝔇` along the path `γ`, for the quantum
parameter `q`: the composite, in the order of time, of the quantum wall-crossing automorphisms of
the walls that `γ` crosses. It is recorded by its values on monomials: `z ^ m` is mapped to the sum
of the `c ν • z ^ (m + p*(ν))`, where `c ν` is the coefficient of `pathProduct 𝔇 q γ m` at `ν`. This
coefficient is that of the finite composite over the walls that are non-trivial to the order of `ν`.
For `q = 1` it is the path-ordered product of Gross, Hacking, Keel and Kontsevich. When `𝔇` is
consistent it depends only on the end points of `γ`.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: Mandel, Scattering diagrams, theta functions, and refined tropical curve counts (2021), Section 2
Convention: the quantum parameter and the sign of a crossing are those of `Cluster.ScatteringDiagram.IsQuantumConsistent`; the value is meant for paths that are admissible for `𝔇`, smooth immersions of the interval from `0` to `1` that are transversal to the walls and avoid the singular locus. -/
noncomputable def pathProduct (𝔇 : ScatteringDiagram B k) (q : kˣ) (γ : ℝ → ι → ℝ) (m : ι → ℤ) :
    MvPowerSeries ex k :=
  fun ν => Classical.epsilon fun c => ∃ l, 𝔇.IsCrossingList γ ν.degree l ∧
    MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) = c

end Published3.Cluster
