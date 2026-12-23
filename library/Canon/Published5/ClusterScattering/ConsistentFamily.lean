import Canon.Cluster.Scattering.Consistent
import Canon.Published5.ClusterScattering.GenericPath
import Canon.Published5.ClusterScattering.InitialWall

/-!
# Consistent families of wall functions

Up to equivalence a scattering diagram is determined by its values at the general points `x` of the
hyperplanes `n₀ ^⊥`: the products of the functions of all walls through `x`.  A family of wall
functions prescribes one power series for every such point, without cutting the hyperplanes into
walls.  It is consistent when its path-ordered product along a generic path depends only on the end
points of the path.

Walls, their quantum wall-crossing automorphisms and path-ordered products are those of
`Canon.Cluster.Scattering.Consistent`.

## Main definitions

* `Published5.Scattering.WallFamily`: the families of wall functions.
* `Published5.Scattering.WallFamily.IsQuantumConsistent`: a family is consistent for a quantum
  parameter.
-/

namespace Published5.Scattering

open Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A **family of wall functions** for fixed data whose form has the matrix `B`, over the ground
ring `k`: the data that determine a scattering diagram up to equivalence.  For every primitive `n₀`
in `N⁺` and every general point `x` of the hyperplane `n₀ ^⊥` it consists of an element `g x` of the
group of `n₀`, which stands for the product over the walls through `x` and is recorded by a power
series with constant term `1` in the monomial of exponent `p*(n₀)`.  To any finite order the
hyperplane is divided into finitely many rational polyhedral cones on which the series is constant.

See more: ghkk-canonical-bases-cluster p.25
See more: ghkk-canonical-bases-cluster p.26
Convention: the coordinates of `Cluster.Wall`; as there, the variable of the series stands for the monomial of exponent `p*(n₀)`, whose degree is `∑ j, n₀ j`, and the form is skew-symmetric and satisfies the Injectivity Assumption; the series are given at all `n` and `x`, and only those at a primitive `n` and a general point `x` of `n ^⊥` matter. -/
structure WallFamily (B : Matrix ι ex ℤ) (k : Type*) [CommRing k] where
  /-- The wall function at the point `x` of the hyperplane `n ^⊥`. -/
  series :
    (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k
  /-- The form of the fixed data is skew-symmetric. -/
  skew : ∀ i j : ex, B i j = -B j i
  /-- The Injectivity Assumption: `p*` is injective on `N_uf = ℤ ^ ex`. -/
  injective : Function.Injective B.mulVec
  /-- The wall functions have constant term `1`. -/
  series_constantCoeff : ∀ n x, PowerSeries.constantCoeff (series n x) = 1
  /-- To the order `N` the wall function is constant on the cones into which finitely many integral
  covectors divide the hyperplane `n ^⊥`. -/
  finite_cones : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ N : ℕ, ∃ S : Finset (ι → ℤ),
    ∀ x ∈ wallHyperplane n, ∀ y ∈ wallHyperplane n, IsGeneral x → IsGeneral y →
      (∀ a ∈ S, 0 ≤ intPairing a x ↔ 0 ≤ intPairing a y) → ∀ j ≤ N,
        PowerSeries.coeff j (series n x) = PowerSeries.coeff j (series n y)

namespace WallFamily

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The wall that a path crosses at the point `x` of the hyperplane `n ^⊥`: the whole hyperplane,
with the function of the family at `x`. -/
def wall (F : WallFamily B k) (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1) (x : ι → ℝ) : Wall B k :=
  hyperplaneWall F.skew F.injective n hn (F.series n x) (F.series_constantCoeff n x)

/-- The list `l` enumerates, in the order of time, the pairs of a time `t` strictly between `0` and
`1` at which the path `γ` lies on the hyperplane `n ^⊥` of a primitive `n` in `N⁺` of degree at most
`N`, and of the wall that it crosses there. -/
def IsCrossingList (F : WallFamily B k) (γ : ℝ → ι → ℝ) (N : ℕ) (l : List (ℝ × Wall B k)) :
    Prop :=
  l.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a : ℝ × Wall B k, a ∈ l ↔ 0 < a.1 ∧ a.1 < 1 ∧
    ∃ n hn, n.degree ≤ N ∧ γ a.1 ∈ wallHyperplane n ∧ a.2 = F.wall n hn (γ a.1)

/-- A family of wall functions is **consistent as a quantum scattering diagram**, for the quantum
parameter `q`, when modulo each degree the path-ordered product of its quantum wall-crossing
automorphisms along a path that is generic for all rational hyperplanes depends only on the end
points of the path: for two such paths with the same end points, the images of every monomial
`z ^ m` under the two products have the same coefficient at every `X ^ ν`, which is that of the
product over the hyperplanes `n ^⊥` with `n` of at most the degree of `ν`.

See more: ghkk-canonical-bases-cluster p.20
See more: ghkk-canonical-bases-cluster p.21
See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
Convention: the elements of the walls lie in the group of the graded Lie algebra of the quantum torus, in the sense of Remark 1.7 of the first source; they act by the wall-crossing automorphisms of `Cluster.ScatteringDiagram.IsQuantumConsistent` with its parameter `q`, which for `q = 1` are those of the first source with multipliers `1`; paths are generic for all rational hyperplanes, as a family has values at general points only. -/
def IsQuantumConsistent [DecidableEq ι] (F : WallFamily B k) (q : kˣ) : Prop :=
  ∀ γ γ' : ℝ → ι → ℝ, IsGenericPath (rationalHyperplanes ι) γ →
    IsGenericPath (rationalHyperplanes ι) γ' → γ 0 = γ' 0 → γ 1 = γ' 1 →
    ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
      F.IsCrossingList γ ν.degree l → F.IsCrossingList γ' ν.degree l' → ∀ m : ι → ℤ,
        MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
          MvPowerSeries.coeff ν (pathOrderedProduct q γ' l' m)

end WallFamily

end Published5.Scattering
