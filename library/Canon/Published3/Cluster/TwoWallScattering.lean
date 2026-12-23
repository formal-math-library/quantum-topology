import Canon.Published3.Cluster.ElementaryAutomorphism

/-!
# The scattering of two walls

Two full hyperplanes with the functions `(1 + z ^ p*(n₁)) ^ d₁` and `(1 + z ^ p*(n₂)) ^ d₂` are made
a consistent scattering diagram by adding rays between them. The function of such a ray is again a
power `(1 + z ^ p*(n)) ^ c`, for a positive combination `n = a n₁ + b n₂`. Consistency says that the
crossings of the two hyperplanes, in one order, have the same composite as those in the other order
with the crossings of the rays between them, which come by the slope `b / a`.

## Main definitions

* `Published3.Cluster.powerProduct`: the composite of the crossings of walls with such functions.
* `Published3.Cluster.IsTwoWallScattering`: a list of rays completes two walls, up to an order.
-/

namespace Published3.Cluster

open _root_.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} (k : Type*) [CommRing k]
  [Algebra ℚ k] (B : Matrix ι ex ℤ)

/-- The composite of the wall-crossing automorphisms of a list of elements `n` of `N⁺` with
exponents `c`, for the walls in `n^⊥` with the functions `(1 + z ^ p*(n)) ^ c`. The first entry is
applied first. The exponent of the elementary automorphism of `n` is `c` divided by the greatest
number that divides `n`. -/
noncomputable def powerProduct (l : List ((ex →₀ ℕ) × ℕ)) : (ι → ℤ) → MvPowerSeries ex k :=
  l.foldl (fun Θ (x : (ex →₀ ℕ) × ℕ) => crossingComp B
    (elementaryAutomorphism k x.1 ((x.2 : ℚ) / (Finset.univ.gcd ⇑x.1 : ℕ))) Θ) fun _ => 1

/-- The list `l` gives the **rays of the scattering of two walls**, with the functions
`(1 + z ^ p*(n₁)) ^ d₁` and `(1 + z ^ p*(n₂)) ^ d₂`, to the order `N`. An entry `(a, b, c)` of the
list is a ray with the function `(1 + z ^ p*(n)) ^ c`, where `n = a n₁ + b n₂` and `a`, `b` and `c`
are positive integers. The rays are listed by decreasing slope `b / a`, and to the order `N` the
crossing of the first wall followed by that of the second is the crossing of the second wall
followed by those of the rays and that of the first wall.

See more: ghkk-canonical-bases-cluster p.129
See more: ghkk-canonical-bases-cluster p.22
Convention: the case of two walls, all multipliers `1`. The order of a term is the degree of `ν`, for `z ^ (m + p*(ν))`. The crossings are in the order of a path around the origin that crosses the first wall before the second; with the walls exchanged there are no such rays, unless they commute. -/
structure IsTwoWallScattering (n₁ n₂ : ex →₀ ℕ) (d₁ d₂ N : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop where
  /-- The function of a ray is a positive power for a positive combination of `n₁` and `n₂`. -/
  pos : ∀ x ∈ l, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2
  /-- The rays are in the order of decreasing slope. -/
  pairwise_slope : l.Pairwise fun x y => y.2.1 * x.1 ≤ x.2.1 * y.1
  /-- To the order `N` the composites on the two sides of the origin agree. -/
  coeff_eq (m : ι → ℤ) (ν : ex →₀ ℕ) (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (powerProduct k B [(n₁, d₁), (n₂, d₂)] m) =
      MvPowerSeries.coeff ν (powerProduct k B
        ((n₂, d₂) :: l.map (fun x => (x.1 • n₁ + x.2.1 • n₂, x.2.2)) ++ [(n₁, d₁)]) m)

end Published3.Cluster
