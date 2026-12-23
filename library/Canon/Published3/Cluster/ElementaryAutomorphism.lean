import Canon.Cluster.Scattering.Consistent
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Elementary wall-crossing automorphisms

The scattering diagram of a seed is equivalent to one whose walls have functions of the form
`(1 + z ^ p*(n)) ^ c`. The automorphisms of such walls are the building blocks of all path-ordered
products.

## Main definition

* `Published3.Cluster.elementaryAutomorphism k n c`: the automorphism of the function
  `(1 + z ^ p*(n)) ^ c`.
-/

namespace Published3.Cluster

open Classical in
/-- The **elementary wall-crossing automorphism** of an element `n` of `N⁺` and an exponent `c`: it
sends the monomial `z ^ m` to `z ^ m * (1 + z ^ p*(n)) ^ (c * ⟨n, m⟩)`. For a primitive `n` it is
the automorphism of the function `f = (1 + z ^ p*(n)) ^ c`, which sends `z ^ m` to
`z ^ m * f ^ ⟨n, m⟩`.

The automorphism is given by the series by which it multiplies the monomials: the coefficient of the
series for `z ^ m` at `ν` is the coefficient of the image of `z ^ m` at `z ^ (m + p*(ν))`.

See more: ghkk-canonical-bases-cluster p.19
See more: ghkk-canonical-bases-cluster p.22
Convention: an automorphism that multiplies each `z ^ m` by a series is given by these series, in the variables `z ^ p*(e_j)`; all multipliers are `1`; `c` is in any binomial ring, such as `ℤ`, with the binomial series as power; for `n = g n₀`, `n₀` primitive, the function of the wall is `(1 + z ^ p*(n)) ^ (g c)`; for `n = 0`, not in `N⁺`, it is the identity. -/
noncomputable def elementaryAutomorphism {ι R : Type*} [Fintype ι] {ex : Finset ι} [CommRing R]
    [BinomialRing R] (k : Type*) [CommRing k] [Algebra R k] (n : ex →₀ ℕ) (c : R) (m : ι → ℤ) :
    MvPowerSeries ex k :=
  if n = 0 then 1
  else (PowerSeries.binomialSeries k (c * _root_.Cluster.wallHeight n m)).subst
    (MvPowerSeries.monomial n (1 : k))

end Published3.Cluster
