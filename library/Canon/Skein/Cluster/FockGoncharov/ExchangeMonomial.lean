import Canon.Skein.Cluster.FockGoncharov.Seed

/-!
# The monomials `A⁺_k` and `A⁻_k` of a seed

Let `(Λ, (∗,∗), {e_i}, {d_i})` be a seed, with exchange function `ε_ij = [e_i, e_j] = (e_i, e_j) d_j`,
and let `A_i`, `i ∈ I`, be the cluster `A`-coordinates of its seed `A`-torus. For an index `k` whose
row `ε_k∗` consists of integers, the monomial `∏_j A_j ^ ε_kj`, the pullback `p^* X_k` of the
`X`-coordinate `X_k`, is the quotient of two monomials with exponents in `ℕ`:

* `ClusterEnsemble.LatticeSeed.aPlusMonomial`: `A⁺_k = ∏_{i : ε_ki > 0} A_i ^ ε_ki`;
* `ClusterEnsemble.LatticeSeed.aMinusMonomial`: `A⁻_k = ∏_{i : ε_ki < 0} A_i ^ (-ε_ki)`.

A monomial in the `A`-coordinates is given here by its values: the coordinates are replaced by
the members of an arbitrary family `A : I → M` in a commutative monoid.
-/

noncomputable section

namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)

/-- The integer part `⌊ε_ki⌋` of the entry `ε_ki = [e_k, e_i]` of the exchange function of a
seed. It is `ε_ki` itself when that number is an integer. -/
def rowExponent (k i : I) : ℤ := ⌊s.bracket (s.basis k) (s.basis i)⌋

/-- The monomial `A⁺_k = ∏_{i : ε_ki > 0} A_i ^ ε_ki` of a seed `(Λ, (∗,∗), {e_i}, {d_i})`, for an
index `k` such that every `ε_ki = [e_k, e_i] = (e_k, e_i) d_i` is an integer. The cluster
`A`-coordinates `A_i` are taken as the members of a family `A` in a commutative monoid `M`, and
the monomial is the product in `M` of the powers `A_i ^ ε_ki` over the indices `i` with
`ε_ki > 0`.

See more: fock-goncharov-cluster-ensembles p.17
Convention: the monomial is given by its value at a family `A : I → M` in a commutative monoid; when `ε_ki` is not an integer, which the source excludes, the integer part `⌊ε_ki⌋` takes its place in the exponent of `A_i`. -/
def aPlusMonomial {M : Type*} [CommMonoid M] (k : I) (A : I → M) : M :=
  ∏ i, A i ^ (s.rowExponent k i).toNat

/-- The monomial `A⁻_k = ∏_{i : ε_ki < 0} A_i ^ (-ε_ki)` of a seed `(Λ, (∗,∗), {e_i}, {d_i})`, for
an index `k` such that every `ε_ki = [e_k, e_i] = (e_k, e_i) d_i` is an integer. The cluster
`A`-coordinates `A_i` are taken as the members of a family `A` in a commutative monoid `M`, and
the monomial is the product in `M` of the powers `A_i ^ (-ε_ki)` over the indices `i` with
`ε_ki < 0`.

See more: fock-goncharov-cluster-ensembles p.17
Convention: the monomial is given by its value at a family `A : I → M` in a commutative monoid; when `ε_ki` is not an integer, which the source excludes, the integer part `⌊ε_ki⌋` takes its place in the exponent of `A_i`. -/
def aMinusMonomial {M : Type*} [CommMonoid M] (k : I) (A : I → M) : M :=
  ∏ i, A i ^ (-s.rowExponent k i).toNat

end ClusterEnsemble.LatticeSeed
