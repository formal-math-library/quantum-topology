import Canon.Lemmas.Cluster.EulerDerivation
import Mathlib.Data.Matrix.Mul

/-!
# The Lie algebra of the wall-crossing automorphisms

The fixed data of a seed give a lattice `N` with a skew-symmetric form, the dual lattice `M` of
exponents and the map `p*`, which sends `n` to `{n, ·}`. Each `n` gives a derivation of the ring of
Laurent polynomials `k[M]`, and the bracket of two of them is given by the form.

## Main definition

* `Published3.Cluster.wallDerivation k B n`: the derivation `z ^ p*(n) ∂_n`.
-/

namespace Published3.Cluster

open AddMonoidAlgebra Matrix

/-- The **log derivation `z ^ p*(n) ∂_n`** of the ring `k[M]` of Laurent polynomials, for an element
`n` of `N_uf` and the seed with the exchange matrix `B`: it sends the monomial `z ^ m` to
`⟨n, m⟩ z ^ (m + p*(n))`, where `p*(n) = B n` and `⟨n, m⟩ = ∑ j, n j * m j`. For `n` in `N⁺` these
derivations span the Lie algebra of the group of wall-crossing automorphisms.

See more: ghkk-canonical-bases-cluster p.18
Convention: fixed data of skew-symmetric type, with all multipliers `1`, so that `M = M° = ℤ ^ ι` and `B i j = {e j, e i}`; the ring of Laurent polynomials stands for the completed ring of the source, and `k` is any commutative ring. -/
noncomputable def wallDerivation {ι : Type*} {ex : Finset ι} (k : Type*) [CommRing k]
    (B : Matrix ι ex ℤ) (n : ex → ℤ) :
    Derivation k (AddMonoidAlgebra k (ι → ℤ)) (AddMonoidAlgebra k (ι → ℤ)) :=
  single (B *ᵥ n) (1 : k) • eulerDerivation
    (∑ j : ex, n j • (Int.castAddHom k).comp (Pi.evalAddMonoidHom (fun _ => ℤ) (j : ι)))

end Published3.Cluster
