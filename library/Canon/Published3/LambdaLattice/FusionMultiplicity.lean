import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Published3.LambdaLattice.LevelVertices
import Canon.Published3.LambdaLattice.TwoShift

/-!
# Fusion multiplicities of the principal graph of a λ-lattice

The vertices of the principal graph of a subfactor `N ⊆ M` are simple `N`-`N` and `N`-`M` bimodules,
those of even and those of odd depth. So a vertex of even depth has a product with every vertex. In
the standard λ-lattice of the subfactor the objects are projections of the algebras `A 0 k`, and the
product puts the second projection, shifted by the 2-shift, next to the first.

## Main definition

* `Published3.TracialLattice.fusionMultiplicity L v x w`: the multiplicity of `w` in the product of
  `v` and `x`.
-/

open Module

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

open Classical in
/-- **The fusion multiplicity** of the vertex `w` in the product of the vertices `v` and `x` of the
principal graph of a standard λ-lattice: how often the simple object `w` occurs in `v ⊗ x`.

The depth of `v` is an even number `2 * m`; let `n` be the depth of `x`. If `v` and `x` are given
by the minimal projections `p` of `A 0 (2 * m)` and `q` of `A 0 n`, then `v ⊗ x` is given by the
projection `p * S^m q` of `A 0 (2 * m + n)`, where `S` is the 2-shift. On the same level `w` is
given by a minimal projection `r`, and the multiplicity is the dimension of the space of morphisms
`(p * S^m q) * A 0 (2 * m + n) * r`. It is `0` if `w` does not occur on this level, and if the depth
of `v` is odd, in which case there is no product.

See more: chen-standard-lambda-lattices p.24 ; jones-morrison-snyder-index-5 p.8
Convention: the multiplicity is read off representatives of the three classes of minimal projections; in a standard lattice it does not depend on them, in any other it is the value at the chosen ones. -/
noncomputable def fusionMultiplicity (L : LambdaLattice 𝔄) (v x w : L.PrincipalVertex) : ℕ :=
  if Even v.1 ∧ w ∈ levelVertices L (v.1 + x.1) then
    finrank ℂ (L.corner (v.1 + x.1) (v.2.out.1 * (twoShift L)^[v.1 / 2] x.2.out.1)
      (L.repAt (v.1 + x.1) w))
  else 0

end Published3.TracialLattice
