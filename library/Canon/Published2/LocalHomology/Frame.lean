/-
The local homology of a finite-dimensional real normed space at a point.
-/
import Canon.Lemmas.Links2.SingularHomology.SimplexClass

/-!
# Local homology of a finite-dimensional space at a point

Let `F` be a real normed space of dimension `n`.  The local homology `H_n(F, F ∖ x; R)` at a point
`x` is isomorphic to the ring `R` of coefficients.  An isomorphism is fixed by an ordered basis of
`F`: the generator is the class of a simplex around `x` whose edge vectors from the first vertex are
the vectors of the basis, in this order.  It is the local orientation at `x` which the basis gives.

## Main definitions

* `Published2.LocalHomology.frameIso`: the isomorphism `H_n(F, F ∖ x; R) ≅ R`.
-/

universe u

open CategoryTheory TopCat AlgebraicTopology Module

namespace Published2.LocalHomology

/-- **Local homology at a point.**  For a point `x` of a real normed space `F` of finite dimension
`n`, with an ordered basis `b`, the isomorphism `H_n(F, F ∖ x; R) ≅ R` of `R`-modules that sends the
class of the affine singular `n`-simplex with barycentre `x` and with the edge vectors
`b_1, …, b_n` from its first vertex to the other ones to `1`.

See more: standard textbooks
Convention: the generator of the local homology is the class of a simplex whose edge vectors from the first vertex form the given basis in order; bases of the same orientation give the same generator. -/
noncomputable def frameIso (R : Type u) [CommRing R] {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (b : Basis (Fin n) ℝ F) (x : F) :
    (relativeSingularHomologyFunctor R n).obj (pair (of F) {x}ᶜ) ≅ ModuleCat.of R R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (PairHomotopy.simplexClass R (X := of F)
    {x}ᶜ (SingularSimplex.affine (frameSimplex b x))))
      (PairHomotopy.bijective_smul_simplexClass R b x)).symm.toModuleIso

end Published2.LocalHomology
