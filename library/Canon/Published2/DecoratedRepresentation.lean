/-
Decorated representations of the group of a punctured surface in `SL₂`.
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Decorated representations

The universal cover of a punctured surface has cusps, on which the fundamental group acts.  A
decorated representation is a representation in `SL₂` with a vector at every cusp, and the
determinants of these vectors are its coordinates.  For the holonomy of a hyperbolic structure with
a horocycle at every puncture, they are up to sign Penner's lambda lengths.

## Main definitions

* `Published2.DecoratedRepresentation Γ C K`: the decorated representations of the group `Γ`, with
  the set of cusps `C`, over the field `K`.
* `Published2.DecoratedRepresentation.lambdaLength D c d`: the coordinate of `D` at the geodesic
  from the cusp `c` to the cusp `d`.
* `Published2.DecoratedRepresentation.IsGeneric D e`: the coordinates of `D` at the edges `e` do not
  vanish.
-/

open Matrix
open scoped MatrixGroups

namespace Published2

/-- A *decorated representation* over the field `K`, for the fundamental group `Γ` of a punctured
surface and the set `C` of the cusps of its universal cover: a representation of `Γ` in `SL(2, K)`
and a nonzero vector of `K²` at every cusp, such that a deck transformation `γ` carries the vector
at `c` to the vector at `γ c`, up to sign.

So the vectors over one puncture are determined, up to signs, by one of them, which a loop round
this puncture preserves up to sign.

See more: fock-goncharov-moduli-local-systems p.168
Convention: a twisted local system is a representation once a spin structure is chosen, and its affine flags are vectors up to sign; here signs are chosen and both are allowed in the equivariance.  Wider than the source: the sign at a puncture, fixed there by the spin structure, is free. -/
structure DecoratedRepresentation (Γ C K : Type*) [Group Γ] [MulAction Γ C] [Field K] where
  /-- The representation. -/
  rep : Γ →* SL(2, K)
  /-- The vector at a cusp. -/
  vector : C → Fin 2 → K
  vector_ne_zero : ∀ c, vector c ≠ 0
  vector_smul : ∀ γ c, vector (γ • c) = (rep γ : Matrix (Fin 2) (Fin 2) K) *ᵥ vector c ∨
    vector (γ • c) = -((rep γ : Matrix (Fin 2) (Fin 2) K) *ᵥ vector c)

namespace DecoratedRepresentation

variable {Γ C K : Type*} [Group Γ] [MulAction Γ C] [Field K]

/-- The *lambda length* of the decorated representation `D` at the pair of cusps `(c, d)`: the
determinant of the vectors at `c` and `d`.  It belongs to the arc of the surface that is covered by
the geodesic from `c` to `d`, and its sign depends on the choice of the geodesic and of the signs of
the vectors.

See more: fock-goncharov-moduli-local-systems p.168
Convention: with values in the field, without the absolute value that removes the sign over the real numbers; for a hyperbolic structure that value is `exp (δ / 2)`, without the factor `√2` of `Teichmuller.DecoratedSpace.lambdaLength`. -/
def lambdaLength (D : DecoratedRepresentation Γ C K) (c d : C) : K :=
  det (of ![D.vector c, D.vector d])

/-- The decorated representation `D` is *generic* for an ideal triangulation, given by the set `e`
of the pairs of cusps that are joined by the lifts of its edges: the vectors at the two ends of an
edge are linearly independent.

See more: fock-goncharov-moduli-local-systems p.122
Convention: for `SL₂`, where an affine flag is a nonzero vector, up to sign in the twisted case. -/
def IsGeneric (D : DecoratedRepresentation Γ C K) (e : Set (Sym2 C)) : Prop :=
  ∀ c d, s(c, d) ∈ e → LinearIndependent K ![D.vector c, D.vector d]

end DecoratedRepresentation

end Published2
