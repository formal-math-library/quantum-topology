import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The Farey triangulation of a quotient of the upper half plane

The edges of the Farey tessellation of the upper half plane are the images of the imaginary axis,
the geodesic between `∞` and `0`, under the modular group. A subgroup `Γ` of the modular group
permutes them. Their images in the quotient of the upper half plane by `Γ` are the edges of a
triangulation of the quotient.

## Main definition

* `Published2.Farey.triangulation Γ`: the edges of the triangulation of the quotient by `Γ`.
-/

namespace Published2.Farey

open UpperHalfPlane
open scoped MatrixGroups

/-- The **Farey triangulation** of the quotient of the upper half plane by a subgroup `Γ` of the
modular group, given by the set of its edges. The edges are the images in the quotient of the edges
of the Farey tessellation, which are in turn the images of the imaginary axis under the elements of
the modular group.

See more: standard; fock-goncharov-moduli-local-systems p.164
Convention: the subgroup is given by matrices in SL(2, ℤ); it may have elements of finite order, and then the quotient is an orbifold, in which an edge turned over by `Γ` is folded in two. -/
def triangulation (Γ : Subgroup SL(2, ℤ)) : Set (Set (MulAction.orbitRel.Quotient Γ ℍ)) :=
  Set.range fun g : SL(2, ℤ) => (fun z : ℍ => Quotient.mk _ (g • z)) '' {z | z.re = 0}

end Published2.Farey
