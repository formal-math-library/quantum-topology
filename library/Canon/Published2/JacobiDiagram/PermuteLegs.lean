import Canon.Lemmas.Jacobi.Triangle
import Mathlib.RepresentationTheory.Basic

/-!
# The symmetric group acts on diagrams with numbered legs

The connected uni-trivalent graphs whose univalent vertices are a given set of points span, modulo
AS and IHX, the connected part of the space of diagrams on these points.  The permutations of the
points act on it linearly.  For three points this is the action of `S₃` by which Vogel's algebra
`Λ` is defined: `Λ` consists of the elements that every permutation multiplies by its sign.

## Main definition

* `Published2.JacobiDiagram.permuteLegs R L`: the representation of the permutations of the set
  `L` of points on the connected part of the space of diagrams on these points.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi

/-- The **permutation action on connected diagrams with fixed points**: the group of the
permutations of the set `L` of points acts on the connected part of the space of diagrams whose
univalent vertices are these points, modulo AS and IHX.  The permutation `σ` sends the class of a
connected diagram to the class of the same graph, with the same cyclic orders at its trivalent
vertices, whose univalent vertex at the point `l` has been moved to the point `σ l`.

For three points, `L = Fin 3`, this is the action of the symmetric group `S₃` on the space
`A(3 points)conn`, and for `k` points the action of `S_k` on the legs of the fixed diagrams with `k`
legs.

See more: ohtsuki-problems-invariants p.148
See more: cdm-vassiliev-book p.223
Convention: the coefficients are any commutative ring, and the points any set; the sources take the rational numbers and finitely many numbered points. -/
def permuteLegs (R : Type*) [CommRing R] (L : Type*) [DecidableEq L] :
    Representation R (Equiv.Perm L) (connSubmodule R L) where
  toFun σ := (Space.relabelLegs R σ).restrict fun _ hx => Space.relabelLegs_mem_connSubmodule σ hx
  map_one' := LinearMap.ext fun x => Subtype.ext (Space.relabelLegs_refl x.1)
  map_mul' σ τ := LinearMap.ext fun x => Subtype.ext (Space.relabelLegs_relabelLegs τ σ x.1).symm

end Published2.JacobiDiagram
