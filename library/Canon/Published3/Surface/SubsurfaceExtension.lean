/-
The extension of mapping classes from a subsurface, and the twist about its boundary.
-/
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.Links3.GroupTheory.ExtendFreeAut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Order.Hom.Basic

/-!
# Extending mapping classes from a subsurface

A surface of genus `g` with one boundary circle contains a surface of genus `k` with one boundary
circle for every choice of `k` of its `g` handles. A mapping class of the subsurface extends by the
identity to the whole surface. The mapping classes are given here by their action on the fundamental
group, the free group on `a_0, b_0, …, a_{g-1}, b_{g-1}`, as in `Published3.BoundaryAut`.

## Main definitions

* `Published3.BoundaryAut.stabilise e`: the extension, for the handles chosen by `e`.
* `Published3.BoundaryAut.subsurfaceTwist e`: the Dehn twist about the boundary of the subsurface.
-/

open commutatorElement

namespace Published3.BoundaryAut

variable {k g : ℕ}

/-- The **stabilisation map** of mapping class groups: the extension by the identity of the mapping
classes of a subsurface of genus `k`, written as a homomorphism of automorphism groups of
fundamental groups. The order embedding `e` chooses `k` of the `g` handles of the surface; the
subsurface is a neighbourhood of these handles and of arcs to the base point, and its boundary is
the product of the commutators `[a_i, b_i]` of the chosen handles.

The extension of `φ` acts as `φ` on the generators of the chosen handles. For a generator `x` of
another handle let `p` be the product of the commutators of the chosen handles before it; the loop
`p x p⁻¹` can be moved off the subsurface, and the extension fixes it.

See more: standard notion (stabilisation maps of mapping class groups)
Convention: an automorphism need not fix the boundary word for the formula to make sense; those which do are the mapping classes, and their extensions fix the boundary word too. -/
noncomputable def stabilise (e : Fin k ↪o Fin g) :
    MulAut (FreeGroup (Fin k × Fin 2)) →* MulAut (FreeGroup (Fin g × Fin 2)) :=
  extendFreeAut (e.toEmbedding.prodMap (.refl _)) fun x => Fin.partialProd (Function.extend e
    (fun j => ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) x.1.castSucc

/-- The **Dehn twist about the boundary of a subsurface** of genus `k`, a separating curve, as an
automorphism of the fundamental group: the extension by the identity of the twist about the boundary
circle of the subsurface, which is the conjugation `x ↦ w x w⁻¹` by its boundary word `w`.

See more: standard notion (Dehn twists about separating curves)
Convention: the handles of the subsurface are chosen by `e` as for `BoundaryAut.stabilise`; this is the left twist if `a_i` crosses `b_i` from left to right and paths are composed from left to right. -/
noncomputable def subsurfaceTwist (e : Fin k ↪o Fin g) : MulAut (FreeGroup (Fin g × Fin 2)) :=
  stabilise e (MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord k)))

end Published3.BoundaryAut
