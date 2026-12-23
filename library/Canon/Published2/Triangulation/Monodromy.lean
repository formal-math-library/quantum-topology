import Canon.Lemmas.Links2.GroupTheory.CyclicHom
import Canon.Lemmas.Links2.Triangulation.DualPairing
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The modular group and the darts of a triangulated surface

The darts of a triangulated surface are the sides of its triangles. The modular group is the free
product of a cyclic group of order two and a cyclic group of order three. It acts on the darts: the
generator of order two goes across the edge, and the generator of order three turns the triangle.
The stabiliser of a dart is a subgroup of the modular group that determines the triangulation, up to
an isomorphism, when the surface is connected.

## Main definitions

* `Published2.Triangulation.monodromy Δ`: the action of the modular group on the darts of `Δ`.
* `Published2.Triangulation.mapSubgroup Δ d`: the stabiliser of the dart `d`.
-/

noncomputable section

namespace Published2.Triangulation

open Monoid

variable (Δ : CombinatorialTriangulation)

/-- The **monodromy action** of the modular group, the free product of cyclic groups of orders two
and three, on the darts of a triangulation, the sides of its triangles. The generator of order two
exchanges the two sides that lie on the same edge, and the generator of order three carries a side
to the next side of the same triangle.

See more: standard textbooks
Convention: the sides of a triangle are listed counterclockwise; a side on the boundary is fixed by the generator of order two. -/
def monodromy : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
    Equiv.Perm (Δ.Face × Fin 3) :=
  Coprod.lift
    (cyclicHom 2 (dualPairing_involutive Δ).toPerm (by
      ext1 d
      exact dualPairing_involutive Δ d))
    (cyclicHom 3 Δ.dualRotation (by
      ext1 d
      exact Prod.ext rfl ((by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) d.2)))

/-- The **map subgroup** of a triangulation with a chosen dart `d`: the elements of the modular
group that fix `d`.

See more: standard textbooks -/
def mapSubgroup (d : Δ.Face × Fin 3) :
    Subgroup (Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :=
  (MulAction.stabilizer (Equiv.Perm (Δ.Face × Fin 3)) d).comap (monodromy Δ)

end Published2.Triangulation
