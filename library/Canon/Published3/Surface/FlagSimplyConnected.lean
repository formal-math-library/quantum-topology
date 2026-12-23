/-
Simply connected surfaces given by flags.
-/
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Simply connected surfaces given by flags

A surface cut into vertices, edges and faces is known from its flags and from three involutions,
which pass from a flag to the neighbouring one that differs in the vertex, in the edge or in the
face alone. A closed path on the surface, in general position, gives a closed walk of flags.  The
path shrinks to a point when the walk is made of walks around the vertices, along the edges and
around the faces.

## Main definitions

* `Published3.IsFlagSimplyConnected`: the surface with the given flags is simply connected.
-/

namespace Published3

/-- The surface with the set `Φ` of flags and with the switches `r 0`, `r 1`, `r 2` is **simply
connected**: every closed walk of flags shrinks to a point.  A walk is given by a word `w` in the
free group on three letters, which acts on the flags through the switches; it is closed at the flag
`x` if it leads from `x` back to `x`.  The small closed walks at `x` go along some word `u` to
another flag, then apply two switches `i` and `j` in turn until they are back at that flag, and
return along `u`. They run around one vertex, edge or face, or, for `i = j`, forth and back.  The
surface is simply connected if the small closed walks at `x` generate all closed walks at `x`, for
every flag `x`.

See more: standard notion (P. McMullen and E. Schulte, Abstract Regular Polytopes, 2002)
Convention: the switches may be any three permutations; those of a surface without boundary are involutions that fix no flag, and `r 0` commutes with `r 2`; the set of flags may be infinite, and each component is asked to be simply connected. -/
def IsFlagSimplyConnected {Φ : Type*} (r : Fin 3 → Equiv.Perm Φ) : Prop :=
  ∀ (x : Φ) (w : FreeGroup (Fin 3)), FreeGroup.lift r w x = x →
    w ∈ Subgroup.closure {g | FreeGroup.lift r g x = x ∧
      ∃ (u : FreeGroup (Fin 3)) (i j : Fin 3) (n : ℕ), g = u⁻¹ * (.of i * .of j) ^ n * u}

end Published3
