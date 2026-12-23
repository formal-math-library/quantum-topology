/-
An interval marked in the boundary of a surface.
-/
import Canon.FactorizationHomology.Collar

/-!
# Marked boundary intervals

Discs are attached to a surface along an interval chosen in its boundary or at one of its punctures.
This makes the factorization homology of the surface a module category over that of the disc.

## Main definition

* `Published2.BoundaryInterval S`: the marked intervals of the oriented surface `S`, given by their
  collars.
-/

universe u

open CategoryTheory FactorizationHomology

namespace Published2

/-- An **interval marked in the boundary** of an oriented surface, or at a puncture of it.  The
boundary that contains the interval is not part of `S`, and the interval is given by a collar: an
oriented embedding of the plane in `S` for which the interval is the end `x = +∞` of the plane.
Nothing of `S` lies beyond the interval or beyond its two ends.

See more: bzbj-integrating-quantum-groups p.8
See more: bzbj-integrating-quantum-groups p.34
See more: cooke-excision-skein-categories p.33
Convention: the interval is given by its collar, and two collars of one interval are different elements of this type. -/
structure BoundaryInterval (S : FactorizationHomology.Surface.{u} false) where
  /-- The collar of the interval. -/
  collar : FactorizationHomology.Surface.plane.{u} false ⟶ S
  /-- The collar is closed in the surface away from the end `x = -∞` of the plane. -/
  isProperAtEnd : FactorizationHomology.Surface.IsProperAtEnd collar

end Published2
