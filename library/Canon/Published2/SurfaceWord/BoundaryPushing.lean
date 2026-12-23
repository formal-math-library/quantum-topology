/-
The boundary-pushing subgroup of the mapping class group of a bordered surface.
-/
import Canon.Published2.SurfaceWord.Basic

/-!
# Pushing the boundary around the surface

A disc glued to the boundary of a surface of genus `g` with one boundary circle gives a closed
surface with a base point, and the mapping class group of the bordered surface acts on its
fundamental group by `Published2.SurfaceWord.toClosed`.  The mapping classes that act by
conjugations are those that push the boundary circle around the closed surface.

## Main definitions

* `Published2.SurfaceWord.boundaryPushing g`: the boundary-pushing subgroup.
-/

noncomputable section

namespace Published2.SurfaceWord

/-- The **boundary-pushing subgroup** of the mapping class group of a surface of genus `g` with one
boundary circle: the mapping classes that act on the fundamental group of the capped surface by
conjugation with an element.

See more: koberda-santharoubane-quotients-surface-groups-homology p.5
Convention: mapping classes are given by their action on the free fundamental group, as the automorphisms that fix the boundary word, and point pushes of the closed surface by the inner automorphisms of its fundamental group. -/
def boundaryPushing (g : ℕ) : Subgroup (stabilizer g) :=
  (MulAut.conj : SurfaceGroup g →* _).range.comap (toClosed g)

end Published2.SurfaceWord
