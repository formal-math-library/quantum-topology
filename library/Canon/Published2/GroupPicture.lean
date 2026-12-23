import Canon.CombinatorialMap.Surface
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Spherical pictures over a group presentation

A picture over a group presentation consists of discs on a sphere, one for each use of a relator,
and of arcs between them, labelled by the generators.  It is dual to a spherical diagram over the
presentation, whose faces are labelled by the relators.

## Main definitions

* `Published2.GroupPicture.IsPicture`: a labelled combinatorial map is a spherical picture.
* `Published2.GroupPicture.IsRegionLabelling`: a labelling of the regions by elements of the group.
-/

namespace Published2.GroupPicture

variable {ι D V E F G : Type*} [Finite D]

/-- The cyclic word that one reads in turning once clockwise around the disc of the arc end `d`: the
letters of the arc ends at this disc. -/
noncomputable def discWord (M : CombinatorialMapB D V E F) (label : D → ι × Bool) (d : D) :
    Cycle (ι × Bool) :=
  (Function.periodicOrbit M.rot.symm d).map label

/-- The combinatorial map `M` with the letters `label d` is a **spherical picture** over the group
presentation with the generators `ι` and the relators `R`.  The vertices of `M` are the discs of the
picture, its edges the arcs and its faces the regions.  Each arc is labelled by a generator and by a
direction in which it is crossed.  In turning clockwise around a disc one reads the generator at
every arc that is crossed in its direction, and the inverse of the generator at every other arc.
The two ends of an arc have inverse letters, because they are crossed in opposite directions.  From
a suitable arc on, the word around a disc is a relator or the inverse of a relator.

Original citation: Pride, Identities among relations of group presentations.
See more: Hitchman, The topology of tile invariants, arXiv:1507.02315, Section 2 (before Lemma 2.1)
(after Pride, 1991); Paris, K(π,1) conjecture for Artin groups, arXiv:1211.7339
Convention: the letters `(a, true)` and `(a, false)` are the generator `a` and its inverse; circles without discs are left out, and each component of the picture has a sphere of its own. -/
structure IsPicture (M : CombinatorialMapB D V E F) (label : D → ι × Bool)
    (R : Set (List (ι × Bool))) : Prop where
  eulerChar_eq (c : M.Component) : M.componentEulerChar c = 2
  label_flip (d : D) : label (M.flip d) = ((label d).1, !(label d).2)
  exists_discWord_eq (d : D) : ∃ r ∈ R,
    discWord M label d = r ∨ discWord M label d = FreeGroup.invRev r

/-- The elements `g f` of the group `G` label the regions `f` of a picture over a presentation whose
generators have the values `ν a` in `G`: when one crosses an arc, the label of the region is
multiplied on the right by the value of the letter that one reads.

Original citation: Pride, Identities among relations of group presentations.
See more: Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and
surface-links, arXiv:0902.4277 (after Pride, 1991) -/
def IsRegionLabelling [Group G] (M : CombinatorialMapB D V E F) (label : D → ι × Bool) (ν : ι → G)
    (g : F → G) : Prop :=
  ∀ d, g (M.face (M.flip d)) = g (M.face d) * FreeGroup.lift ν (.mk [label d])

end Published2.GroupPicture
