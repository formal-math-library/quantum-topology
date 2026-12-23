/-
The opposite of a decorated surface.
-/
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Links2.DecoratedSurface.PositiveLoop

/-!
# The opposite of a decorated surface

A decorated surface carries base points, framed signed coloured points, a cohomology class of the
complement of these points and a Lagrangian subspace. When the orientation of the surface is
reversed, the signs of the marked points are reversed as well, and their framing vectors stay. So a
ribbon that ends at an outgoing surface ends in the same way at the opposite surface, when this is
taken as an incoming one.

## Main definitions

* `Published2.DecoratedSurface.oppositePoint p`: the marked point `p` on the surface with the
  opposite orientation, with the opposite sign and the same framing vector.
* `Published2.DecoratedSurface.opposite S`: the opposite of the decorated surface `S`.
-/

noncomputable section

namespace Published2.DecoratedSurface

open AlgebraicTopology BordismB CGP

variable {r : ℕ}

/-- The **opposite of a marked point** of the surface `S`: the same point, on the surface `S` with
the opposite orientation, with the opposite sign, the same tangent vector and the same colour.

The source asks for the opposite vector too. It orients the end of a ribbon as a part of the boundary
of the ribbon, so that a vertical ribbon has opposite vectors at its two ends. In `CGP.CobordismGraph`
a ribbon has the same framing, minus the vector of the marked point, at incoming and outgoing ends.
Therefore the vector stays here when an outgoing end is read as an incoming one.

See more: bcgp-non-semisimple-tqft p.10
Convention: the tangent vector is kept, where the source reverses it, because `CGP.CobordismGraph` compares it with the framing of the ribbon in the same way at both ends of a cobordism. -/
def oppositePoint {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    MarkedPoint r S.reverse where
  pt := p.pt
  positive := !p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

/-- The opposites of marked points are at the same places. -/
theorem pt_image_oppositePoint {S : ClosedOrientedManifold 2} (P : Set (MarkedPoint r S)) :
    MarkedPoint.pt (S := S.reverse) '' (oppositePoint '' P) = MarkedPoint.pt (S := S) '' P :=
  Set.image_image _ _ _

/-- The **opposite**, or negative, of the decorated surface `S`: the surface with the opposite
orientation, with the same base points, the opposites of the marked points, the same cohomology
class and the same Lagrangian subspace. The marked points keep their tangent vectors, as explained at
`Published2.DecoratedSurface.oppositePoint`.

The marked points stay where they are, so the class is a class of the same complement. The meridian
of a marked point on which its value is the degree of the colour is also the same curve: it turns in
the positive sense around a negative point and in the negative sense around a positive one, and the
sense and the sign change together.

See more: bcgp-non-semisimple-tqft p.10
Convention: the tangent vectors of the marked points are kept, where the source reverses them, as in `Published2.DecoratedSurface.oppositePoint`. -/
def opposite (S : CGP.DecoratedSurface r) : CGP.DecoratedSurface r where
  surface := S.surface.reverse
  lagrangian := S.lagrangian
  isLagrangian := S.isLagrangian.reverse
  numComponentsB := S.numComponentsB
  base := S.base
  existsUnique_base := S.existsUnique_base
  marks := oppositePoint '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]
  base_notMem i h := S.base_notMem i ((pt_image_oppositePoint S.marks).subset h)
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (.inclusion (Set.compl_subset_compl.2 (pt_image_oppositePoint S.marks).superset))
    (by exact fun _ h => h) S.cohomologyClass
  exists_loop := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, γ, hγ, hval⟩ := S.exists_loop p hp
    have hPQ := pt_image_oppositePoint S.marks
    refine ⟨_, γ.symm.map (ContinuousMap.inclusion (Set.compl_subset_compl.2 hPQ.subset)).continuous,
      hγ.symm.map_of_eq hPQ.symm _ fun _ => rfl, ?_⟩
    refine (relativeCohomology.evalLoop_map _ _ _ _).trans
      ((relativeCohomology.evalLoop_symm _ γ S.cohomologyClass).trans ?_)
    rw [hval]
    cases h : p.positive <;> simp [oppositePoint, h]

end Published2.DecoratedSurface

end
