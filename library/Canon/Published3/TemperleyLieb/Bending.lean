/-
Bending strands of Temperley–Lieb diagrams: the bijection between diagrams whose boundary has the
same number of points in all, and its linear extension, the duality isomorphism between morphism
spaces of the Temperley–Lieb category.
-/
import Canon.TemperleyLieb.Category

namespace Published3.TemperleyLieb

open CategoryTheory TemperleyLiebB

variable {a b c d : ℕ}

/-- The boundary points of a strip with `a` bottom and `b` top points, numbered counterclockwise
from the bottom left corner: the bottom points from left to right, then the top points from right
to left. -/
def boundaryEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

/-- The number of a boundary point is its position along the boundary. -/
theorem val_boundaryEquiv (x : Fin a ⊕ Fin b) : (boundaryEquiv a b x : ℕ) = boundaryPos x := by
  rcases x with i | j
  · simp [boundaryEquiv, boundaryPos]
  · simp only [boundaryEquiv, boundaryPos, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Fin.revPerm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_rev]
    omega

/-- The boundary points of a strip with `a` bottom and `b` top points as the boundary points of a
strip with `c` bottom and `d` top points, for `a + b = c + d`: points are carried from one edge to
the other around the right end of the strip, and their order along the boundary stays. -/
def bendPoints (h : a + b = c + d) : Fin a ⊕ Fin b ≃ Fin c ⊕ Fin d :=
  (boundaryEquiv a b).trans ((finCongr h).trans (boundaryEquiv c d).symm)

/-- Bending does not change the position of a point along the boundary. -/
theorem boundaryPos_bendPoints (h : a + b = c + d) (x : Fin a ⊕ Fin b) :
    boundaryPos (bendPoints h x) = boundaryPos x := by
  rw [← val_boundaryEquiv, ← val_boundaryEquiv]
  simp [bendPoints]

/-- A pairing of boundary points is crossingless exactly when the bent pairing is. -/
theorem isDiagram_conj_bendPoints (h : a + b = c + d) (f : Fin a ⊕ Fin b → Fin a ⊕ Fin b) :
    IsDiagram f ↔ IsDiagram ((bendPoints h).conj f) := by
  simp only [IsDiagram, ← (bendPoints h).forall_congr_right, Equiv.conj_apply,
    Equiv.symm_apply_apply, boundaryPos_bendPoints, EmbeddingLike.apply_eq_iff_eq, ne_eq]

/-- **Bending** of Temperley–Lieb diagrams: for `a + b = c + d`, a diagram with `a` points on the
bottom and `b` points on the top of the strip is redrawn with `c` points on the bottom and `d` on
the top, by carrying ends of strands around the right end of the strip. The order of the points
along the boundary of the strip and their pairing do not change. In particular diagrams on `n`
strands correspond to the crossingless matchings of `2 n` points on one line, the `(2 n, n)`-link
states: for `a = 0` and `c = d = n` the first `n` points of the line stay on top, and the last `n`
become the bottom points, in the reverse order. Bending `2 n` points on the top around the left end
gives the half turn of the result.

See more: ridout-saint-aubin-temperley-lieb p.6
See more: kuperberg-spiders p.6
Convention: the first source passes from `n` and `n` points to `2 n` points on one edge, the second divides the points of a circle into two segments; here any numbers of points are allowed, and ends move around the right end of the strip. -/
def bend (h : a + b = c + d) : Diagram a b ≃ Diagram c d :=
  (bendPoints h).conj.subtypeEquiv (isDiagram_conj_bendPoints h)

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The **duality isomorphism** `Hom(a, b) ≅ Hom(c, d)` of the Temperley–Lieb category, for
`a + b = c + d`: bending, extended linearly to formal combinations of diagrams. For `a = 0` and
`c = d = n` it is the isomorphism of `Hom(0, 2 n)` with the space of endomorphisms of `n`.

See more: kuperberg-spiders p.6
Convention: the webs with `a + b` end points of the source are the morphisms from `a` to `b` and also those from `c` to `d`; the points are carried around the right end of the strip, without signs, and the loop value `δ` plays no role. -/
noncomputable def bendHom (h : a + b = c + d) :
    (TLCat.obj k δ a ⟶ TLCat.obj k δ b) ≃ₗ[k] (TLCat.obj k δ c ⟶ TLCat.obj k δ d) :=
  Finsupp.domLCongr (bend h)

end Published3.TemperleyLieb
