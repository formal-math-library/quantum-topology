/-
The longitudes and meridians of the surfaces made of chains of tori, after Juhász, Defining and
classifying TQFTs via surgery, Section 5.1.
-/
import Canon.Topology.MappingClassGroup.StandardSurface

/-!
# Longitudes and meridians of `Σ_g`

On `StandardSurface (g + 1)` there is one longitude in each torus, and there are `g + 2`
meridians: one at either end of the chain and one through each neck.  All of them are given as
subsets of the surface.  A point of torus number `k` (counted from `0`) is the class of a pair
`(k, (z, w))` with `z` and `w` on the unit circle and the pair outside the removed discs.

## Main definitions

* `StandardSurface.longitude g i`: the points of torus `i` with `w = -1`.
* `StandardSurface.meridian g i`: the points of torus `i - 1` with `z = 1` and those of torus `i`
  with `z = -1`.
-/

noncomputable section

namespace StandardSurface

/-- The longitude of torus number `i` of `Σ_{g+1}`, the tori counted from `0`: its circle of
points `(z, -1)`.

See more: juhasz-tqft-via-surgery p.35
See more: juhasz-tqft-via-surgery p.35
Convention: curves are the subsets of the surface that they fill; the surface has genus `g + 1`, as genus `0` has no longitude, and `i : Fin (g + 1)` is the source's index `i + 1`. -/
def longitude (g : ℕ) (i : Fin (g + 1)) : Set (StandardSurface (g + 1)) :=
  {x | ∃ a : ChainPiece (g + 1), (Quot.mk _ a : ChainSpace (g + 1)) = x ∧
    a.1.1.val = i.val ∧ a.1.2.2 = Circle.exp Real.pi}

/-- The meridian number `i` of `Σ_{g+1}`: the points with `z = 1` of torus `i - 1`, if there is
one, and those with `z = -1` of torus `i`, if there is one.  So meridian `0` is the circle
`{-1} × S¹` of the first torus, meridian `g + 1` is the circle `{1} × S¹` of the last one, and
every other meridian is the connected sum of such circles of two neighbours, through their neck.

See more: juhasz-tqft-via-surgery p.35
See more: juhasz-tqft-via-surgery p.35
Convention: curves are the subsets of the surface that they fill; the surface has genus `g + 1`, as genus `0` has no meridian, and `i : Fin (g + 2)` is the source's index `i`. -/
def meridian (g : ℕ) (i : Fin (g + 2)) : Set (StandardSurface (g + 1)) :=
  {x | ∃ a : ChainPiece (g + 1), (Quot.mk _ a : ChainSpace (g + 1)) = x ∧
    ((a.1.1.val + 1 = i.val ∧ a.1.2.1 = 1) ∨ (a.1.1.val = i.val ∧ a.1.2.1 = Circle.exp Real.pi))}

end StandardSurface
