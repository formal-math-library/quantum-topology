/-
Crossing codes: two families of circles on a surface, recorded by their crossings.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.Perm.List

/-!
# Crossing codes and Heegaard diagrams

A Heegaard diagram consists of lower and upper circles on a closed oriented surface.  Circles of
one family are disjoint, circles of different families cross transversely, and each family cuts
the surface into planar pieces.  Once the circles have directions and base points, the diagram is
recorded by the crossings on each circle, in the order in which the circle meets them, and by the
signs of the crossings.

## Main definitions

* `Published3.CrossingCode m n X`: the record of `m` lower and `n` upper circles with crossings `X`.
* `Published3.CrossingCode.IsHandlebodyDiagram`: the lower circles cut the surface into planar
  pieces.
* `Published3.CrossingCode.IsHeegaardDiagram`: both families do.
-/

namespace Published3

/-- The **crossing code** of two families of circles on an oriented surface, `m` lower circles and
`n` upper circles, which have directions and base points and whose crossings are named by `X`.
Circles of one family are disjoint; a lower and an upper circle cross transversely.

For every circle the code lists the crossings on it, in the order in which the circle meets them
after its base point.  So every crossing is on one lower and on one upper circle, once on each.  The
sign of a crossing is `1` when the direction of the lower circle followed by that of the upper
circle is a positive frame of the surface, and `-1` otherwise.

See more: kuperberg-noninvolutory-hopf p.7
See more: kuperberg-noninvolutory-hopf p.9
Convention: the circles are given by their code, so up to homeomorphism of a neighbourhood of their union; a circle may have no crossing, and a family may be empty; the sign is that of the pair (lower circle, upper circle). -/
structure CrossingCode (m n : ℕ) (X : Type*) where
  /-- The crossings on each lower circle, in order. -/
  lower : Fin m → List X
  /-- The crossings on each upper circle, in order. -/
  upper : Fin n → List X
  /-- The signs of the crossings. -/
  sign : X → ℤˣ
  /-- No crossing is listed twice on the lower circles. -/
  nodup_lower : (List.ofFn lower).flatten.Nodup := by decide
  /-- No crossing is listed twice on the upper circles. -/
  nodup_upper : (List.ofFn upper).flatten.Nodup := by decide
  /-- Every crossing is on a lower circle. -/
  exists_lower : ∀ x, ∃ i, x ∈ lower i := by decide
  /-- Every crossing is on an upper circle. -/
  exists_upper : ∀ x, ∃ j, x ∈ upper j := by decide

namespace CrossingCode

variable {m n : ℕ} {X : Type*}

/-- The code of the same circles with the names of the families exchanged.  The surface is oriented
by the normal from the lower side to the upper side, so it gets the opposite orientation, and the
signs of the crossings stay. -/
def swap (C : CrossingCode m n X) : CrossingCode n m X where
  lower := C.upper
  upper := C.lower
  sign := C.sign
  nodup_lower := C.nodup_upper
  nodup_upper := C.nodup_lower
  exists_lower := C.exists_upper
  exists_upper := C.exists_lower

variable [DecidableEq X]

/-- The crossing that follows a crossing on its lower circle, the first one following the last. -/
def nextLower (C : CrossingCode m n X) : Equiv.Perm X :=
  (List.ofFn fun i => (C.lower i).formPerm).prod

/-- The crossings cut the upper circles into arcs, and each arc has two ends.  The end `(x, 1)` lies
at the crossing `x` on the left of the lower circle, and `(x, -1)` on the right.  This is the next
end on the same side of the same lower circle, when one walks with the surface on the left. -/
def nextEnd (C : CrossingCode m n X) : Equiv.Perm (X × ℤˣ) where
  toFun h := ((C.nextLower ^ (h.2 : ℤ)) h.1, h.2)
  invFun h := ((C.nextLower ^ (-(h.2 : ℤ))) h.1, h.2)
  left_inv h := by simp
  right_inv h := by simp

/-- The exchange of the two ends of each arc of the upper circles.  The upper circle leaves a
crossing `x` on the side `C.sign x` of the lower circle and arrives there from the other side. -/
def otherEnd (C : CrossingCode m n X) : Equiv.Perm (X × ℤˣ) :=
  Function.Involutive.toPerm
    (fun h => let y := (C.swap.nextLower ^ ((h.2 * C.sign h.1 : ℤˣ) : ℤ)) h.1
      (y, -(h.2 * C.sign h.1 * C.sign y)))
    fun ⟨x, s⟩ => by simp [mul_assoc, Int.units_mul_self]

/-- The lower circles form a **handlebody diagram**: the surface cut along them is planar, so that
discs glued to them and balls glued to the spheres that then remain give a handlebody.

The two sides of the lower circles are the boundary circles of the surface that is cut, the arcs of
the upper circles join them, and Euler's formula for the sphere holds.

See more: kuperberg-noninvolutory-hopf p.7
Convention: the surface is the one on which the circles of both families cut out discs, one closed surface for every connected piece of their union; a circle without crossings has a sphere of its own and sets no condition. -/
def IsHandlebodyDiagram (C : CrossingCode m n X) : Prop :=
  CombinatorialMapB.IsGenusZero C.nextEnd C.otherEnd

/-- The code is that of a **Heegaard diagram**: the lower circles form a handlebody diagram, and so
do the upper circles.  Each family may have more circles than the genus of the surface.

See more: kuperberg-noninvolutory-hopf p.7
Convention: the diagram is given by its code, and its surface is the one on which the circles of both families cut out discs; a diagram need not be minimal. -/
def IsHeegaardDiagram (C : CrossingCode m n X) : Prop :=
  C.IsHandlebodyDiagram ∧ C.swap.IsHandlebodyDiagram

end CrossingCode

end Published3
