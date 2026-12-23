/-
The commutator relation of the skein algebra of the four-holed sphere.
-/
import Canon.Skein.Algebra.Stacking

/-!
# The commutator relation of the four-holed sphere

The Kauffman bracket skein algebra of the sphere with four holes is generated, over the ring of its
boundary curves, by three simple closed curves which meet each other in two points.  The deformed
commutator of two of them is a combination of the third one and of a polynomial in the boundary
curves.

## Main definition

* `Published2.FourHoledSphere.CommutatorRelation q x y z p`: this relation for four elements of an
  algebra.
-/

namespace Published2.FourHoledSphere

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The **commutator relation of the skein algebra of the four-holed sphere**, for elements `x`,
`y`, `z`, `p` of an algebra over the commutative ring `R` and a unit `q` of `R`:
`[x, y]_q = (q ^ 2 - q⁻¹ ^ 2) z - (q - q⁻¹) p`, where `[x, y]_q = q x y - q⁻¹ y x` is the deformed
commutator.  In the skein algebra with the parameter `A` it holds for `q = A ^ 2`, any two of three
curves `x₁`, `x₂`, `x₃` that meet in two points, in their cyclic order, the third one `z`, and
`p = -(a₁ a₂ + a₃ a₄)`, where `z` separates the boundary curves `a₁`, `a₂` from `a₃`, `a₄`.

See more: bullock-przytycki-multiplicative p.4
Convention: one relation of the three of the presentation; `q` is any unit, and `p` any element; the curves satisfy the relation with `-p` for the `p` of the source, as its formula (3.1) gives. -/
def CommutatorRelation (q : Rˣ) (x y z p : B) : Prop :=
  deformedCommutator q x y =
    ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • z - ((q : R) - ((q⁻¹ : Rˣ) : R)) • p

end Published2.FourHoledSphere
