import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The trace identity of representations in `SL₂`

The trace `t` of a representation of a group in `SL₂` of a commutative ring satisfies
`t g * t h = t (g h) + t (g h⁻¹)`, and `t 1 = 2`. This file has the functions with these two
properties, and the polynomial whose vanishing is the identity for one pair of elements. The
polynomials of all pairs are the defining relations of the skein algebra of the group.

## Main definitions

* `Published3.IsTraceFunction t`: the function `t` satisfies the trace identity.
* `Published3.GroupSkein.pairRelation R g h`: the polynomial of the elements `g` and `h`.
-/

namespace Published3

variable {G : Type*} [Group G]

/-- A function on a group, with values in a commutative ring, is an **`SL₂` trace function** when it
satisfies the trace identity `t g * t h = t (g h) + t (g h⁻¹)` of the characters of representations
in `SL₂`, and has the value `2` at the neutral element.

See more: przytycki-sikora p.30
See more: przytycki-sikora p.6
Convention: the values lie in any commutative ring; the value `2` at the neutral element, the trace of the identity matrix, is part of the definition, as among the relations of the skein algebra of the group. -/
structure IsTraceFunction {R : Type*} [CommRing R] (t : G → R) : Prop where
  /-- The value at the neutral element is the trace of the identity matrix. -/
  map_one : t 1 = 2
  /-- The trace identity. -/
  map_mul_map : ∀ g h, t g * t h = t (g * h) + t (g * h⁻¹)

/-- **The relation of two elements in the skein algebra of a group**: the polynomial
`X g * X h - X (g h) - X (g h⁻¹)`, in one variable for each element of the group.

See more: przytycki-sikora p.6
Convention: the relation is written in the polynomial ring on the elements of the group; the source writes it in the tensor algebra, where it also lets the elements of the group commute. -/
noncomputable def GroupSkein.pairRelation (R : Type*) [CommRing R] (g h : G) : MvPolynomial G R :=
  MvPolynomial.X g * MvPolynomial.X h - MvPolynomial.X (g * h) - MvPolynomial.X (g * h⁻¹)

end Published3
