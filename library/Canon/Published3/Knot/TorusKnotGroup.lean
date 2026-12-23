/-
The group of a torus knot, and the homomorphism of the trefoil group to SL(2, ℤ).
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The groups of torus knots

The group of the torus knot of type `(p, q)` has two generators `a`, `b` and the relation
`a ^ p = b ^ q`.  For the trefoil, `p = 2` and `q = 3`, it is the braid group on three strands, and
it maps to `SL(2, ℤ)`, where the matrices `S` of order `4` and `S T` of order `6` satisfy
`S ^ 2 = -1 = (S T) ^ 3`.

## Main definitions

* `Published3.TorusKnotGroup p q`: the group `⟨a, b | a ^ p = b ^ q⟩`, with the relator
  `Published3.TorusKnotGroup.relator p q`.
* `Published3.TorusKnotGroup.lift g h hgh`: the homomorphism to another group with given values.
* `Published3.trefoilToSL`: the homomorphism of the trefoil group to `SL(2, ℤ)`.
-/

open scoped MatrixGroups

namespace Published3

/-- The **relator** `a ^ p (b ^ q)⁻¹` of the group of the torus knot of type `(p, q)`: a word in the
free group on the two generators `a` and `b`, which have the indices `0` and `1`.

See more: clay-rolfsen-ordered-groups p.44 -/
def TorusKnotGroup.relator (p q : ℤ) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ p * (FreeGroup.of 1 ^ q)⁻¹

/-- The **group of the torus knot** of type `(p, q)`: the group with two generators `a`, `b` and the
one relation `a ^ p = b ^ q`.

See more: clay-rolfsen-ordered-groups p.44
Convention: defined for all integers `p` and `q`, and the group of a knot when they are coprime. -/
def TorusKnotGroup (p q : ℤ) : Type :=
  PresentedGroup {TorusKnotGroup.relator p q}

namespace TorusKnotGroup

variable (p q : ℤ)

instance : Group (TorusKnotGroup p q) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- The generator `a` of the group `⟨a, b | a ^ p = b ^ q⟩`. -/
def a : TorusKnotGroup p q :=
  PresentedGroup.of 0

/-- The generator `b` of the group `⟨a, b | a ^ p = b ^ q⟩`. -/
def b : TorusKnotGroup p q :=
  PresentedGroup.of 1

variable {p q} {G : Type*} [Group G]

/-- The **homomorphism** from the group `⟨a, b | a ^ p = b ^ q⟩` of the torus knot of type `(p, q)`
to a group `G` that sends `a` and `b` to given elements `g` and `h` with `g ^ p = h ^ q`.

See more: clay-rolfsen-ordered-groups p.44 -/
def lift (g h : G) (hgh : g ^ p = h ^ q) : TorusKnotGroup p q →* G :=
  PresentedGroup.toGroup (f := ![g, h]) (by
    rintro r rfl
    simp [relator, hgh])

end TorusKnotGroup

/-- The homomorphism of the trefoil group `⟨a, b | a ^ 2 = b ^ 3⟩`, the braid group on three
strands, to the group `SL(2, ℤ)`: it sends `a` to the matrix `S` with rows `(0, -1)`, `(1, 0)` and
`b` to the matrix `S T` with rows `(0, -1)`, `(1, 1)`.

See more: rolfsen-tutorial-braid-groups p.9
Convention: `T` is the matrix with rows `(1, 1)`, `(0, 1)`; the source gives the name `T` to the product `S T`. -/
def trefoilToSL : TorusKnotGroup 2 3 →* SL(2, ℤ) :=
  TorusKnotGroup.lift ModularGroup.S (ModularGroup.S * ModularGroup.T) (by decide)

end Published3
