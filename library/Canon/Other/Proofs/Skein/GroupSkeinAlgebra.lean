import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The skein algebra of a group

For a group `G` and a commutative ring `R`, the skein algebra `GroupSkeinAlgebra R G` has one
generator for each element of `G`, subject to `[1] = 2` and `[g][h] = [gh] + [gh⁻¹]`.
-/

namespace Canon

open MvPolynomial

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The defining relations of the skein algebra of a group: `[1] - 2` and
`[g][h] - [gh] - [gh⁻¹]`. -/
noncomputable def groupSkeinRelations : Set (MvPolynomial G R) :=
  insert (X 1 - 2)
    (Set.range fun p : G × G => X p.1 * X p.2 - X (p.1 * p.2) - X (p.1 * p.2⁻¹))

/-- The skein algebra `S(G; R)` of a group `G` over a commutative ring `R`: the quotient of the
polynomial ring on the elements of `G` by the relations `[1] = 2` and `[g][h] = [gh] + [gh⁻¹]`.
The defining presentation starts from the tensor algebra on `RG` and imposes commutativity of the
generators; that quotient is this polynomial quotient.

-/
def GroupSkeinAlgebra : Type _ :=
  MvPolynomial G R ⧸ Ideal.span (groupSkeinRelations R G)

noncomputable instance : CommRing (GroupSkeinAlgebra R G) :=
  Ideal.Quotient.commRing (Ideal.span (groupSkeinRelations R G))

noncomputable instance : Algebra R (GroupSkeinAlgebra R G) :=
  Ideal.Quotient.algebra R (I := Ideal.span (groupSkeinRelations R G))

namespace GroupSkeinAlgebra

variable {G}

/-- The class `[g]` of a group element in the skein algebra of the group: the image of the
generator at `g`.

-/
noncomputable def gen (g : G) : GroupSkeinAlgebra R G :=
  Ideal.Quotient.mk _ (X g)

end GroupSkeinAlgebra

end Canon
