/-
The boundary relations of the stated skein module of a surface.
-/
import Canon.Skein.Stated

/-!
# The boundary relations of stated skein theory

The stated skein module of an oriented surface `S` is the free module on the isotopy classes of
stated tangles divided by the Kauffman bracket relations and by two relations at the boundary: the
values of the trivial arcs, and the exchange of the states of two consecutive ends.  This file names
the second pair of relations.

In every picture the two ends lie on one boundary edge, they are consecutive in the order of the
heights, and they are in positive order: the end that comes later in the direction of the boundary
is the higher one.

## Main definitions

* `Published5.IsBoundaryTriple o T₁ T₂ T₃`: the three stated tangles are those of the state exchange
  relation.
* `Published5.boundaryRelators o R r`: the boundary relations, as elements of the free module on the
  isotopy classes of stated tangles.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangles `T₁`, `T₂`, `T₃` of the oriented surface `S` are the three tangles of the
*state exchange relation* `T₁ = q² T₂ + q^(-1/2) T₃`: they agree outside a half-ball over a
half-disc at the boundary, above and below which other strands may pass, and in the half-ball

* `T₁` has two parallel strands that end on the boundary, with the state `-` on the higher end and
  the state `+` on the lower end;
* `T₂` has the same two strands with the state `+` on the higher end and the state `-` on the lower
  end;
* `T₃` has a turnback in place of the two strands: an arc that joins them and does not meet the
  boundary.

The two ends are consecutive in the order of the heights on their boundary edge, and the higher one
comes after the lower one in the direction of the boundary.  The states `+` and `-` are the units
`1` and `-1` of `ℤ`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the boundary runs in the direction induced by the orientation of the surface, outward normal first; the pictures are standard pictures in a chart at the boundary; the three tangles are compared as they stand, not up to isotopy. -/
def IsBoundaryTriple (o : Manifold.Orientation I S) (T₁ T₂ T₃ : StatedSurfaceTangle I S) : Prop :=
  StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃

/-- The *boundary relators* of stated skein theory, elements of the free `R`-module on the isotopy
classes of stated tangles of the oriented surface `S`, for a unit `r` of `R` in the role of the
square root `q^(1/2)` of the quantum parameter.  They are

* `T' - q^(-1/2) T`, for `T'` the union of `T` with a trivial arc at the boundary whose higher end
  has the state `+` and whose lower end has the state `-`;
* `T'`, for `T'` the union of a stated tangle with a trivial arc at the boundary whose two ends have
  the same state;
* `T₁ - q² T₂ - q^(-1/2) T₃`, for the three tangles of a state exchange
  (`Published5.IsBoundaryTriple`).

The two ends of a trivial arc are consecutive in the order of the heights, and the higher one comes
after the lower one in the direction of the boundary.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: r is the source's q^(1/2); an equation between stated tangles is given by the difference of its two sides; the boundary runs in the direction induced by the orientation of the surface, outward normal first; no condition on punctures or boundary components is imposed. -/
def boundaryRelators (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) :
    Set (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :=
  {x | ∃ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialArcUnion o 1 (-1) T T' ∧
      x = Finsupp.single (Quot.mk _ T') 1 - ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T) 1} ∪
    {x | ∃ (ε : ℤˣ) (T T' : StatedSurfaceTangle I S), StatedTangle.IsTrivialArcUnion o ε ε T T' ∧
      x = Finsupp.single (Quot.mk _ T') 1} ∪
    {x | ∃ T₁ T₂ T₃ : StatedSurfaceTangle I S, IsBoundaryTriple o T₁ T₂ T₃ ∧
      x = Finsupp.single (Quot.mk _ T₁) 1 - ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ T₂) 1 -
        ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ T₃) 1}

end Published5
