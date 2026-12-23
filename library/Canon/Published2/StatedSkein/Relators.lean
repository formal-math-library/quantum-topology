import Canon.Skein.Stated

/-!
# The two kinds of relators of the stated skein module

The stated skein module of a surface `S` with boundary is the free module on the isotopy classes of
stated tangles of `S`, divided by two kinds of relations: those of the Kauffman bracket, which hold
in the interior, and those at the boundary.

## Main definitions

* `Published2.StatedSkein.kauffmanRelators o R A`: the relators of the Kauffman bracket.
* `Published2.StatedSkein.boundaryRelators o R r`: the relators at the boundary.
-/

open scoped Manifold ContDiff
open Skein Finsupp

namespace Published2.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- The **Kauffman relators** of the stated tangles of the oriented surface `S`, in the free module
on their isotopy classes: `T₊ - A T_A - A⁻¹ T_B` for a tangle `T₊` with a crossing and its two
smoothings, and `T ⊔ O + (A² + A⁻²) T` for a tangle `T` and its union with a trivial loop.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: `A` is the `q` of the sources; it weights the smoothing that joins each end of the upper strand to the end of the lower one that comes next clockwise, seen from above. -/
def kauffmanRelators (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ) :
    Set (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :=
  tangleSkeinRelators o (I.boundary S) ℤˣ R A

/-- The **boundary relators** of the stated tangles of the oriented surface `S`, in the free module
on their isotopy classes, for a square root `r` of the parameter `q`.  They concern two ends that
follow one another on a boundary edge, in height and in the direction of the edge:

* `T ⊔ α - q^(-1/2) T`, where `α` is a trivial arc with the state `+` on the higher end and `-` on
  the lower end;
* `T ⊔ α`, where `α` is a trivial arc with equal states on both ends;
* `T₁ - q² T₂ - q^(-1/2) T₃`, where `T₁` has the state `-` on the higher and `+` on the lower end,
  `T₂` has these states exchanged, and `T₃` has the two strands joined away from the boundary.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: `r` is the `q^(1/2)` of the sources, and the states `+` and `-` are the units `1` and `-1` of the integers. -/
def boundaryRelators (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) :
    Set (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :=
  {x | ∃ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialArcUnion o 1 (-1) T T' ∧
      x = single (Quot.mk _ T') 1 - ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ T) 1} ∪
    {x | ∃ (μ : ℤˣ) (T T' : StatedSurfaceTangle I S), StatedTangle.IsTrivialArcUnion o μ μ T T' ∧
      x = single (Quot.mk _ T') 1} ∪
    {x | ∃ T₁ T₂ T₃ : StatedSurfaceTangle I S, StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ ∧
      x = single (Quot.mk _ T₁) 1 - ((r ^ 4 : Rˣ) : R) • single (Quot.mk _ T₂) 1 -
        ((r⁻¹ : Rˣ) : R) • single (Quot.mk _ T₃) 1}

end Published2.StatedSkein
