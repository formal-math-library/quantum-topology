/-
The reduced skein algebra of a marked surface is finitely generated and an Ore domain:
statement.
-/
import Canon.Skein.ReducedSkein
import Canon.Skein.MarkedSurface
import Canon.RingTheory.OreDomain
import Mathlib.RingTheory.FiniteType

/-!
# Finite generation and the Ore property of the reduced skein algebra

The corollary of Przytycki and Sikora that the reduced Kauffman bracket skein algebra of a
marked surface over an integral domain is a finitely generated algebra and an Ore domain.
-/

open scoped Manifold ContDiff

namespace Skein

/-- **Finite generation and the Ore property of the reduced skein algebra** (Przytycki and
Sikora, *Skein algebras of surfaces*, Corollary 4).

Let `(F, B)` be a marked surface whose surface `F` is compact: `F` is a compact oriented
surface, with or without boundary, connected or not, and `B` is a finite set of marked points on
its boundary; a boundary component without marked points plays the part of a puncture.  Let `R`
be an integral domain and `A` a unit of `R`.  Then the reduced Kauffman bracket skein algebra
`RS(F, B)` of `(F, B)` over `R` at `A` is finitely generated as an `R`-algebra, and it is an Ore
domain on both sides: it and its opposite ring are Ore domains, that is, it has no zero
divisors, and any two of its nonzero elements have a nonzero common right multiple and a
nonzero common left multiple.

Catalogue: qt-cor-reduced-skein-algebra-is-finitely-generated-and-ore
Convention: the surface is compact, else our reading of the text fails in Lean (infinite genus: not finitely generated), punctures being boundary circles without marked points; it need not be connected: a disjoint union has the tensor product of the algebras of its components; Ore is two-sided, as in the corollary cited.
First proved or stated (we believe): Przytycki, Sikora (2019), Skein algebras of surfaces. -/
theorem ReducedSkeinAlgebra.finiteType_and_isOreDomain
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    Algebra.FiniteType R (ReducedSkeinAlgebra S.orientation B R A) ∧
      IsOreDomain (ReducedSkeinAlgebra S.orientation B R A) ∧
      IsOreDomain (ReducedSkeinAlgebra S.orientation B R A)ᵐᵒᵖ :=
  sorry

end Skein
