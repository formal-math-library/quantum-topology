/-
The multicurve basis of the Kauffman bracket skein module of a marked surface: statement.
-/
import Canon.Skein.DiagramSkein
import Canon.Skein.DiagramSkein.Statements.DrawnClass
import Canon.Skein.MarkedSurface
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The multicurve basis of the skein module of a marked surface

The theorem of Przytycki and Sikora, after Przytycki, that the isotopy classes of multicurves
form a basis of the Kauffman bracket skein module of a marked surface.  It is stated for the skein
module of framed links and for the skein module of link diagrams.
-/

open scoped Manifold ContDiff
open MixedLemmas.Skein

namespace Skein

/-- **The multicurve basis theorem** (Przytycki and Sikora, *Skein algebras of surfaces*,
Theorem 7; Muller, *Skein algebras and cluster algebras of marked surfaces*, Lemma 4.1).

Let `(F, B)` be a marked surface, `R` a commutative ring and `A` a unit of `R`.

* **Framed links.**  The isotopy classes of the multicurves of `(F, B)`, that is, of the diagrams of
  links of `(F, B)` without crossings and without contractible loops, the empty one included, form a
  basis of the Kauffman bracket skein module `S(F, B)` of framed links over `R`, with the module
  structure of the quotient; in particular this module is free.  The basis vector at a class is the
  skein class of every multicurve in it, that is, the class of the links of `(F, B)` that the
  multicurve draws.
* **Which curves are diagrams of links.**  If the boundary components of `F` with marked points are
  circles, as on a compact surface, then every collection of disjoint arcs and loops without
  contractible loops draws a link of `(F, B)`.
* **Diagrams.**  On every marked surface the isotopy classes of all these collections form a basis
  of the skein module of link diagrams, in which a collection stands for the class of this diagram.

Catalogue: qt-thm-multicurve-basis-theorem-for-kauffman-bracket-skein-modules
Convention: a multicurve is a diagram of a link (source, p. 5): on a boundary component that is a line, an arc with an end before the first marked point draws no link and is left out in the first part; on circles, so on compact F, none is. The last part takes the skein module in diagram form, a multicurve's class being that of this crossing-free diagram.
First proved or stated (we believe): Przytycki, Sikora (2019), Skein algebras of surfaces [marked case, Theorem 7]; Przytycki (1999), Fundamentals of Kauffman bracket skein modules [unmarked case]; Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties [unmarked case]. -/
theorem multicurveClass_basis_markedSkeinModule
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    (letI : AddCommMonoid (MarkedSkeinModule S.orientation B R A) :=
        (Submodule.Quotient.addCommGroup _).toAddCommMonoid
     letI : Module R (MarkedSkeinModule S.orientation B R A) := Submodule.Quotient.module _
     ∃ b : Module.Basis {c : MulticurveClass B // ∃ D ∈ c, ∃ (L : Set (F × ℝ))
          (hL : IsMarkedLink (𝓡∂ 2) B L), IsDrawnBy S.orientation ⟨L, hL⟩ D} R
          (MarkedSkeinModule S.orientation B R A),
        ∀ c, ∀ D ∈ c.1, ∀ v, IsSkeinClassOf v D.carrier ↔ v = b c) ∧
      ((∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) →
        ∀ c : MulticurveClass B, ∃ D ∈ c, ∃ (L : Set (F × ℝ)) (hL : IsMarkedLink (𝓡∂ 2) B L),
          IsDrawnBy S.orientation ⟨L, hL⟩ D) ∧
      ∃ b : Module.Basis (MulticurveClass B) R (DiagramSkeinModule R A B),
        ∀ (c : MulticurveClass B) (D : SurfaceDiagram B), D ∈ c →
          b c = DiagramSkeinModule.mk R A D :=
  sorry

end Skein
