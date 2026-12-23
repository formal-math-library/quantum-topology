/-
The initial multicurve of an element of the skein algebra of a marked surface.
-/
import Canon.Skein.Algebra.WeightFiltration
import Canon.Skein.MulticurveLinkRelations
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The initial multicurve of a skein

Muller proves facts about the skein algebra `Sk_q` of a marked surface by looking at one term of
an element: with respect to the basis of simple multicurves, first the top power of `q ^ (1 / 2)`
is taken, and then, among the multicurves that carry it, the greatest one.  Multicurves are
compared by the graded lexicographic order which a total order of the curves induces.

The product of the algebra plays no part, so only the underlying module is built here, from the
links and the four families of relations of `Skein.MulticurveLink.skeinRelations`.

## Main definitions

* `Skein.MulticurveLink.SkeinQuotient I M o`: the links of the marked surface modulo the skein
  relations, over `ℤ[T;T⁻¹]`, where `T` is `q ^ (1 / 2)`.
* `Skein.SimpleMulticurveClass.skein`: the element given by a simple multicurve.
* `Skein.SimpleMulticurveClass.GradedLexLT`: the graded lexicographic order on simple
  multicurves.
* `Skein.IsExpansion`: the expansions of an element in simple multicurves.
* `Skein.IsInitialTerm`: the leading term of a family of coefficients.
* `Skein.initialMulticurve`: the initial multicurve.
-/

open scoped Manifold ContDiff
open LaurentPolynomial

noncomputable section

namespace Skein

open HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

variable (I M) in
/-- The skein module of the marked surface over `ℤ[T;T⁻¹]`, with `T = q ^ (1 / 2)`: the free
module on the classes of links modulo the Kauffman bracket skein relations.  It is the module
underlying Muller's skein algebra. -/
abbrev MulticurveLink.SkeinQuotient (o : Manifold.Orientation I S) : Type _ :=
  (MulticurveLinkClass I M →₀ ℤ[T;T⁻¹]) ⧸
    Submodule.span ℤ[T;T⁻¹]
      (MulticurveLink.skeinRelations I M o ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit)

namespace SimpleMulticurveClass

/-- The element of the skein module given by a simple multicurve, all ends at a marked point
being simultaneous. -/
def skein (o : Manifold.Orientation I S) (X : Multiset (MarkedCurve I S M))
    (hX : IsSimpleMulticurve X) : MulticurveLink.SkeinQuotient I M o :=
  Submodule.Quotient.mk (Finsupp.single (MulticurveLinkClass.mk (.ofSimple X hX)) 1)

/-- The homotopy classes of the curves of a class of simple multicurves, with multiplicities. -/
def curveClasses : SimpleMulticurveClass I M →
    Multiset (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M))) :=
  Quot.lift (fun X => X.1.map (Quot.mk _)) fun X Y h => by
    classical
    obtain ⟨e, he⟩ := h
    calc X.1.map (Quot.mk _)
        = (Finset.univ : Finset X.1).val.map fun x => Quot.mk _ x.1 :=
          (Multiset.map_univ X.1 _).symm
      _ = (Finset.univ : Finset X.1).val.map fun x => Quot.mk _ (e x).1 :=
          Multiset.map_congr rfl fun x _ => Quot.sound (he x)
      _ = (Finset.univ : Finset Y.1).val.map fun y => Quot.mk _ y.1 := by
          rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]; rfl
      _ = Y.1.map (Quot.mk _) := Multiset.map_univ Y.1 _

/-- The **graded lexicographic order** on simple multicurves induced by an order of the curves:
fewer curves is smaller, and for equal numbers the multicurve that has the greatest curve not
shared with the other is greater.

The curves of the two classes are compared as multisets of homotopy classes
(`curveClasses`), by `Multiset.IsGradedLexLT`.

See more: muller-skein-cluster-marked-surfaces p.17
See more: muller-skein-cluster-marked-surfaces p.17
Convention: curves are the parametrised curves of `Skein.HomotopicMulticurves.MarkedCurve`, on any smooth surface with corners and any set of marked points; the order is given on homotopy classes of all curves, and only its values on simple curves matter. -/
def GradedLexLT [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))]
    (X Y : SimpleMulticurveClass I M) : Prop :=
  X.curveClasses.IsGradedLexLT Y.curveClasses

end SimpleMulticurveClass

/-- The family `c` gives an **expansion** of the element `x` of the skein module in simple
multicurves: `x` is the sum of the `c X • X` over the classes `X`, each represented by a simple
multicurve `r X`. -/
def IsExpansion (o : Manifold.Orientation I S) (x : MulticurveLink.SkeinQuotient I M o)
    (c : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹]) : Prop :=
  ∃ r : SimpleMulticurveClass I M → {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X},
    (∀ X, SimpleMulticurveClass.mk (r X).1 (r X).2 = X) ∧
      x = c.sum fun X a => a • SimpleMulticurveClass.skein o (r X).1 (r X).2

variable [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))]

/-- `X` is the leading term of the coefficients `c` of a combination of simple multicurves: for
some exponent `k`, the coefficient of `T ^ k` at `X` is not zero, no higher power of `T` occurs,
and every other multicurve at which `T ^ k` occurs is below `X`. -/
def IsInitialTerm (c : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹])
    (X : SimpleMulticurveClass I M) : Prop :=
  ∃ k : ℤ, (c X).coeff k ≠ 0 ∧ (∀ Y l, (c Y).coeff l ≠ 0 → l ≤ k) ∧
    ∀ Y, Y ≠ X → (c Y).coeff k ≠ 0 → Y.GradedLexLT X

open Classical in
/-- The **initial multicurve** `in(x)` of an element `x` of the skein module of a marked surface.
Write `x` as the sum of the `q ^ i • x_i`, `i` a half-integer and each `x_i` an integral
combination of simple multicurves.  For the greatest `i` with `x_i ≠ 0`, `in(x)` is the greatest
simple multicurve in the support of `x_i`, in the graded lexicographic order induced by a given
total order of curves.  It is `none` for `x = 0`.

By Muller's basis theorem `x` is such a sum in exactly one way.  The definition does not
presuppose the theorem: `in(x)` is the simple multicurve which is the leading term of an expansion
of `x`, when there is exactly one, and `none` otherwise.

See more: muller-skein-cluster-marked-surfaces p.17
See more: muller-skein-cluster-marked-surfaces p.17
Convention: `T` is `q ^ (1 / 2)`: exponent `k` of `T` is `i = k / 2`; only the module of the skein algebra is used; on a surface for which the simple multicurves were not a basis, `in(x)` would be `none` for an `x` with no leading term or with several; the order is given on classes of all curves, and only its values on simple curves matter. -/
def initialMulticurve (o : Manifold.Orientation I S)
    (x : MulticurveLink.SkeinQuotient I M o) : Option (SimpleMulticurveClass I M) :=
  if h : ∃! X, ∃ c, IsExpansion o x c ∧ IsInitialTerm c X then some h.choose else none

end Skein

end
