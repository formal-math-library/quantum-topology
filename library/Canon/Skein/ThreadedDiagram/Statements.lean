/-
The Chebyshev-threaded basis of the Kauffman bracket skein algebra of a surface: statement.
-/
import Canon.Skein.ThreadedDiagram
import Canon.Surface.FiniteType
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The basis of threaded primitive diagrams

The statement that the classes of the components of a primitive diagram on a surface commute,
so that the threaded diagram does not depend on the order of its factors, and that the primitive
diagrams, up to isotopy, with their components threaded by Chebyshev polynomials of positive
degree, form a basis of the Kauffman bracket skein algebra of the surface.
-/

open scoped Manifold ContDiff

namespace Skein

/-- **The Chebyshev-threaded basis of the skein algebra of a surface** (Abdiel and Frohman,
*The localized skein algebra is Frobenius*, §2.3; Frohman and Kania-Bartoszyńska, Proposition
3.4).

Let `F` be an oriented surface that is compact, possibly with boundary, or of finite type (a
closed orientable surface, with one or several components, with finitely many points removed),
let `D` be an integral domain in which `2` is invertible, and let `ζ` be a unit of `D`.  For a
primitive diagram on `F` with an integer `k i ≥ 0` on each component `S i`, the threaded diagram
is the element `∏ i, T_{k i} (S i)` of the skein algebra of `F` over `D` at `ζ`.  The classes of
the components of a diagram commute, and the threaded diagram does not depend on the order in
which the components are listed.  The threaded diagrams with all `k i ≥ 1`, one for each isotopy
class of primitive diagrams with integers `k i ≥ 1` on their components, the empty diagram
included, form a basis of the skein algebra as a `D`-module.

Catalogue: qt-prop-chebyshev-threaded-basis-theorem-for-skein-algebras
First proved or stated (we believe): Standard. -/
theorem exists_basis_skein_threadedDiagram
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (hF : CompactSpace F ∨ Surface.IsFiniteType F)
    (o : Manifold.Orientation (𝓡∂ 2) F)
    {D : Type*} [CommRing D] [IsDomain D] (h2 : IsUnit (2 : D)) (ζ : Dˣ) :
    (∀ (w : ThreadedDiagram F) (i j : Fin w.n),
        Commute (curveClass o D ζ (Set.range (w.curves i)))
          (curveClass o D ζ (Set.range (w.curves j)))) ∧
      (∀ (w w' : ThreadedDiagram F) (σ : Fin w.n ≃ Fin w'.n),
        (∀ i, Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
          w'.colour (σ i) = w.colour i) →
        w.skein o D ζ = w'.skein o D ζ) ∧
      ∃ b : Module.Basis
          (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
          D (SkeinModule (thickenedOrientation o) D ζ),
        ∀ w, b (Quot.mk _ w) = w.1.skein o D ζ :=
  sorry

end Skein
