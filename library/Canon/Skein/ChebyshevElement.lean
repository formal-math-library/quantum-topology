/-
The Chebyshev element of an isotopy class of simple diagrams in the skein algebra of a surface.
-/
import Canon.Surface.SmoothPrimitive
import Canon.Skein.CurveClass
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Chebyshev element of a simple diagram

A simple diagram on a surface is a finite union of pairwise disjoint simple closed curves, none
of which bounds a disc.  Its components need not lie in different isotopy classes: the diagram
consists of `l_1` parallel copies of a curve `C_1`, …, `l_k` parallel copies of a curve `C_k`,
where `C_1, …, C_k` are components of the diagram no two of which are isotopic.  The Chebyshev
element of the diagram is the product `T_{l_1}(C_1) ⋯ T_{l_k}(C_k)` in the skein algebra of the
surface, where `T_l` is the Chebyshev polynomial of the first kind with `T_0 = 2` and `T_1 = X`.
The curves `C_1, …, C_k` form a primitive diagram, no two of its curves cobound an annulus, and
the Chebyshev element is this primitive diagram threaded with the polynomials `T_{l_j}`.  The
Chebyshev elements of the isotopy classes of simple diagrams form a basis of the skein algebra.

As in `Canon.Surface.SmoothMulticurve`, a surface is a Hausdorff smooth manifold modelled on the
closed half-plane, simple diagrams are smooth multicurves and isotopy is smooth isotopy of the
surface.

## Main definitions

* `Skein.IsChebyshevFamily c l α`: the curves `c j` are components of a diagram of the class
  `α`, one from each isotopy class of components, forming a primitive diagram, and `l j`
  components are isotopic to `c j`.
* `Skein.chebyshevElement o R A α`: the Chebyshev element of the class `α` in the skein algebra
  of the oriented surface.
-/

open scoped Manifold ContDiff

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves `c 0, …, c (k - 1)` and the integers `l 0, …, l (k - 1)` describe the isotopy
class `α` of smooth multicurves of the surface `F` as parallel copies of the curves of a
primitive diagram.  There is a smooth multicurve `C` of the class `α` such that: every `c j` is a
component of `C`, that is, a smooth simple closed curve contained in `C`; for `j ≠ j'` the curves
`c j` and `c j'` are not smoothly isotopic; every component of `C` is smoothly isotopic to one of
the `c j`, so that no further component can be added to the family; and exactly `l j` components
of `C` are smoothly isotopic to `c j`.  Finally the curves `c j` form a primitive diagram, the one
of which `C` consists of parallel copies: their union is a smooth multicurve no two curves of
which cobound a smooth annulus (`Surface.IsSmoothPrimitiveDiagram`).  This last condition follows
from the others, since two curves that cobound a smooth annulus are smoothly isotopic.  For the
class of the empty multicurve `k = 0`. -/
def IsChebyshevFamily {k : ℕ} (c : Fin k → Set F) (l : Fin k → ℕ)
    (α : Surface.SmoothMulticurveClass F) : Prop :=
  (∃ C ∈ α,
    (∀ j, c j ⊆ C ∧ Surface.IsSmoothSimpleClosedCurve (c j)) ∧
    (∀ j j', Surface.SmoothIsotopic (c j) (c j') → j = j') ∧
    (∀ S ⊆ C, Surface.IsSmoothSimpleClosedCurve S → ∃ j, Surface.SmoothIsotopic S (c j)) ∧
    ∀ j, {S | S ⊆ C ∧ Surface.IsSmoothSimpleClosedCurve S ∧
      Surface.SmoothIsotopic S (c j)}.ncard = l j) ∧
    Surface.IsSmoothPrimitiveDiagram (⋃ j, c j)

open Classical in
/-- The *Chebyshev element* `T(α)` of an isotopy class `α` of simple diagrams on the oriented
surface `F`: an element of the skein algebra of `F` over the commutative ring `R` at the unit
`A`.  A simple diagram is a smooth multicurve, a finite disjoint union of smooth simple closed
curves none of which bounds a disc; two of its components may be isotopic.  Let `C_1, …, C_k` be
components of a diagram of the class `α`, no two of them isotopic, such that every component of
the diagram is isotopic to one of them, so that the `C_j` are the components of a primitive
diagram, and let `l_j ≥ 1` be the number of components isotopic to `C_j`: the diagram consists
of `l_j` parallel copies of `C_j` for every `j` (`Skein.IsChebyshevFamily`).  Then

`T(α) = T_{l_1}(C_1) * ⋯ * T_{l_k}(C_k)`,

where `C_j` stands for the class of the curve in the skein algebra (`Skein.curveClass`) and
`T_l` is the Chebyshev polynomial of the first kind in the normalisation `T_0 = 2`, `T_1 = X`,
`T_l = X * T_(l-1) - T_(l-2)`, which is Mathlib's `Polynomial.Chebyshev.C`, evaluated at `C_j`.
For the class of the empty diagram `k = 0` and the Chebyshev element is the unit.

See more: fkl-dimension-trace p.8
See more: abdiel-frohman-frobenius p.5
Convention: simple diagrams are smooth multicurves and isotopy is smooth isotopy, on any oriented Hausdorff smooth surface. The `C_j` are taken by choice: they exist for every class, so the default `0` never occurs, and the value does not depend on them; that they form a primitive diagram follows from the rest. -/
noncomputable def chebyshevElement (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) (α : Surface.SmoothMulticurveClass F) : SkeinModule (thickenedOrientation o) R A :=
  if h : ∃ (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ), IsChebyshevFamily c l α then
    (List.ofFn fun j => Polynomial.aeval (curveClass o R A (h.choose_spec.choose j))
      (Polynomial.Chebyshev.C R (h.choose_spec.choose_spec.choose j))).prod
  else 0

end Skein
