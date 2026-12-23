/-
Primitive diagrams on a surface with an integer on each component, their isotopy, and the
skeins obtained by threading them with Chebyshev polynomials.
-/
import Canon.Knot.Basic
import Canon.Surface.SmoothPrimitive
import Canon.Skein.CurveClass
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Threaded primitive diagrams

A primitive diagram on a surface is a finite family of pairwise disjoint simple closed curves,
none bounding a disc and no two cobounding an annulus.  Threading its `i`-th component with the
Chebyshev polynomial `T_{k i}` gives an element of the skein algebra of the surface, a threaded
primitive diagram.  This file defines the data of such a threading, a primitive diagram whose
components carry integers `k i ≥ 0`, the isotopy of these data, and the skein that they give.

A surface is here a Hausdorff smooth manifold modelled on the closed half-plane, and curves,
discs, annuli and isotopies are smooth, as in `Canon.Surface.SmoothMulticurve` and
`Canon.Surface.SmoothPrimitive`.

## Main definitions

* `Skein.ThreadedDiagram F`: smooth primitive diagrams on `F`, each component carrying an
  integer `k i ≥ 0`.
* `Skein.ThreadedDiagram.IsotopicB`: isotopy of such diagrams, forgetting the numbering, the
  parametrisations and the directions of the components.
* `Skein.ThreadedDiagram.skein o R A w`: the element of the skein algebra obtained by threading
  the components of `w` with the Chebyshev polynomials of their integers.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A primitive diagram on the surface `F` with an integer chosen for each component: the data
from which a threaded primitive diagram is formed.  It consists of `n ≥ 0` smooth simple closed
curves `S_0, …, S_{n-1}`, given as a smooth link `curves` in `F`, so that they are pairwise
disjoint, and of an integer `colour i ≥ 0` for the `i`-th curve.  The curves lie in the interior
of `F`, none of them bounds a smooth disc in `F`, and no two of them cobound a smooth annulus in
`F`.  The case `n = 0` is the empty diagram.

See more: abdiel-frohman-frobenius p.4
See more: abdiel-frohman-frobenius p.5
See more: frohman-kb-structure p.10
Convention: the curves are smooth and numbered, each with a parametrisation, and lie in the interior of the surface; the discs and annuli that a primitive diagram excludes are smoothly embedded; isotopy of these diagrams forgets numbering, parametrisations and directions. -/
structure ThreadedDiagram (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] where
  /-- The number of components of the diagram. -/
  n : ℕ
  /-- The components of the diagram, as a smooth link in the surface. -/
  curves : Knot.Link (𝓡∂ 2) F n
  /-- The curves lie in the interior of the surface. -/
  isInteriorPoint : ∀ i t, (𝓡∂ 2).IsInteriorPoint (curves i t)
  /-- No curve of the diagram bounds a smooth disc. -/
  not_boundsSmoothDisk_range : ∀ i, ¬ Surface.BoundsSmoothDisk (Set.range (curves i))
  /-- No two curves of the diagram cobound a smooth annulus. -/
  not_coboundSmoothAnnulus_range : ∀ i j : Fin n,
    ¬ Surface.CoboundSmoothAnnulus (Set.range (curves i)) (Set.range (curves j))
  /-- The integer chosen for each component. -/
  colour : Fin n → ℕ

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Two primitive diagrams with integers on their components are isotopic: an isotopy of the
surface carries the components of the first diagram onto the components of the second, in such a
way that corresponding components carry the same integer.  The isotopy is given as a
diffeomorphism `Φ` of `ℝ × F` which preserves the first coordinate, the time, and is the
identity at time `0`; its time-`1` map `p ↦ (Φ (1, p)).2` is a diffeomorphism of `F`.  The
correspondence is a bijection `σ` between the two sets of indices, and the time-`1` map carries
the `i`-th curve of the first diagram onto the `σ i`-th curve of the second as a set, so
numbering, parametrisation and direction of the curves play no role.

See more: abdiel-frohman-frobenius p.5
Convention: isotopy of diagrams is smooth ambient isotopy of the surface, smooth in time and space; the time runs over the whole real line and only the times 0 and 1 are used; no compact support is asked. -/
def IsotopicB (w w' : ThreadedDiagram F) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
    ∃ σ : Fin w.n ≃ Fin w'.n, ∀ i,
      (fun p => (Φ (1, p)).2) '' Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
        w'.colour (σ i) = w.colour i

/-- The threaded primitive diagram given by a primitive diagram with an integer on each
component: the element `∏ i, T_{k i} (S i)` of the skein algebra of the oriented surface, where
`S i` is the class of the `i`-th curve of the diagram with its vertical framing
(`Skein.curveClass`), `k i` is the integer of that curve, and `T_k` is the Chebyshev polynomial
of the first kind in the normalisation `T_0 = 2`, `T_1 = X`, `T_(k+1) = X * T_k - T_(k-1)`,
which is Mathlib's `Polynomial.Chebyshev.C`.  The polynomial is evaluated in the skein algebra
and the product is taken in the order of the numbering of the curves.  The empty diagram gives
the unit of the skein algebra.

See more: abdiel-frohman-frobenius p.4
See more: abdiel-frohman-frobenius p.5
See more: frohman-kb-structure p.10
Convention: the factors are multiplied in the order of the numbering of the curves; the classes of disjoint curves commute, so the order does not matter. -/
noncomputable def skein (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    (w : ThreadedDiagram F) : SkeinModule (thickenedOrientation o) R A :=
  (List.ofFn fun i => Polynomial.aeval (curveClass o R A (Set.range (w.curves i)))
    (Polynomial.Chebyshev.C R (w.colour i))).prod

end ThreadedDiagram

end Skein
