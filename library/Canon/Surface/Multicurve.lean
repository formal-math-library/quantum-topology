/-
Multicurves (simple diagrams) on surfaces, their isotopy and their isotopy classes.
-/
import Canon.Surface.Curve
import Mathlib.Topology.UnitInterval

/-!
# Multicurves

A multicurve, or simple diagram, on a surface is a finite family of pairwise disjoint simple
closed curves none of which bounds a disc.  Two multicurves are isotopic when one can be deformed
into the other through multicurves; for subsets this is an isotopy of the inclusion map, a
homotopy all of whose stages are embeddings.  The isotopy classes of multicurves on a surface
`F` index the standard basis of the Kauffman bracket skein module of `F × [0, 1]`.

As in `Canon.Surface.Curve` the notions are stated for subsets of an arbitrary topological
space.  Isotopy is implied by ambient isotopy (`Knot.AmbientIsotopic`), and on a surface with
boundary it is weaker: a boundary circle is isotopic to a parallel circle in the interior,
although no homeomorphism of the surface carries one to the other.  So on a surface with
boundary every isotopy class of multicurves has a member in the interior.

## Main definitions

* `Surface.IsMulticurve C`: `C` is a finite disjoint union of simple closed curves, none of
  them bounding a disc.
* `Surface.IsotopicB C D`: the subset `C` can be moved onto `D` through embeddings.
* `Surface.MulticurveClass X`: the type of isotopy classes of multicurves of `X`, with
  `Surface.MulticurveClass.mk C h` the class of the multicurve `C`, and `C ∈ c` saying that the
  subset `C` is a multicurve whose class is `c`.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `C` of `X` is a *multicurve* (a simple diagram) if it is the union of finitely many
pairwise disjoint simple closed curves, none of which bounds a disc in `X`.  The number of
curves may be zero: the empty set is a multicurve.  Parallel (isotopic) components are allowed.

Convention: trivial components are those bounding a disc; on a surface these are exactly the null-homotopic simple closed curves, the wording of other sources. A component may meet or lie in the boundary of a surface with boundary, which changes nothing up to `Surface.IsotopicB`: a collar moves it into the interior.

See more: fkl-unicity p.11 ; abdiel-frohman-frobenius p.3 -/
def IsMulticurve (C : Set X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Set X),
    (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i)) ∧
    Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i

/-- Two subsets `C`, `D` of a space `X` (in the sources: simple closed curves or multicurves on
a surface) are *isotopic* if `C` can be moved onto `D` through embeddings: there is a homotopy
`F t : C → X`, `0 ≤ t ≤ 1`, such that `F 0` is the inclusion of `C`, each `F t` is a topological
embedding, and `F 1` maps `C` onto `D`.

See more: standard textbooks
Convention: isotopy of curves is a homotopy through embeddings, continuous and not ambient; it starts at the inclusion. -/
def IsotopicB (C D : Set X) : Prop :=
  ∃ F : unitInterval × C → X, Continuous F ∧ (∀ t, IsEmbedding fun x => F (t, x)) ∧
    (∀ x, F (0, x) = x) ∧ Set.range (fun x => F (1, x)) = D

variable (X) in
/-- The set of *isotopy classes of multicurves* of a space `X` (in the sources: a surface): the
multicurves of `X`, the empty one included, two of them being identified when they are isotopic
in `X`.  Isotopy is an equivalence relation, so two multicurves have the same class exactly when
they are isotopic.

See more: charles-marche-multicurves p.4
See more: przytycki-fundamentals-kbsm p.9
Convention: multicurves are subsets, and isotopy is isotopy through embeddings (`Surface.IsotopicB`), so on a surface with boundary every class has a member that does not meet the boundary. -/
def MulticurveClass : Type _ :=
  Quot fun C D : {C : Set X // IsMulticurve C} => IsotopicB (C : Set X) D

/-- The isotopy class of a multicurve. -/
def MulticurveClass.mk (C : Set X) (h : IsMulticurve C) : MulticurveClass X :=
  Quot.mk _ ⟨C, h⟩

/-- A subset `C` of `X` is a member of an isotopy class `c` of multicurves when it is a multicurve
whose class is `c`. -/
instance : Membership (Set X) (MulticurveClass X) where
  mem c C := ∃ h : IsMulticurve C, MulticurveClass.mk C h = c

end Surface
