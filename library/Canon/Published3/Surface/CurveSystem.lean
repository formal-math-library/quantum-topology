/-
Curve systems on a surface, their complementary regions and their height functions.
-/
import Canon.Surface.Curve
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Curve systems

A curve system on a surface is a finite family of disjoint simple closed curves, some of which may
bound discs.  It cuts the surface into regions.  In the loop models of statistical mechanics the
regions carry integers, the heights, which change by one across every curve.

## Main definitions

* `Published3.IsCurveSystem C`: the set `C` is the union of a curve system.
* `Published3.complementaryRegions C`: the connected components of the complement of `C`.
* `Published3.IsHeightFunction C h`: the function `h` on the complement of `C` is constant on the
  regions and changes by one across the curves.
-/

open scoped Topology

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- A subset `C` of a surface `X` is a **curve system** if it is the union of finitely many pairwise
disjoint simple closed curves.  There may be no curve at all, and the curves may bound discs or be
parallel to each other.  In the wording of Farb and Margalit this is a multicurve.

See more: B. Farb and D. Margalit, A Primer on Mapping Class Groups, §1.2
Convention: a curve system is a subset, without order and orientation of its curves; it is defined for subsets of any topological space, the source's case being a surface. -/
def IsCurveSystem (C : Set X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Set X), (∀ i, Surface.IsSimpleClosedCurve (c i)) ∧
    Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i

/-- The **complementary regions** of a curve system `C` on the surface `X`: the connected components
of the complement of `C`.

See more: standard textbooks
Convention: the regions are subsets of `X`; they are defined for the complement of any subset of a topological space. -/
def complementaryRegions (C : Set X) : Set (Set X) :=
  connectedComponentIn Cᶜ '' Cᶜ

/-- An integer function `h` on the complement of a curve system `C` on the surface `X` is a **height
function** of `C` if it is locally constant and its values on the two sides of a curve are
consecutive integers: for every point `x` of `C` there is an integer `n` such that `n` and `n + 1`
are the values of `h` near `x`, both being taken arbitrarily near to `x`.

See more: V. Pasquier, Two-dimensional critical systems labelled by Dynkin diagrams, Nucl. Phys. B 285 (1987)
Convention: the heights are arbitrary integers, as for the infinite chain of type A; the notion is defined for any subset `C` of a topological space. -/
def IsHeightFunction (C : Set X) (h : ↥Cᶜ → ℤ) : Prop :=
  IsLocallyConstant h ∧ ∀ x ∈ C, ∃ n : ℤ,
    Filter.map h (Filter.comap Subtype.val (𝓝 x)) = Filter.principal {n, n + 1}

end Published3
