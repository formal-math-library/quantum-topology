/-
Pants decompositions of surfaces.
-/
import Canon.Surface.Basic
import Canon.Surface.Curve
import Canon.Knot.Ambient
import Mathlib.Order.Minimal

/-!
# Pants decompositions

A pants decomposition of a closed surface is a largest possible system of essential simple closed
curves that are pairwise disjoint and pairwise non-isotopic.  Cutting a closed surface of genus
at least two along such a system leaves pairs of pants, which gives the name; on the torus the
system is a single curve, and on the sphere it is empty.

The notion is stated for sets of subsets of a topological space `X`, with the closed surfaces of
`Canon.Surface.Basic`, the curve notions of `Canon.Surface.Curve` and ambient isotopy of subsets
from `Canon.Knot.Ambient`.

## Main definitions

* `Surface.IsPantsDecomposition P`: the space is a closed surface and the set `P` of subsets of
  it is a maximal set of pairwise disjoint, pairwise non-isotopic, non-contractible simple closed
  curves.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A set `P` of subsets of a topological space `X` is a *pants decomposition* if `X` is a closed
surface, of type `(g, 0, 0)` for some genus `g`, and `P` is maximal, with respect to inclusion,
among the sets `Q` of subsets of `X` such that every member of `Q` is a simple closed curve that
is not contractible in `X`, and any two distinct members of `Q` are disjoint and not ambient
isotopic in `X`.

A family `γ_e` of curves indexed by a type `E` is described by an injective map
`γ : E → Set X` together with `IsPantsDecomposition (Set.range γ)`.

See more: korinman-stated-skein-survey p.40
Convention: the surface of the source is closed, of genus `g`; off closed connected orientable surfaces no set is a pants decomposition, and on the sphere only the empty set is. The curves are simple and essential (not null-homotopic), as the count `3g - 3` for `g ≥ 2` requires; isotopy is ambient isotopy. -/
def IsPantsDecomposition (P : Set (Set X)) : Prop :=
  (∃ g : ℕ, IsOfType X g 0 0) ∧
    Maximal (fun Q : Set (Set X) =>
      (∀ c ∈ Q, IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c) ∧
        Q.Pairwise fun a b => Disjoint a b ∧ ¬ Knot.AmbientIsotopic a b) P

end Surface
