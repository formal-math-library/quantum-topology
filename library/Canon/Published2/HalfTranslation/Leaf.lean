/-
Saddle connections, closed leaves and minimality of the foliations of a half-translation structure.
-/
import Canon.Published2.HalfTranslation.Trajectory
import Mathlib.Algebra.Ring.Periodic

/-!
# Saddle connections and leaves

The straight segments of a flat surface that run into special points, its cone points and punctures,
at both ends are its saddle connections.

## Main definitions

* `Published2.HalfTranslation.specialPoints j s`: the cone points and the punctures.
* `Published2.HalfTranslation.FlatStructure.IsSaddleConnection F j a b γ`: a saddle connection.
* `Published2.HalfTranslation.FlatStructure.IsClosedLeaf F γ`: a closed horizontal leaf.
* `Published2.HalfTranslation.FlatStructure.IsMinimal F`: the horizontal foliation is minimal.
* `Published2.HalfTranslation.FlatStructure.IsUniformlyMinimal F`: the same, uniformly in the leaf.
-/

open Filter Set
open scoped Topology

namespace Published2.HalfTranslation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The *special points* of a flat structure with the cone points `s`, in a surface `Y` where the
punctures are filled in by `j : X → Y`: the images of the cone points, and the punctures.

See more: masur-minsky-geometry-complex-curves p.28 -/
def specialPoints (j : X → Y) (s : Set X) : Set Y :=
  j '' s ∪ (range j)ᶜ

namespace FlatStructure

variable (F : FlatStructure X)

/-- The curve `γ` on the open interval from `a` to `b` is a *saddle connection* of the
half-translation structure `F`: a straight segment from one special point to another, or to the same
one. The special points are in a surface `Y` where the punctures are filled in by `j : X → Y`.

See more: masur-minsky-geometry-complex-curves p.27 -/
def IsSaddleConnection (j : X → Y) (a b : ℝ) (γ : ℝ → X) : Prop :=
  a < b ∧ (∃ u, F.IsStraight u (Ioo a b) γ) ∧
    (∃ q ∈ specialPoints j F.singular, Tendsto (j ∘ γ) (𝓝[>] a) (𝓝 q)) ∧
    ∃ q ∈ specialPoints j F.singular, Tendsto (j ∘ γ) (𝓝[<] b) (𝓝 q)

/-- The curve `γ` runs around a *closed leaf* of the horizontal foliation of the half-translation
structure `F`: it is a horizontal line, infinite in both directions, and periodic.

See more: standard textbooks -/
def IsClosedLeaf (γ : ℝ → X) : Prop :=
  F.IsHorizontal univ γ ∧ ∃ T > 0, Function.Periodic γ T

/-- The horizontal foliation of the half-translation structure `F` is *minimal*: every half-infinite
horizontal leaf is dense in the surface.

See more: standard textbooks
Convention: meant for closed surfaces; where there is no half-infinite leaf, as in a disc of the plane, nothing is asked. -/
def IsMinimal : Prop :=
  ∀ γ : ℝ → X, F.IsHorizontal (Ici 0) γ → Dense (γ '' Ici 0)

/-- The horizontal foliation of the half-translation structure `F` is *uniformly minimal*: for every
`ε > 0` there is a length `L` such that every horizontal segment of length `L` crosses every
vertical segment of length `ε`. This is the quantitative form of minimality; on a closed surface,
compactness gives the length `L` for a minimal foliation.

Convention: one length serves for all leaves, also on surfaces that are not compact.
See more: standard textbooks -/
def IsUniformlyMinimal : Prop :=
  ∀ ε > 0, ∃ L, ∀ γ δ : ℝ → X, F.IsHorizontal (Icc 0 L) γ → F.IsVertical (Icc 0 ε) δ →
    ∃ s ∈ Icc 0 L, ∃ t ∈ Icc 0 ε, γ s = δ t

end FlatStructure

end Published2.HalfTranslation
