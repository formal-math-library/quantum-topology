import Canon.Skein.GeneralizedMarkedSurfacePLink
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The geometric intersection number of two `P`-links

Let `(Σ, P)` be a generalized marked surface. Two `P`-links are `P`-isotopic when they are
isotopic in the class of `P`-links. An internal common point of two `P`-links is a point of both
which is not in `P`. The geometric intersection number `µ(α, β)` of two `P`-links is the smallest
number of internal common points that `α'` and `β'` have, where `(α', β')` ranges over the transverse pairs with `α'`
in the `P`-isotopy class of `α` and `β'` in the `P`-isotopy class of `β`.

## Main definitions

* `Skein.PointedSurface.IsPIsotopic S J α α'`: the `P`-links `α` and `α'` are
  `P`-isotopic.
* `Skein.PointedSurface.internalCommonPoints S α β`: the set of internal common points
  of `α` and `β`.
* `Skein.PointedSurface.IsTransversePair S J K α β`: at every internal common point
  the tangent lines of `α` and `β` are different.
* `Skein.PointedSurface.geometricIntersectionNumber S J K α β`: the geometric
  intersection number `µ(α, β)`, an extended natural number.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  (S : PointedSurface F)
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace H C] [IsManifold J ∞ C]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (K : ModelWithCorners ℝ E' H') {D : Type*} [TopologicalSpace D] [T2Space D] [CompactSpace D]
  [ChartedSpace H' D] [IsManifold K ∞ D]

/-- The maps `α` and `α'` of the compact one-dimensional manifold `C` into the generalized
marked surface `(Σ, P)` are **`P`-isotopic**: they are isotopic in the class of `P`-links.

The condition asks for an isotopy in the class of `P`-links from `α` to `α'`: a smooth map
`h : [0, 1] × C → Σ` such that `c ↦ h (s, c)` is a `P`-link for every `s`, with
`h (0, c) = α c` and `h (1, c) = α' c` for all `c`. In particular `α` and `α'` are `P`-links. On
the `P`-links with source `C` this is an equivalence relation, whose classes are the
`P`-isotopy classes. -/
def IsPIsotopic (α α' : C → F) : Prop :=
  ∃ h : Set.Icc (0 : ℝ) 1 × C → F, ContMDiff ((𝓡∂ 1).prod J) (𝓡∂ 2) ∞ h ∧
    (∀ s, S.IsPLink J fun c => h (s, c)) ∧ (∀ c, h (0, c) = α c) ∧ ∀ c, h (1, c) = α' c

/-- The set of **internal common points** of two maps `α` and `β` into the generalized marked
surface `(Σ, P)`: the points of `Σ` which lie on `α` and on `β` and are not in `P`. Here a map
is identified with its image. -/
def internalCommonPoints (α : C → F) (β : D → F) : Set F :=
  (Set.range α ∩ Set.range β) \ S.marked

/-- The maps `α` and `β` into the generalized marked surface `(Σ, P)` form a **transverse pair**:
at every internal common point, a point `α c = β d` which is not in `P`, the tangent line of `α`
at `c` and the tangent line of `β` at `d`, the ranges of the two differentials in the tangent
plane of `Σ`, have only the zero vector in common. Nothing is asked at the points of `P`. -/
def IsTransversePair (α : C → F) (β : D → F) : Prop :=
  ∀ c d, α c = β d → α c ∉ S.marked →
    (LinearMap.range (mfderiv J (𝓡∂ 2) α c).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊓
      (LinearMap.range (mfderiv K (𝓡∂ 2) β d).toLinearMap :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ⊥

/-- The **geometric intersection number** `µ(α, β)` of two `P`-links `α : C → Σ` and
`β : D → Σ` in the generalized marked surface `(Σ, P)`: the smallest number of internal common
points of `α'` and `β'`, where `(α', β')` runs over the transverse pairs of `P`-links such that
`α'` is in the `P`-isotopy class of `α` and `β'` is in the `P`-isotopy class of `β`.

The number of internal common points of a pair is the cardinality of the set
`(α' ∩ β') \ P`, an extended natural number, and `µ(α, β)` is the infimum of these numbers; it
is attained by some pair as soon as there is a transverse pair in the two classes. The value
depends on `α` and `β` only through their `P`-isotopy classes, and `µ(α, β) = µ(β, α)`.

See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.8
Convention: the surface need not be compact or connected; isotopies are smooth one-parameter families of P-links; a pair is transverse when the tangent lines differ at each internal common point; the value is in ℕ∞, equal to ⊤ when no transverse pair exists, as when α or β is not a P-link. -/
noncomputable def geometricIntersectionNumber (α : C → F) (β : D → F) : ℕ∞ :=
  ⨅ (α' : C → F) (β' : D → F) (_ : S.IsPIsotopic J α α') (_ : S.IsPIsotopic K β β')
    (_ : S.IsTransversePair J K α' β'), (S.internalCommonPoints α' β').encard

end Skein.PointedSurface
