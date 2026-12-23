import Canon.Lemmas.Links2.ManifoldSpace.Family
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Spaces of submanifolds with a tangential structure

The submanifolds of an open set with a tangential structure form a space, which this file describes
by its continuous families: a presheaf on topological spaces, whose elements over `P` are the
continuous maps from `P` to the space. A subspace is a subfunctor, and consists of the families with
all members in a given set. Of this kind are the spaces `ψ_θ(N, k)` of the manifolds in
`ℝ^k × (-1, 1)^(N - k)`, which lead from the cobordism category to its loop spaces, and the space of
affine planes.

## Main definitions

* `Published2.ManifoldSpace.StructuredFamily n d U ξ P`: the continuous families over `P`.
* `Published2.ManifoldSpace.structuredFamilies n d U ξ`: the presheaf that they form.
* `Published2.ManifoldSpace.subspace n d U ξ S`: the subspace of the manifolds in `S`.
* `Published2.ManifoldSpace.confined n d k ξ`: the manifolds in `ℝ^k × (-1, 1)^(N - k)`.
* `Published2.ManifoldSpace.emptyFamily`: the base point, the empty manifold.
-/

open CategoryTheory Opposite Set HigherBord

universe u v

namespace Published2.ManifoldSpace

variable {V : Type u} {Y : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]

/-- A **continuous family of submanifolds with structure**: a family, with parameters in the space
`P`, of `d`-dimensional submanifolds of `U`, closed in `U`, with a `ξ`-structure. It is a continuous
map from `P` to the space of these manifolds.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 2)
See more: schommer-pries-invertible-tft p.21
Convention: a manifold with its structure is the graph of the structure; families are continuous over any topological space, not only smooth over manifolds. -/
@[ext]
structure StructuredFamily (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) (P : Type)
    [TopologicalSpace P] where
  /-- The member at a parameter, as the graph of its structure. -/
  member : P → Set (V × Y)
  /-- The members vary continuously. -/
  isStructuredFamily : IsStructuredFamily n d U ξ member

/-- The **space of `d`-dimensional submanifolds of `U` with a `ξ`-structure**, closed in `U`, as the
presheaf of its continuous families: the elements over a topological space `P` are the continuous
families with parameters in `P`, and continuous maps of parameters pull them back.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 2)
See more: schommer-pries-invertible-tft p.21
See more: bokstedt-madsen-cobordism-category-waldhausen p.10
Convention: a space is given by the continuous maps to it from all topological spaces, in place of an underlying set with a topology; the points are the families over a point. -/
def structuredFamilies (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) :
    TopCat.{0}ᵒᵖ ⥤ Type (max u v) where
  obj P := StructuredFamily n d U ξ P.unop
  map f := ↾fun W =>
    ⟨fun q => W.member (f.unop q), W.isStructuredFamily.comp f.unop.hom.continuous⟩

/-- The **subspace** of the submanifolds of `U` with a `ξ`-structure that belong to the set `S`: its
continuous families are those of which all members belong to `S`.

See more: standard textbooks -/
def subspace (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) (S : Set (Set (V × Y))) :
    Subfunctor (structuredFamilies n d U ξ) where
  obj _ := {W | ∀ p, StructuredFamily.member W p ∈ S}
  map f _ hW q := hW (f.unop q)

theorem subspace_inter (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V)
    (S S' : Set (Set (V × Y))) :
    subspace n d U ξ (S ∩ S') = subspace n d U ξ S ⊓ subspace n d U ξ S' :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ => forall_and)

theorem isStructuredFamily_empty {P : Type*} [TopologicalSpace P] (n : ℕ∞) (d : ℕ) (U : Set V)
    (ξ : Y → Submodule ℝ V) : IsStructuredFamily n d U ξ fun _ : P => ∅ where
  eq_of_mem h := h.elim
  isContinuousFamily := by
    refine ⟨by simp, ?_, by simp⟩
    simp
  eventually_mem h := h.elim
  tangentSpace_eq h := h.elim

/-- The space `ψ_θ(N, k)` of the closed `d`-dimensional submanifolds of `ℝ^N` with a `ξ`-structure
that lie in `ℝ^k × (-1, 1)^(N - k)`: a subspace of the space of all closed submanifolds of `ℝ^N`
with a `ξ`-structure, and for `k = N` the whole of it.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 3)
See more: bokstedt-madsen-cobordism-category-waldhausen p.9
Convention: the submanifolds carry a ξ-structure with values in Y, and are given as its graphs; for the tautological planes ξ, a structure is no choice, and these are the submanifolds of the source. -/
noncomputable def confined (n : ℕ∞) (d k : ℕ) {N : ℕ}
    (ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Subfunctor (structuredFamilies n d univ ξ) :=
  subspace n d univ ξ {W | ∀ z ∈ W, ∀ i : Fin N, k ≤ i → |z.1 i| < 1}

/-- The **base point** of the space of the submanifolds of `U` with a `ξ`-structure: the constant
family with empty members.

See more: schommer-pries-invertible-tft p.25 -/
def emptyFamily (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) (P : TopCat.{0}ᵒᵖ) :
    (structuredFamilies n d U ξ).obj P :=
  ⟨fun _ => ∅, isStructuredFamily_empty n d U ξ⟩

end Published2.ManifoldSpace
