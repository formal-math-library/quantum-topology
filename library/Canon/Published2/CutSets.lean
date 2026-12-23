/-
The simplicial spaces of cut sets of a critical pair.
-/
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cut sets

Let `X` be a space, and let a set of critical levels in `ℝ^k` be given for every point of `X`. A cut
set is a point of `X` together with a chain of levels that avoid its critical levels. In the
applications `X` is a space of manifolds in a Euclidean space, and a level is critical for a
manifold that is not transverse to it, or for a manifold that meets it.

* `Published2.CutSets.IsCompatible Z a b`: two levels are compatible with a set of critical levels.
* `Published2.CutSets.cutSets Z q`: the cut sets with `q + 1` levels.
* `Published2.CutSets.cutSpace Z`: the simplicial space of cut sets.
* `Published2.CutSets.discreteCutSpace Z`: the simplicial space of discrete cut sets.
-/

namespace Published2.CutSets

open CategoryTheory

universe u

variable {X : Type u} {k : ℕ}

/-- Two vectors `a` and `b` of `ℝ^k` are **compatible** with a set `Z` of vectors when `Z` contains
none of the `2^k` vectors whose coordinates are taken from `a` and from `b`.

See more: bokstedt-madsen-cobordism-category-waldhausen p.2
Convention: for any two vectors; in the source they are ordered, a ≤ b. -/
def IsCompatible (Z : Set (Fin k → ℝ)) (a b : Fin k → ℝ) : Prop :=
  ∀ c : Fin k → ℝ, (∀ i, c i = a i ∨ c i = b i) → c ∉ Z

/-- Let a set of critical levels in `ℝ^k` be given for every point of `X`, as a subset `Z` of
`X × ℝ^k`. A **cut set** with `q + 1` levels is a point `x` of `X` with a chain `a 0 ≤ ⋯ ≤ a q` of
vectors in `ℝ^k`, ordered by coordinates, of which any two are compatible with the critical levels
of `x`.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3 -/
def cutSets (Z : Set (X × (Fin k → ℝ))) (q : ℕ) : Set (X × (Fin (q + 1) → Fin k → ℝ)) :=
  {p | Monotone p.2 ∧ ∀ i j, IsCompatible {a | (p.1, a) ∈ Z} (p.2 i) (p.2 j)}

/-- Omitting and repeating levels gives a cut set. -/
private theorem comp_mem_cutSets {Z : Set (X × (Fin k → ℝ))} {q r : ℕ}
    (f : Fin (r + 1) →o Fin (q + 1)) {p : X × (Fin (q + 1) → Fin k → ℝ)} (hp : p ∈ cutSets Z q) :
    (p.1, p.2 ∘ f) ∈ cutSets Z r :=
  ⟨hp.1.comp f.monotone, fun i j => hp.2 (f i) (f j)⟩

variable [TopologicalSpace X]

/-- The simplicial space of cut sets, for a topology `t` on `ℝ^k`. -/
private def space (t : TopologicalSpace (Fin k → ℝ)) (Z : Set (X × (Fin k → ℝ))) :
    SimplicialObject TopCat.{u} where
  obj n := TopCat.of (cutSets Z n.unop.len)
  map f := TopCat.ofHom
    ⟨fun p => ⟨(p.1.1, p.1.2 ∘ f.unop.toOrderHom), comp_mem_cutSets _ p.2⟩, by fun_prop⟩

/-- The **simplicial space of cut sets** of a critical pair: of a space `X` and a closed subset `Z`
of `X × ℝ^k`, the critical levels of the points of `X`. Its `q`-simplices are the cut sets with
`q + 1` levels, topologised as a subspace of `X × (ℝ^k)^(q + 1)`. The simplicial operators omit and
repeat levels.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
Convention: defined for every subset `Z`; in a critical pair it is closed. -/
def cutSpace (Z : Set (X × (Fin k → ℝ))) : SimplicialObject TopCat.{u} :=
  space inferInstance Z

/-- The **simplicial space of discrete cut sets** of a critical pair: of a space `X` and a closed
subset `Z` of `X × ℝ^k`. It differs from the simplicial space of cut sets only in the topology:
`ℝ^k` has the discrete topology.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
Convention: defined for every subset `Z`; in a critical pair it is closed. -/
def discreteCutSpace (Z : Set (X × (Fin k → ℝ))) : SimplicialObject TopCat.{u} :=
  space ⊥ Z

end Published2.CutSets
