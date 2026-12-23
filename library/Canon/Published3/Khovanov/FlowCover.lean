/-
Covers of flow categories.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.StatementNotions.FlowCategory
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Covering.Basic

/-!
# Covers of flow categories

The flow category of a diagram on the cube covers the cube flow category: every permutohedron of the
cube flow category has several copies above it.  In general a cover is a functor between flow
categories that preserves the grading and is, on every space of morphisms, a covering map and a
local diffeomorphism that respects the faces.

## Main definition

* `Published3.IsFlowCover 𝓕`: the functor `𝓕` is a cover.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3

variable {m n : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube m)) Burnside.FiniteSet.{u}}
  {G : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{v}}

/-- The functor `𝓕` between the flow categories of two diagrams on cubes is a **cover**: it
preserves the grading, which is the number of ones of a vertex, and for all objects `x` and `y` the
map that it gives on the morphisms from `x` to `y`

* is a covering map;
* respects the faces: a morphism is a composite through an object of the grading `i` if its image
  is one;
* is a local diffeomorphism: on every permutohedron it is smooth, and its derivatives are
  isomorphisms of the tangent spaces.

See more: lipshitz-sarkar-khovanov-homotopy-type p.27
Convention: the flow categories are those of diagrams on cubes; a smooth map on a permutohedron is one that extends to a neighbourhood. -/
def IsFlowCover (𝓕 : FlowCategory F ⥤ FlowCategory G) : Prop :=
  (∀ x, (𝓕.obj x).vertex.weight = x.vertex.weight) ∧ ∀ x y : FlowCategory F,
    IsCoveringMap (fun f : x ⟶ y => 𝓕.map f) ∧
    (∀ (f : x ⟶ y) ⦃z' : FlowCategory G⦄ (g : 𝓕.obj x ⟶ z') (h : z' ⟶ 𝓕.obj y),
      g ≫ h = 𝓕.map f → ∃ (z : FlowCategory F) (k : x ⟶ z) (l : z ⟶ y),
        z.vertex.weight = z'.vertex.weight ∧ k ≫ l = f) ∧
    ∀ s : x.Sheet y, ∃ (U : Set (Fin m → ℝ)) (v : (Fin m → ℝ) → Fin n → ℝ),
      IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ ∀ p : permutohedron (dropped x.vertex y.vertex), p.1 ∈ U ∧
        v p = (𝓕.map (show x ⟶ y from (s, p))).2.1 ∧ Set.BijOn (fderiv ℝ v p)
          (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)))
          (vectorSpan ℝ (permutohedron (dropped (𝓕.obj x).vertex (𝓕.obj y).vertex)))

end Published3
