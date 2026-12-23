/-
Standard generators of the fundamental group of a compact oriented surface.
-/
import Canon.Goldman.ParabolicPairing
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Manifold.SpinBoundary
import Canon.Surface.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Standard generators of surface groups

A compact oriented surface of genus `g` with `r` boundary circles has loops `aᵢ`, `bᵢ`, `cⱼ` at
any base point that generate its fundamental group with the one relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`, each `cⱼ` going to a boundary circle, once round it in the direction of
the boundary orientation and back. They come from simple loops and arcs that meet only at one point.

## Main definitions

* `Surface.IsPositiveBoundaryCircle`: parametrised boundary circles with their orientation.
* `Surface.IsStandardGeneratorSystem`: the standard systems of generators.
-/

open scoped Manifold ContDiff commutatorElement
open Module

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The curve `γ` of period `1` runs once round a boundary circle of `S`, in the direction of
the boundary orientation: it is smooth, injective on a period, its image is a component of the
boundary, and an outward vector followed by its velocity is a positive basis.

See more: standard textbooks
Convention: outward normal first, so the surface lies to the left of the curve. -/
def IsPositiveBoundaryCircle (o : Manifold.Orientation (𝓡∂ 2) S) (γ : ℝ → S) : Prop :=
  ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    γ 0 ∈ (𝓡∂ 2).boundary S ∧
    Set.range γ = connectedComponentIn ((𝓡∂ 2).boundary S) (γ 0) ∧
    ∀ t : ℝ, ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡∂ 2) (γ t)),
      Manifold.IsOutwardPointing (𝓡∂ 2) (γ t) (e ⟨0, by simp⟩) ∧
        e ⟨1, by simp⟩ = mfderiv 𝓘(ℝ) (𝓡∂ 2) γ t (1 : ℝ) ∧ e.orientation = o.toFun (γ t)

/-- The elements `aᵢ`, `bᵢ`, `cⱼ` present the group `π` with the one relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`. -/
def IsPresentedBySurfaceRelation {π : Type*} [Group π] {g r : ℕ} (a b : Fin g → π)
    (c : Fin r → π) : Prop :=
  Function.Surjective (FreeGroup.lift (Sum.elim (Sum.elim a b) c)) ∧
    (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).ker = Subgroup.normalClosure
      {(List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)),
            FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
        (List.ofFn fun j : Fin r => FreeGroup.of (Sum.inr j)).prod}

/-- The loops `αᵢ`, `βᵢ` at the point `y` and the arcs `pⱼ`, which run from `y` to boundary points
`zⱼ`, are simple and have at most their ends in common; they meet the boundary only where the arcs
end. -/
def HaveOnlyEndsInCommon {g r : ℕ} {y : S} {z : Fin r → S} (α β : Fin g → Path y y)
    (p : ∀ j, Path y (z j)) : Prop :=
  let σ : (Fin g ⊕ Fin g) ⊕ Fin r → unitInterval → S :=
    Sum.elim (Sum.elim (fun i => α i) fun i => β i) fun j => p j
  (∀ k l s t, σ k s = σ l t → k = l ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
    ∀ k s, σ k s ∈ (𝓡∂ 2).boundary S → k.isRight ∧ s = 1

/-- On a surface `S` of genus `g` with `r` boundary circles the families `a`, `b`, `c` are a
**standard system of generators** of `π₁(S, x)`: they generate the group, satisfy the relation
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`, and come from curves that meet only at one point `y`. These are simple loops
`αᵢ`, `βᵢ` at `y` and simple arcs `pⱼ` from `y` to the boundary circles. Up to a path `q` from `x`
to `y`, the elements `aᵢ` and `bᵢ` are the classes of the loops, and `cⱼ` goes along `pⱼ` to the
`j`-th circle, once round it in the direction of the boundary orientation, and back. Without
boundary the chain of the relation is to represent the fundamental class.

See more: standard textbooks
Convention: the product runs through the first loop first; for a closed surface the last clause is what remains of the orientation, the curves `aᵢ` and `bᵢ` crossing positively. That the curves cut the surface into a disc is asked for in the form that they generate the group. -/
def IsStandardGeneratorSystem (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ}
    (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x) :
    Prop :=
  (IsOfType S g r 0 ∧ Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) = ⊤ ∧
      (List.ofFn fun i => ⁅a i, b i⁆).prod * (List.ofFn c).prod = 1) ∧
    (∃ γ : Fin r → ℝ → S, (∀ j, IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∃ (y : S) (q : Path x y) (α β : Fin g → Path y y) (p : ∀ j, Path y (γ j 0)),
        HaveOnlyEndsInCommon α β p ∧
        (∀ i, a i = FundamentalGroup.Concat.mk (q.trans ((α i).trans q.symm)) ∧
          b i = FundamentalGroup.Concat.mk (q.trans ((β i).trans q.symm))) ∧
        ∀ j, ∃ l : Path (γ j 0) (γ j 0), (∀ t : unitInterval, l t = γ j t) ∧
          c j = FundamentalGroup.Concat.mk
            ((q.trans (p j)).trans (l.trans (q.trans (p j)).symm))) ∧
    (r = 0 → Goldman.IsFundamentalGroupCycle o x (Goldman.relatorChain a b c))

end Surface
