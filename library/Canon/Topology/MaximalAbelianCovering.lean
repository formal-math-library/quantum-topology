/-
Maximal abelian coverings.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Connected.PathConnected
import Canon.Lemmas.SingularHomology.SimplexChain

/-!
# Maximal abelian coverings

The maximal abelian covering of a path-connected space `X` is the connected covering `X̃ → X`
whose group of covering transformations is the first homology group `H₁(X)`: a loop in `X` lifts
to a path in `X̃` from a point `x` to its translate by the homology class of the loop.

Here the action of `H₁(X)` on the total space is part of the data, written additively as Mathlib
writes `H₁(X)`: the singular homology group
`AlgebraicTopology.singularHomologyFunctor` in degree `1` with integer coefficients.

## Main definitions

* `IsMaximalAbelianCovering p`: the map `p : E → X` from a space `E` with an action of `H₁(X)`
  is a maximal abelian covering of `X`.
-/

universe u

open CategoryTheory

/-- The continuous map `p : E → X`, from a space `E` on which the group `H₁(X)` acts, is a
maximal abelian covering of `X`:

* `p` is the quotient covering map of this action: a quotient map whose fibres are the orbits,
  every point of `E` having a neighbourhood disjoint from its translates by non-zero classes;
* `E` is path connected;
* the action is the one by covering transformations determined by homology classes: whenever a
  path in `E` (a singular 1-simplex `σ`, running from its vertex `0` to its vertex `1`) ends at
  the translate by `h` of its starting point, the loop `p ∘ σ` in `X` is a singular 1-cycle with
  homology class `h`.

See more: turaev-surgery-formula-torsions-sw p.15
Convention: the action of `H₁(X)` on `E` is data (an `AddAction`), fixed by the third condition; `E` and `X` lie in one universe. -/
def IsMaximalAbelianCovering {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] (p : C(E, X)) : Prop :=
  IsAddQuotientCoveringMap p (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ∧
  PathConnectedSpace E ∧
  ∀ (σ : C(stdSimplex ℝ (Fin 2), E))
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)),
    σ (stdSimplex.vertex 1) = h +ᵥ σ (stdSimplex.vertex 0) →
    ∃ z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          AlgebraicTopology.simplexChain (p.comp σ) ∧
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h
