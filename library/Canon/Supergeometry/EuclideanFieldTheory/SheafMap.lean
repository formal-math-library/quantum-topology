/-
Smooth maps from supermanifolds to manifolds.
-/
import Canon.Lemmas.Supergeometry.OddLine

/-!
# Smooth maps from supermanifolds to manifolds

## Main definitions

* `Supermanifold.SheafMap I X M`: the smooth maps from a supermanifold to a manifold.
* `Supermanifold.SheafMap.ofOddPath`: the maps `S × ℝ^{0|1} → X` as maps of supermanifolds.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth map from a supermanifold to a manifold: a morphism of spaces with sheaves of
superalgebras, the smooth real functions on the manifold being even.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: real supermanifolds, which suffice in dimension `0|1`; as for ringed spaces no compatibility of the map with the pullback is asked, since the body of the pullback of `f` is then `f` composed with the map; the manifold may have a boundary and need be neither Hausdorff nor second countable. -/
structure SheafMap (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (M : Supermanifold.{u}) where
  /-- The map of the spaces. -/
  toContinuousMap : C(M.space, X)
  /-- The pullback of functions. -/
  pullback : ∀ V : Opens X,
    C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] M.functions (Opens.comap toContinuousMap V)
  parity_pullback : ∀ V f, (M.functions _).parity (pullback V f) = pullback V f
  pullback_restrict : ∀ {U V : Opens X} (h : U ≤ V) f, pullback U (restrictFunction I h f) =
    M.restrict (OrderHomClass.mono (Opens.comap toContinuousMap) h) (pullback V f)

/-- A map `S × ℝ^{0|1} → X` as a map of the supermanifold `S × ℝ^{0|1}`. -/
def SheafMap.ofOddPath {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {S : Supermanifold.{u}} (P : OddPath I X S) :
    SheafMap I X (oddLine S) :=
  ⟨P.toContinuousMap, P.pullback, P.parity_pullback, P.pullback_restrict⟩

end Supermanifold

end
