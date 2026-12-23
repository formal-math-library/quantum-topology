import Canon.Topology.Homotopy.Path
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

universe u v

open CategoryTheory Simplicial unitInterval

namespace ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two (unbased) maps `f₀ f₁ : X → Y` are *freely homotopic along the path* `u` from `f₀ x₀`
to `f₁ x₀`, written `f₀ ≃_u f₁`, if there is a homotopy `F : I × X → Y` from `f₀` to `f₁`
(`F (t, x)` at time `t`) whose track at the basepoint is `u`, i.e. `F (t, x₀) = u t` for all
`t`. For based maps into `(Y, y₀)`, `u` is a loop at `y₀`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.55.
See more: Miller, Lectures on Algebraic Topology, Proposition 46.4.
Catalogue: ht-def-freely-homotopic-along-a-path. -/
def HomotopicAlongPath (x₀ : X) (f₀ f₁ : C(X, Y)) (u : Path (f₀ x₀) (f₁ x₀)) : Prop :=
  ∃ F : f₀.Homotopy f₁, ∀ t : I, F (t, x₀) = u t

end ContinuousMap

namespace Path

variable {X : Type u} [TopologicalSpace X]

/-- A path `f : I → X` regarded as a singular 1-simplex `Δ¹ → X` of `X`, through the
homeomorphism `Δ¹ ≅ I` taking the vertex `0` to `0` and the vertex `1` to `1`; its faces are
`d₀ f = f(1)` and `d₁ f = f(0)`.

See more: Gallier, The Classification Theorem for Compact Surfaces, arXiv:0805.0562; Friedl, Algebraic
topology I-VI, Ch. 52, opening Notation; §41.2, Definition (3).
Catalogue: ht-not-homologous-paths-f-g. -/
noncomputable def toSingularSimplex (f : C(I, X)) : TopCat.toSSet.obj (TopCat.of X) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩))

/-- Two paths `f g : I → X` are *homologous*, `f ∼ g`, if the singular 1-chain `f - g` (the
paths regarded as singular 1-simplices) is the boundary of a singular 2-chain with integer
coefficients: `f - g = ∂c` for some `c ∈ C₂(X; ℤ)`. This is distinct from homotopy of paths
rel endpoints `f ≃ g` (`Path.Homotopic`). Chains are written as morphisms out of `ℤ`.

See more: Friedl, Algebraic Topology I–VI, Ch. 52, opening Notation; §41.2, Definition (3).
Catalogue: ht-not-homologous-paths-f-g. -/
def Homologous (f g : C(I, X)) : Prop :=
  ∃ c : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).X 2,
    c ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 2 1 =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (toSingularSimplex f) -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (toSingularSimplex g)

end Path
