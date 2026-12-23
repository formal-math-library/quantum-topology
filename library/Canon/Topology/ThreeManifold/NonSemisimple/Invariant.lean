import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.Topology.Knot.RibbonTangle
import Canon.Topology.ThreeManifold.Surgery
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

open Set Topology CategoryTheory unitInterval QuantumSl2
open scoped Manifold

noncomputable section

local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

/-- A class `ω ∈ H¹(X; A) = Hom(H₁(X; ℤ), A)` (universal coefficients), by its values on loops:
homotopy invariant, additive under concatenation, invariant under change of base point; that is,
a homomorphism `π₁(X_c) → A` on each path component `X_c`, an element of `∏_c Hom(π₁ X_c, A)`.
Values on loops identify the singular cohomology `H¹(X; A)` with these classes
(`RelativeModular.OnLoopsSanity.bijective_onLoops`).
See more: bcgp-non-semisimple-tqft, §2.3, unnumbered.
Catalogue: qt-def-integral-cohomology-class. -/
structure FirstCohomologyClass (X : Type*) [TopologicalSpace X] (A : Type*) [AddCommGroup A] where
  /-- The value `ω(γ)` on a loop `γ`. -/
  toFun : ∀ {x : X}, Path x x → A
  /-- Loops homotopic rel endpoints have the same value. -/
  homotopic : ∀ {x : X} {γ γ' : Path x x}, γ.Homotopic γ' → toFun γ = toFun γ'
  /-- The value on a concatenation of loops is the sum of the values. -/
  trans : ∀ {x : X} (γ γ' : Path x x), toFun (γ.trans γ') = toFun γ + toFun γ'
  /-- The value is invariant under conjugation by a path (change of base point). -/
  conj : ∀ {x y : X} (p : Path x y) (γ : Path x x), toFun ((p.symm.trans γ).trans p) = toFun γ

namespace FirstCohomologyClass

variable {X : Type*} [TopologicalSpace X]

/-- `ω ∈ H¹(X; ℂ/2ℤ)` is *integral*: it lies in `Hom(H₁(X; ℤ), ℤ/2ℤ)`, i.e. its value on every
loop lies in `ℤ/2ℤ ⊂ ℂ/2ℤ`; a class on the empty space is integral.
A relative class `ω ∈ H¹(X, S; ℂ/2ℤ)`, for a set `S` of base points, is a
`FirstCohomologyClass.Relative X S (ℂ/2ℤ)`: it extends its restriction to `H¹(X; ℂ/2ℤ)` by values
on the paths between base points.  The source calls it integral when its restriction is, and
`ω.IsIntegral` is this predicate read on the restriction `ω.toFirstCohomologyClass`.
See more: bcgp-non-semisimple-tqft, §2.3, unnumbered.
Catalogue: qt-def-integral-cohomology-class. -/
def IsIntegral (ω : FirstCohomologyClass X ℂ₂) : Prop :=
  ∀ (x : X) (γ : Path x x), ω.toFun γ ∈ range fun n : ℤ => ((n : ℂ) : ℂ₂)

/-- The value of `ω` on a circle `γ : S¹ → X`, run counterclockwise from `γ 1`.
See more: bcgp-non-semisimple-tqft, §2.3, unnumbered.
Catalogue: qt-def-the-c-2z-coloring-g-induced-by-a-cohomology-class. -/
def evalLoop {A : Type*} [AddCommGroup A] (ω : FirstCohomologyClass X A) (γ : C(Circle, X)) : A :=
  ω.toFun (x := γ 1)
    { toContinuousMap := γ.comp (Circle.exp.comp ⟨fun t : I => 2 * Real.pi * t, by fun_prop⟩)
      source' := by
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Icc.coe_zero, mul_zero, Circle.exp_zero]
      target' := by
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Icc.coe_one, mul_one, Circle.exp_two_pi] }

end FirstCohomologyClass

namespace FirstCohomologyClass

/-- A relative class `ω ∈ H¹(X, S; A) = Hom(H₁(X, S; ℤ), A)` for a set `S` of base points of
`X` (in the source a finite set of points of a manifold): a class of `H¹(X; A)`, its
restriction, together with a value on every path between two base points, additive under
concatenation and equal to the value of the restriction on the loops at a base point; these
values are then the same on paths homotopic rel endpoints.  The restriction
`H¹(X, S; A) → H¹(X; A)` is the projection `toFirstCohomologyClass`.
For `ω ∈ H¹(X, S; ℂ/2ℤ)` the source calls `ω` integral when its restriction is:
`ω.IsIntegral` is `FirstCohomologyClass.IsIntegral` of the restriction.

See more: bcgp-non-semisimple-tqft p.8 -/
structure Relative (X : Type*) [TopologicalSpace X] (S : Set X) (A : Type*) [AddCommGroup A]
    extends FirstCohomologyClass X A where
  /-- The value on a path between two base points. -/
  onPath : ∀ {x y : X}, x ∈ S → y ∈ S → Path x y → A
  /-- The value on a concatenation of paths between base points is the sum of the values. -/
  onPath_trans : ∀ {x y z : X} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (γ : Path x y)
    (γ' : Path y z), onPath hx hz (γ.trans γ') = onPath hx hy γ + onPath hy hz γ'
  /-- On a loop at a base point the value is that of the restriction. -/
  onPath_loop : ∀ {x : X} (hx : x ∈ S) (γ : Path x x), onPath hx hx γ = toFun γ

end FirstCohomologyClass
