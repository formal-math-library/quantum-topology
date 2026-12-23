/-
Linking numbers of homology classes in the 3-sphere and positive push-offs of Seifert surfaces.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Knot.LinkingNumber
import Canon.Knot.Seifert
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The data behind a Seifert matrix in the 3-sphere

The Seifert matrix of a Seifert surface `F` of an oriented knot of the 3-sphere has as entries the
linking numbers of a basis of `H₁(F; ℤ)` with its image under the positive push-off
`F → S³ ∖ F`.  This file names the three notions in that sentence that concern the sphere itself.

## Main definitions

* `StandardForms.Blanchfield.curveClass c`: the class in `H₁(X; ℤ)` of a closed curve `c` of `X`.
* `StandardForms.Blanchfield.IsLinkingNumber a b n`: `n` is the linking number of the classes `a`
  and `b` in the first homology of two disjoint subsets of the 3-sphere.
* `StandardForms.Blanchfield.IsPositivePushOff K F f`: the map `f : F → S³ ∖ F` pushes the
  Seifert surface `F` of the oriented knot `K` off itself to its positive side.
-/

open CategoryTheory AlgebraicTopology Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace StandardForms.Blanchfield

/-- The **class of a closed curve** `c : S¹ → X` in the first integral singular homology of `X`:
the class of the singular `1`-simplex that runs once counterclockwise round `c`, starting at
`c 1`.

See more: standard textbooks
Convention: the circle is the unit circle of `ℂ`, counterclockwise, and the simplex is `x ↦ c (exp (2πi x₁))` in barycentric coordinates `(x₀, x₁)`. -/
def curveClass {X : Type} [TopologicalSpace X] (c : C(Circle, X)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1
    (singularChainComplexB.ofSimplex ℤ 1
      (c.comp (Circle.exp.comp ⟨fun x : stdSimplex ℝ (Fin 2) => 2 * Real.pi * x.1 1,
        continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩)))

/-- The integer `n` is the **linking number** of the classes `a ∈ H₁(A; ℤ)` and `b ∈ H₁(B; ℤ)` of
two disjoint subsets `A`, `B` of the 3-sphere: `a` and `b` are sums of classes of closed curves
`α i` in `A` and `β j` in `B`, and `n` is the sum over all pairs `(i, j)` of their linking numbers
`m i j`.  The linking number of a pair of smooth curves is the Gauss linking number of the curves
of `ℝ³` that an orientation-preserving rotation of the inverse stereographic projection takes to
them.

See more: standard textbooks
Convention: a relation with at most one value, bilinear and symmetric; it has one on sums of classes of smooth closed curves, as all classes of open sets and smooth surfaces are; an empty sum is 0; the sphere is oriented so that `Knot.stereoInv` preserves orientation, as for `Knot.Link.sphereLinkingNumber`. -/
def IsLinkingNumber {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B))
    (n : ℤ) : Prop :=
  Disjoint A B ∧
    ∃ (p q : ℕ) (α : Fin p → C(Circle, A)) (β : Fin q → C(Circle, B))
      (m : Fin p → Fin q → ℤ),
      ∑ i, curveClass (α i) = a ∧ ∑ j, curveClass (β j) = b ∧
      (∀ i j, ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
        (x y : ℝ → EuclideanSpace ℝ (Fin 3)),
        LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
          = 1 ∧
        ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
        (∀ s, ((α i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (x s))) ∧
        (∀ s, ((β j (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (y s))) ∧
        m i j = Knot.curveLinkingNumber x y) ∧
      n = ∑ i, ∑ j, m i j

/-- The map `f : F → S³ ∖ F` is a **positive push-off** of the Seifert surface `F` of the
oriented knot `K`: `F` is oriented so that the knot is its oriented boundary, `ν` is the positive
unit normal field of `F` in the sphere, and `f` moves every point of `F` a little along `ν`, so
little that no shorter displacement meets `F` again.  In detail, for a curve in `F` that leaves a
point `x` with velocity `w`, `ν x` is orthogonal to `x` and to `w`, and
`det (x, w, ν x, K') ≥ 0` where `x` is on the knot; `f x` is the point of the sphere in the
direction of `x + ε ν x`.

See more: livingston-survey-knot-concordance p.4
Convention: a surface is a subset, as in `Knot.IsSeifertSurface`; its orientation is the one with oriented boundary `K`, outward vector first, and a tangent frame followed by the positive normal is positive in the sphere oriented outward normal first. -/
def IsPositivePushOff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ)) : Prop :=
  Knot.IsSeifertSurface K F ∧
    ∃ (ν : C(F, EuclideanSpace ℝ (Fin 4))) (ε : ℝ), 0 < ε ∧
      (∀ x : F, ‖ν x‖ = 1 ∧
        ⟪ν x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0) ∧
      (∀ (x : F) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
        γ 0 = ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) →
        (∀ s, 0 ≤ s → ∃ y : F,
          γ s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) →
        HasDerivWithinAt γ w (Set.Ici 0) 0 →
          ⟪ν x, w⟫ = 0 ∧
            ∀ s, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = K 0 s →
              0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (ν x).ofLp,
                (deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ x y : F,
        (Real.sqrt (1 + δ ^ 2))⁻¹ •
          (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + δ • ν x) ≠
            ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x : F, ((f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        (Real.sqrt (1 + ε ^ 2))⁻¹ •
          (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + ε • ν x)

end StandardForms.Blanchfield
