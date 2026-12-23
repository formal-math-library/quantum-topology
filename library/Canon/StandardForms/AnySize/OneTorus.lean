import Canon.CobordismLurie.AnyUniverse
import Canon.FurtherTheorems.ToriDetect

/-!
# The framed torus that detects invertibility, for targets of any size

The bordisms are small, while the target of a field theory may lie in any universe `w`. A theory
with such a target is a functor on the bordisms lifted to `w`, and its value at a bordism is the
value at the lift. This file says when such a theory has an invertible value, for each component of
`X`, at the torus that detects invertibility.

## Main definitions

* `StandardForms.AnySize.HasInvertibleFramedTorusValues Z`: the values of `Z` at the lifted framed
  tori are invertible.
-/

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The once-extended field theory `Z` with a target in any universe, a symmetric monoidal functor
on the lifted bordisms of dimension `1 + (k + 1)` with an `(X, E)`-structure cut along two
directions, has **invertible values at the framed tori**: in each component of `X` there are a point
`x` and a frame over it for which the value of `Z` at the lift of the torus
`(T^(k+1), x_*(θ₊₁ × θ_Lie))` is an invertible 1-morphism, one with an inverse up to invertible
2-morphisms.

See more: schommer-pries-tori-detect-invertibility p.28
See more: schommer-pries-tori-detect-invertibility p.4
Convention: one point x and one frame over x in each path component, the least that the condition for each [x] ∈ π₀X can ask; category number 2; the small bordisms are lifted to the universe of the target. -/
def HasInvertibleFramedTorusValues {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C).Obj) :
    Prop :=
  ∀ c : ZerothHomotopy X, ∃ (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x),
    ZerothHomotopy.mk x = c ∧ IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
      ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E (1 + (k + 1)) (1 + 1))) C _
        (ULift.up (FurtherTheorems.ToriDetect.framedTorus F x b))).app (op ⦋0⦌) Z)

end StandardForms.AnySize
