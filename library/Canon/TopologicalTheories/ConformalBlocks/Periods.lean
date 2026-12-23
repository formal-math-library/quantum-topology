/-
Periods of meromorphic differentials against the Lagrangian subgroup of a marked surface.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Bordism.IntegralLagrangian
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periods against a subgroup of the first cohomology

A complex structure on a smooth surface is a second atlas, with values in `ℂ`, on the same space.
One-forms are fields of real-linear maps from the tangent planes to `ℂ`, so that they do not
depend on the complex atlas and can be pulled back along diffeomorphisms.  A subgroup of the
first integral cohomology, such as the Lagrangian subgroup of a marked surface, is met through
the loops whose classes are Poincaré dual to its elements.

## Main definitions

* `FarTopology.ConformalBlocks.pathIntegral`: the integral of a one-form along a path.
* `FarTopology.ConformalBlocks.IsHolomorphicFormOn`, `FarTopology.ConformalBlocks.holomorphicForms`:
  holomorphic one-forms.
* `FarTopology.ConformalBlocks.IsDualLoop`: loops Poincaré dual to a cohomology class.
* `FarTopology.ConformalBlocks.HasZeroPeriods`: vanishing periods against a subgroup.
-/

noncomputable section

open AlgebraicTopology BordismB
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

section Forms

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

variable (X) in
/-- A complex-valued one-form on a surface, with no regularity: at each point a real-linear map
of the tangent plane to `ℂ`. -/
abbrev CovectorField : Type _ :=
  (x : X) → TangentSpace (𝓡 2) x →L[ℝ] ℂ

/-- The integral of a one-form along a path, over the parameters from `0` to `1`. -/
def pathIntegral (η : CovectorField X) (γ : ℝ → X) : ℂ :=
  ∫ t in (0 : ℝ)..1, η (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))

/-- The differential `de` at `x` of a coordinate `e` with values in `ℂ`, as a linear map to
`ℂ`. -/
def coordinateDifferential (e : X → ℂ) (x : X) : TangentSpace (𝓡 2) x →L[ℝ] ℂ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x

variable [ChartedSpace ℂ X]

/-- The one-form `η` is holomorphic on `U`: in every holomorphic coordinate `e` it is `f(e) de`
over `U`, with `f` holomorphic. -/
def IsHolomorphicFormOn (η : CovectorField X) (U : Set X) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (e '' (e.source ∩ U)) ∧
      ∀ x ∈ e.source ∩ U, ∀ v : TangentSpace (𝓡 2) x,
        η x v = f (e x) * coordinateDifferential e x v

/-- A multiple of a holomorphic one-form is holomorphic. -/
theorem IsHolomorphicFormOn.const_smul {η : CovectorField X} {U : Set X}
    (h : IsHolomorphicFormOn η U) (a : ℂ) : IsHolomorphicFormOn (a • η) U := by
  intro e he
  obtain ⟨f, hf, hη⟩ := h e he
  refine ⟨fun z => a * f z, hf.const_mul a, fun x hx v => ?_⟩
  show a * η x v = a * f (e x) * coordinateDifferential e x v
  rw [hη x hx v, mul_assoc]

/-- A sum of holomorphic one-forms is holomorphic. -/
theorem IsHolomorphicFormOn.add {η η' : CovectorField X} {U : Set X}
    (h : IsHolomorphicFormOn η U) (h' : IsHolomorphicFormOn η' U) :
    IsHolomorphicFormOn (η + η') U := by
  intro e he
  obtain ⟨f, hf, hη⟩ := h e he
  obtain ⟨f', hf', hη'⟩ := h' e he
  refine ⟨fun z => f z + f' z, hf.add hf', fun x hx v => ?_⟩
  show η x v + η' x v = (f (e x) + f' (e x)) * coordinateDifferential e x v
  rw [hη x hx v, hη' x hx v, add_mul]

/-- The zero one-form is holomorphic. -/
theorem isHolomorphicFormOn_zero (U : Set X) : IsHolomorphicFormOn (0 : CovectorField X) U :=
  fun _ _ => ⟨0, differentiableOn_const 0, fun _ _ _ => by simp⟩

variable (X) in
/-- The space of holomorphic one-forms of a surface with a complex atlas. -/
def holomorphicForms : Submodule ℂ (CovectorField X) where
  carrier := {η | IsHolomorphicFormOn η Set.univ}
  zero_mem' := isHolomorphicFormOn_zero _
  add_mem' {η η'} h h' := IsHolomorphicFormOn.add (η := η) (η' := η') h h'
  smul_mem' a η h := IsHolomorphicFormOn.const_smul (η := η) h a

end Forms

section Loops

variable (S : ClosedOrientedManifold 2)

/-- The parameter of a singular one-simplex, running from `0` at the first vertex to `1`. -/
def simplexParameter : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun s => s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The first homology class of a path with equal ends at the parameters `0` and `1`. -/
def loopHomologyClass (γ : C(ℝ, S.carrier)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier) :=
  cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
    (singularChainComplexB.ofSimplex ℤ 1 (γ.comp simplexParameter))

/-- A smooth loop of period one whose homology class is Poincaré dual to the class `a`. -/
def IsDualLoop (a : singularCohomologyB ℤ S.carrier ℤ 1) (γ : ℝ → S.carrier) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ Function.Periodic γ 1 ∧
    ∃ hγ : Continuous γ, S.IsPoincareDual (q := 1) (p := 1) a (loopHomologyClass S ⟨γ, hγ⟩)

/-- The periods of `η` against `L` vanish: its integral is zero along every loop inside `U` which
is Poincaré dual to a class of `L`.  As `L` is a sum over components and every class of one
component has such loops, this covers all of `L`. -/
def HasZeroPeriods (η : CovectorField S.carrier) (U : Set S.carrier)
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) : Prop :=
  ∀ a ∈ L, ∀ γ : ℝ → S.carrier, IsDualLoop S a γ → Set.range γ ⊆ U → pathIntegral η γ = 0

end Loops

end FarTopology.ConformalBlocks

end
