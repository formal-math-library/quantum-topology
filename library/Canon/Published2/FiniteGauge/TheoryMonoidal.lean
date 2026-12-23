/-
The monoidal structure of the functor of finite gauge theory.
-/
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeSum
import Canon.Published2.FiniteGauge.StateTensor
import Canon.Published2.FiniteGauge.TheoryFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Finite gauge theory is monoidal

The functor of finite gauge theory sends disjoint unions to tensor products: the state space of the
empty manifold is `ℂ`, and the state space of a disjoint union is the tensor product of the state
spaces of the two parts.  The amplitudes respect these isomorphisms.

## Main definition

* `Published2.FiniteGauge.theoryMonoidal α hα`: the monoidal structure of the functor
  `theoryFunctor α hα`.
-/

open BordismB CategoryTheory FiniteGauge ModuleCat.MonoidalCategory MonoidalCategory

namespace Published2.FiniteGauge

variable {G : Type} [Group G] [Finite G] {d : ℕ}

/-- The **monoidal structure of finite gauge theory**, for a finite group `G` and a cocycle `α` of
degree `d + 1`: the isomorphism from `ℂ` to the state space of the empty manifold, which sends a
number to a constant function, and the isomorphisms from the tensor product of the state spaces of
`S` and `S'` to the state space of `S ⊔ S'`, which send `f ⊗ f'` to the product of the states `f`
and `f'`.  They are natural in the bordisms, associative and unital.

See more: freed-quinn-finite-gauge-group p.12
Convention: the hermitian metrics are left out, so the isometries are given as isomorphisms of complex vector spaces. -/
noncomputable def theoryMonoidal (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    (theoryFunctor α hα).CoreMonoidal where
  εIso := (stateUnitEquiv α hα (ClosedOrientedManifold.empty d)).toModuleIso
  μIso S S' := (stateTensorEquiv α hα S S').toLinearEquiv.toModuleIso
  μIso_hom_natural_left f S' := tensor_ext fun φ φ' =>
    ((classAmplitude_tensor_productState f (𝟙 S') φ φ').trans (congrArg (productState _)
      (LinearMap.congr_fun (classAmplitude_id S') φ'))).symm
  μIso_hom_natural_right S f := tensor_ext fun φ φ' =>
    ((classAmplitude_tensor_productState (𝟙 S) f φ φ').trans (congrArg (productState · _)
      (LinearMap.congr_fun (classAmplitude_id S) φ))).symm
  associativity _ _ _ := tensor_ext₃' classAmplitude_sumAssoc
  left_unitality _ := tensor_ext fun z φ => (classAmplitude_emptySum z φ).symm
  right_unitality _ := tensor_ext fun φ z => (classAmplitude_sumEmpty φ z).symm

end Published2.FiniteGauge
