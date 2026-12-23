/-
Tests for the monoidal structure of finite gauge theory.
-/
import Canon.Published2.FiniteGauge.TheoryFunctor.Sanity
import Canon.Published2.FiniteGauge.TheoryMonoidal

/-!
# Tests for the monoidal structure of finite gauge theory

* The comparison of the unit objects sends a number to the constant function with this value.
* The comparison of the tensor products sends `f ⊗ f'` to the function `f f'` of the restrictions of
  a bundle to the two parts.
* So the amplitude of a disjoint union of bordisms is a tensor product, and the dimensions of the
  state spaces are multiplicative.
-/

namespace Published2.FiniteGaugeTests

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Published2.FiniteGauge
open _root_.FiniteGauge hiding amplitude isAmplitude_amplitude
open scoped TensorProduct

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' T T' : ClosedOrientedManifold d}

/-- The comparison of the unit objects sends a number to the constant function with this value. -/
theorem theoryMonoidal_unit_apply (z : ℂ)
    (τ : PathTransport (ClosedOrientedManifold.empty d).carrier G)
    (y : singularChain (ClosedOrientedManifold.empty d).carrier d) :
    (show StateSpace α hα (ClosedOrientedManifold.empty d) from
      (theoryMonoidal α hα).εIso.hom.hom z) τ y = z :=
  rfl

/-- The comparison of the tensor products sends `f ⊗ f'` to the function whose value at a bundle on
`S ⊔ S'` is the product of the values of `f` and `f'` at its restrictions to `S` and `S'`. -/
theorem theoryMonoidal_tensor_apply (f : StateSpace α hα S) (f' : StateSpace α hα S')
    (τ : PathTransport (S.sum S').carrier G) (y : singularChain S.carrier d)
    (y' : singularChain S'.carrier d) :
    (show StateSpace α hα (S.sum S') from
      ((theoryMonoidal α hα).μIso S S').hom.hom (f ⊗ₜ f')) τ (sumChainEquiv d (y, y')) =
        f (τ.comap ContinuousMap.sumInl) y * f' (τ.comap ContinuousMap.sumInr) y' :=
  productState_apply f f' τ y y'

/-- The amplitude of the disjoint union of two classes of bordisms is the tensor product of their
amplitudes. -/
theorem theoryMonoidal_map_tensor (f : S ⟶ T) (g : S' ⟶ T') :
    (theoryFunctor α hα).map (f ⊗ₘ g) = ((theoryMonoidal α hα).μIso S S').inv ≫
      ((theoryFunctor α hα).map f ⊗ₘ (theoryFunctor α hα).map g) ≫
        ((theoryMonoidal α hα).μIso T T').hom := by
  rw [Iso.eq_inv_comp]
  exact ModuleCat.MonoidalCategory.tensor_ext fun φ φ' =>
    classAmplitude_tensor_productState f g φ φ'

/-- The dimension of the state space of a disjoint union is the product of the dimensions. -/
theorem theoryMonoidal_finrank (S S' : ClosedOrientedManifold d) :
    Module.finrank ℂ ((theoryFunctor α hα).obj (S ⊗ S')) =
      Module.finrank ℂ ((theoryFunctor α hα).obj S) *
        Module.finrank ℂ ((theoryFunctor α hα).obj S') :=
  (LinearEquiv.finrank_eq ((theoryMonoidal α hα).μIso S S').toLinearEquiv).symm.trans
    (Module.finrank_tensorProduct ..)

end Published2.FiniteGaugeTests
