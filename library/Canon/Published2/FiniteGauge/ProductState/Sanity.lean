import Canon.FiniteGauge.TensorSection.Sanity
import Canon.Lemmas.Links2.FiniteGauge.ProductState
import Canon.Published2.FiniteGauge.ProductState

/-!
# Tests for the product of two states
-/

namespace Published2.ProductStateTest

open _root_.FiniteGauge AlgebraicTopology BordismB
open Published2.FiniteGauge hiding productState_apply
open scoped InnerProductSpace TensorProduct

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {Y Y' : ClosedOrientedManifold d}

/-- The value of the product at the sum of the images of two chains is the product of the values at
the two chains. -/
theorem productState_apply (f : StateSpace α hα Y) (f' : StateSpace α hα Y')
    (τ : PathTransport (Y.carrier ⊕ Y'.carrier) G) (y : singularChain Y.carrier d)
    (y' : singularChain Y'.carrier d) :
    productState f f' τ
        (singularChainPush d (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier)) y +
          singularChainPush d (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier)) y') =
      f (τ.comap ContinuousMap.sumInl) y * f' (τ.comap ContinuousMap.sumInr) y' :=
  FiniteGauge.productState_apply f f' τ y y'

/-- The norm of a product is the product of the norms. -/
theorem norm_productState (f : StateSpace α hα Y) (f' : StateSpace α hα Y') :
    ‖productState f f'‖ = ‖f‖ * ‖f'‖ := by
  have h := inner_productState f f f' f'
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact_mod_cast h

/-- A product of states vanishes only if one of them does. -/
theorem productState_eq_zero_iff (f : StateSpace α hα Y) (f' : StateSpace α hα Y') :
    productState f f' = 0 ↔ f = 0 ∨ f' = 0 := by
  rw [← norm_eq_zero, norm_productState, mul_eq_zero, norm_eq_zero, norm_eq_zero]

/-- For surfaces the product is that of the invariant sections of the line bundles. -/
theorem isTensorSection_productState {G : Type} [Group G] [Finite G] {α : (Fin 3 → G) → Circle}
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {Y Y' : ClosedOrientedManifold 2} (y : FundamentalCycle Y) (y' : FundamentalCycle Y')
    (y'' : FundamentalCycle (Y.sum Y')) (f : StateSpace α hα Y) (f' : StateSpace α hα Y') :
    IsTensorSection (fun a b c => α ![a, b, c]) hα.isMulCocycle₃B
      (StateSpace₃.toLineSections y.isFundamentalCycle (StateSpace.equivThree hα Y f))
      (StateSpace₃.toLineSections y'.isFundamentalCycle (StateSpace.equivThree hα Y' f'))
      (StateSpace₃.toLineSections y''.isFundamentalCycle
        (StateSpace.equivThree hα (Y.sum Y') (productState f f'))) := by
  have h : StateSpace.equivThree hα (Y.sum Y') (productState f f') =
      StateSpace₃.tensorEquiv _ hα.isMulCocycle₃B Y Y'
        (StateSpace.equivThree hα Y f ⊗ₜ StateSpace.equivThree hα Y' f') := by
    refine Subtype.ext (funext fun τ => funext fun z => ?_)
    obtain ⟨⟨z, z'⟩, rfl⟩ := (sumChainEquiv 2).surjective z
    exact (productState_apply f f' τ z z').trans
      (StateSpace₃.tensorEquiv_tmul_apply (StateSpace.equivThree hα Y f)
        (StateSpace.equivThree hα Y' f') τ z z').symm
  rw [h]
  exact _root_.FiniteGauge.isTensorSection_toLineSections y y' y'' _ _

end Published2.ProductStateTest
