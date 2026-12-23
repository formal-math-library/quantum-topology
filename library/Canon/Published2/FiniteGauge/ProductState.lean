import Canon.Bordism.DisjointUnion
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Links2.FiniteGauge.SumPhase

/-!
# The product of two states

In the gauge theory with finite gauge group twisted by a cocycle, a state of a closed oriented
manifold is an invariant section of the hermitian line bundle over the flat bundles.  A flat
bundle on a disjoint union `Y ⊔ Y'` is a pair of flat bundles, and its line is the tensor product of
their lines.  So a state of `Y` and a state of `Y'` have a product, a state of `Y ⊔ Y'`.

## Main definition

* `Published2.FiniteGauge.productState f f'`: the product of a state of `Y` and a state of `Y'`.
-/

namespace Published2.FiniteGauge

open _root_.FiniteGauge AlgebraicTopology BordismB

variable {G : Type*} [Group G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}

section Product

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {f : PathTransport X G → singularChain X d → ℂ} {f' : PathTransport X' G → singularChain X' d → ℂ}

private theorem product_gauge (τ : PathTransport (X ⊕ X') G) (h : X ⊕ X' → G)
    (y : singularChain (X ⊕ X') d)
    (hf : ∀ τ h, f (τ.gauge h) ((sumChainEquiv d).symm y).1 =
      chainPhase (τ.prism α h) ((sumChainEquiv d).symm y).1 * f τ ((sumChainEquiv d).symm y).1)
    (hf' : ∀ τ h, f' (τ.gauge h) ((sumChainEquiv d).symm y).2 =
      chainPhase (τ.prism α h) ((sumChainEquiv d).symm y).2 * f' τ ((sumChainEquiv d).symm y).2) :
    f ((τ.gauge h).comap ContinuousMap.sumInl) ((sumChainEquiv d).symm y).1 *
        f' ((τ.gauge h).comap ContinuousMap.sumInr) ((sumChainEquiv d).symm y).2 =
      chainPhase (τ.prism α h) y *
        (f (τ.comap ContinuousMap.sumInl) ((sumChainEquiv d).symm y).1 *
          f' (τ.comap ContinuousMap.sumInr) ((sumChainEquiv d).symm y).2) := by
  obtain ⟨⟨y, y'⟩, rfl⟩ := (sumChainEquiv d).surjective y
  rw [chainPhase_prism_sum, Circle.coe_mul, mul_mul_mul_comm]
  simp only [LinearEquiv.symm_apply_apply] at hf hf' ⊢
  rw [← hf, ← hf']
  rfl

private theorem product_add_boundary (τ : PathTransport (X ⊕ X') G) (y : singularChain (X ⊕ X') d)
    (a : singularChain (X ⊕ X') (d + 1))
    (hf : ∀ τ a, f τ (HAdd.hAdd (β := singularChain X d) ((sumChainEquiv d).symm y).1
      (singularChainBoundary X (d + 1) a)) =
        chainPhase (τ.cochain α) a * f τ ((sumChainEquiv d).symm y).1)
    (hf' : ∀ τ a, f' τ (HAdd.hAdd (β := singularChain X' d) ((sumChainEquiv d).symm y).2
      (singularChainBoundary X' (d + 1) a)) =
        chainPhase (τ.cochain α) a * f' τ ((sumChainEquiv d).symm y).2) :
    f (τ.comap ContinuousMap.sumInl) ((sumChainEquiv d).symm (HAdd.hAdd
          (β := singularChain (X ⊕ X') d) y (singularChainBoundary (X ⊕ X') (d + 1) a))).1 *
        f' (τ.comap ContinuousMap.sumInr) ((sumChainEquiv d).symm (HAdd.hAdd
          (β := singularChain (X ⊕ X') d) y (singularChainBoundary (X ⊕ X') (d + 1) a))).2 =
      chainPhase (τ.cochain α) a * (f (τ.comap ContinuousMap.sumInl) ((sumChainEquiv d).symm y).1 *
          f' (τ.comap ContinuousMap.sumInr) ((sumChainEquiv d).symm y).2) := by
  obtain ⟨⟨a, a'⟩, rfl⟩ := (sumChainEquiv (d + 1)).surjective a
  rw [chainPhase_cochain_sum, Circle.coe_mul, mul_mul_mul_comm, ← hf, ← hf',
    singularChainBoundary_sumChainEquiv, map_add, LinearEquiv.symm_apply_apply]
  rfl

end Product

variable [Finite G] {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {Y Y' : ClosedOrientedManifold d}

private theorem isFundamentalCycle_parts {y : singularChain (Y.sum Y').carrier d} :
    Manifold.IsFundamentalCycle (Y.sum Y').orientation y ↔
      Manifold.IsFundamentalCycle Y.orientation ((sumChainEquiv d).symm y).1 ∧
        Manifold.IsFundamentalCycle Y'.orientation ((sumChainEquiv d).symm y).2 := by
  rw [← isFundamentalCycle_sumChainEquiv]
  exact iff_of_eq (congrArg _ ((sumChainEquiv d).apply_symm_apply y).symm)

/-- The **product of a state** `f` of `Y` and a state `f'` of `Y'`, in the gauge theory with finite
gauge group twisted by the cocycle `α`: a state of the disjoint union `Y ⊔ Y'`.  A flat bundle `τ`
on `Y ⊔ Y'` and a singular chain `y` on `Y ⊔ Y'` restrict to `Y` and to `Y'`, and the value of the
product at `τ` and `y` is the product of the value of `f` at the restrictions to `Y` and the value
of `f'` at the restrictions to `Y'`.

See more: freed-quinn-finite-gauge-group p.12 -/
noncomputable def productState (f : StateSpace α hα Y) (f' : StateSpace α hα Y') :
    StateSpace α hα (Y.sum Y') :=
  ⟨fun τ y => f (τ.comap ContinuousMap.sumInl) ((sumChainEquiv d).symm y).1 *
      f' (τ.comap ContinuousMap.sumInr) ((sumChainEquiv d).symm y).2,
    fun _ _ hy => (not_and_or.1 (isFundamentalCycle_parts.not.1 hy)).elim
      (fun h => mul_eq_zero_of_left (f.2.1 _ _ h) _)
      (fun h => mul_eq_zero_of_right _ (f'.2.1 _ _ h)),
    fun τ h y hy => product_gauge τ h y
      (fun τ h => f.2.2.1 τ h _ (isFundamentalCycle_parts.1 hy).1)
      (fun τ h => f'.2.2.1 τ h _ (isFundamentalCycle_parts.1 hy).2),
    fun τ y a hy => product_add_boundary τ y a
      (fun τ a => f.2.2.2 τ _ a (isFundamentalCycle_parts.1 hy).1)
      (fun τ a => f'.2.2.2 τ _ a (isFundamentalCycle_parts.1 hy).2)⟩

end Published2.FiniteGauge
