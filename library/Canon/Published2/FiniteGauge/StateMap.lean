/-
Diffeomorphisms act on the states of finite gauge theory.
-/
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Links2.FiniteGauge.ProductState
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# The isometry of state spaces induced by a diffeomorphism

An orientation-preserving diffeomorphism from a closed oriented manifold `S` to a closed oriented
manifold `S'` carries the flat bundles and the fundamental cycles of `S'` back to `S`, and so the
states of `S` to states of `S'`, in the gauge theory with finite gauge group twisted by a cocycle.

## Main definitions

* `Published2.FiniteGauge.stateMapOfHomeomorph α hα e he`: the isometry of the state spaces of a
  homeomorphism that carries fundamental cycles to fundamental cycles.
* `Published2.FiniteGauge.stateMap α hα f hf`: the isometry of the state spaces of an
  orientation-preserving diffeomorphism.
-/

noncomputable section

namespace Published2.FiniteGauge

open _root_.FiniteGauge AlgebraicTopology BordismB
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' : ClosedOrientedManifold d}

private theorem push_push_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) (y : singularChain Y n) :
    singularChainPush n (e : C(X, Y)) (singularChainPush n (e.symm : C(Y, X)) y) = y := by
  rw [← singularChainPush_comp]
  have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y :=
    ContinuousMap.ext e.apply_symm_apply
  rw [h, singularChainPush_id']

private theorem isFundamentalCycle_push_symm {e : S.carrier ≃ₜ S'.carrier}
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d e y))
    (y' : singularChain S'.carrier d) : Manifold.IsFundamentalCycle S'.orientation y' ↔
      Manifold.IsFundamentalCycle S.orientation (singularChainPush d e.symm y') := by
  rw [he, push_push_symm]

/-- The function `(τ', y') ↦ φ (e^* τ') (e⁻¹_* y')` of the path transports and the chains of `S'`
that a state `φ` of `S` gives is a state of `S'`. -/
private theorem comp_mem_stateSubmodule {e : S.carrier ≃ₜ S'.carrier}
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d e y))
    (φ : StateSpace α hα S) :
    (fun (τ' : PathTransport S'.carrier G) (y' : singularChain S'.carrier d) =>
      φ (τ'.comap e) (singularChainPush d e.symm y')) ∈ stateSubmodule α S' := by
  refine ⟨fun τ' y' hy' => φ.2.1 _ _ fun h => hy' ((isFundamentalCycle_push_symm he _).2 h),
    fun τ' h y' hy' => ?_, fun τ' y' a' hy' => ?_⟩
  · have e₁ : (τ'.comap (e : C(S.carrier, S'.carrier))).prism α (h ∘ e) =
        (τ'.prism α h) ∘ singularSimplexMap d (e : C(S.carrier, S'.carrier)) := rfl
    refine (φ.2.2.1 (τ'.comap (e : C(S.carrier, S'.carrier))) (h ∘ e) _
      ((isFundamentalCycle_push_symm he _).1 hy')).trans ?_
    rw [e₁, ← chainPhase_singularChainPush, push_push_symm]
  · have e₁ : (τ'.comap (e : C(S.carrier, S'.carrier))).cochain α =
        (τ'.cochain α) ∘ singularSimplexMap (d + 1) (e : C(S.carrier, S'.carrier)) := rfl
    have h := φ.2.2.2 (τ'.comap (e : C(S.carrier, S'.carrier))) _
      (singularChainPush (d + 1) (e.symm : C(S'.carrier, S.carrier)) a')
      ((isFundamentalCycle_push_symm he _).1 hy')
    rw [e₁, ← chainPhase_singularChainPush, push_push_symm] at h
    refine Eq.trans (congrArg (φ (τ'.comap (e : C(S.carrier, S'.carrier)))) ?_) h
    exact (map_add (singularChainPush d (e.symm : C(S'.carrier, S.carrier))) _ _).trans
      (congrArg _ (singularChainBoundary_singularChainPush (d + 1) _ a').symm)

/-- The linear isomorphism of the state spaces given by `(τ', y') ↦ φ (e^* τ') (e⁻¹_* y')`. -/
private def stateLinearEquiv (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) (e : S.carrier ≃ₜ S'.carrier)
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d e y)) :
    StateSpace α hα S ≃ₗ[ℂ] StateSpace α hα S' where
  toFun φ := ⟨_, comp_mem_stateSubmodule he φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨_, comp_mem_stateSubmodule (isFundamentalCycle_push_symm he) ψ⟩
  left_inv φ := Subtype.ext (funext fun τ => funext fun y => congrArg₂ φ.1
    (PathTransport.comap_comap_symm e.symm τ) (push_push_symm e.symm d y))
  right_inv ψ := Subtype.ext (funext fun τ' => funext fun y' => congrArg₂ ψ.1
    (PathTransport.comap_comap_symm e τ') (push_push_symm e d y'))

/-- Carrying states along a homeomorphism in this way does not change their inner product. -/
private theorem inner_eq_of_apply {e : S.carrier ≃ₜ S'.carrier}
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d e y))
    {f : StateSpace α hα S ≃ₗ[ℂ] StateSpace α hα S'}
    (hf : ∀ φ τ' y', f φ τ' y' = φ (τ'.comap e) (singularChainPush d e.symm y'))
    (φ ψ : StateSpace α hα S) : ⟪f φ, f ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hy := isFundamentalCycle_stateCycle S
  rw [inner_eq_bundleIntegral φ ψ hy, inner_eq_bundleIntegral _ _ ((he _).1 hy)]
  have h := bundleIntegral_comap_homeomorph e ∅ Set.univ
    (fun τ' : PathTransport S'.carrier G => conj (φ (τ'.comap e) (stateCycle S)) *
      ψ (τ'.comap e) (stateCycle S)) fun τ' k _ _ _ =>
        conj_mul_gauge φ ψ (τ'.comap e) (k ∘ e) hy
  have e₁ : singularChainPush d (e.symm : C(S'.carrier, S.carrier))
      (singularChainPush d (e : C(S.carrier, S'.carrier)) (stateCycle S)) = stateCycle S :=
    push_push_symm e.symm d (stateCycle S)
  have e₂ : ∀ τ : PathTransport S.carrier G,
      (τ.comap (e.symm : C(S'.carrier, S.carrier))).comap (e : C(S.carrier, S'.carrier)) = τ :=
    fun τ => PathTransport.comap_comap_symm e.symm τ
  simp only [hf, e₁]
  simp only [e₂, Set.preimage_empty, Set.mem_univ, Set.ofPred_true] at h
  exact h.symm

/-- The **isometry of state spaces of a homeomorphism** `e` from `S` to `S'` under which the
fundamental cycles of the two closed oriented manifolds correspond, in the gauge theory with finite
gauge group twisted by the cocycle `α`.  It sends a state `φ` of `S` to the state
`(τ', y') ↦ φ (e^* τ') (e⁻¹_* y')` of `S'`: a flat bundle, given by its path transport `τ'`, is
pulled back along `e`, and a fundamental cycle `y'` is pushed forward along the inverse of `e`.

See more: freed-quinn-finite-gauge-group p.12
Convention: the source has orientation-preserving diffeomorphisms; here smoothness is not used, and the orientations are compared by the fundamental cycles. -/
def stateMapOfHomeomorph (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) (e : S.carrier ≃ₜ S'.carrier)
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush d e y)) :
    StateSpace α hα S ≃ₗᵢ[ℂ] StateSpace α hα S' :=
  (stateLinearEquiv α hα e he).isometryOfInner (inner_eq_of_apply he fun _ _ _ => rfl)

/-- The **isometry of state spaces of a diffeomorphism**: an orientation-preserving diffeomorphism
`f` from the closed oriented manifold `S` to the closed oriented manifold `S'` induces an isometry
`f_* : E(S) → E(S')` of the state spaces of the gauge theory with finite gauge group twisted by the
cocycle `α`.  It sends a state `φ` of `S` to the state `(τ', y') ↦ φ (f^* τ') (f⁻¹_* y')` of `S'`.

See more: freed-quinn-finite-gauge-group p.12 -/
def stateMap (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f) :
    StateSpace α hα S ≃ₗᵢ[ℂ] StateSpace α hα S' :=
  stateMapOfHomeomorph α hα f.toHomeomorph fun y =>
    ⟨fun hy => hy.push_diffeomorph f hf, fun hy => by
      have h := hy.push_diffeomorph f.symm (hf.of_inverse f.apply_symm_apply
        (f.contMDiff.mdifferentiable (by simp)) (f.symm.contMDiff.mdifferentiable (by simp)))
      have e : singularChainPush d (f.toHomeomorph.symm : C(S'.carrier, S.carrier))
          (singularChainPush d (f.toHomeomorph : C(S.carrier, S'.carrier)) y) = y :=
        push_push_symm f.toHomeomorph.symm d y
      exact e ▸ h⟩

end Published2.FiniteGauge
