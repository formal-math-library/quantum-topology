/-
Tests for the isometry of state spaces induced by a diffeomorphism.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeLaws
import Canon.Published2.FiniteGauge.StateMap
import Canon.Published2.FiniteGauge.StateUnit

/-!
# Tests for the action of diffeomorphisms on states

The isometry of a composite is the composite of the isometries, that of the identity is the
identity, and that of a diffeomorphism is the amplitude of its mapping cylinder.  The exchange of
the two parts of a disjoint union exchanges the factors of a product of states.
-/

namespace Published2.FiniteGauge.StateMapTest

open _root_.FiniteGauge AlgebraicTopology BordismB
open scoped ContDiff Manifold

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' S'' : ClosedOrientedManifold d}

/-- The value of a transported state at a flat bundle and a fundamental cycle of `S'`: the bundle is
pulled back along the diffeomorphism, and the cycle is carried back by the inverse. -/
theorem stateMap_apply (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (φ : StateSpace α hα S)
    (τ' : PathTransport S'.carrier G) (y' : singularChain S'.carrier d) :
    stateMap α hα f hf φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
      (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y') :=
  rfl

/-- The isometry of a homeomorphism, for a diffeomorphism, is the isometry of the diffeomorphism. -/
theorem stateMapOfHomeomorph_toHomeomorph (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    (he : ∀ y, Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation
        (singularChainPush d (f.toHomeomorph : C(S.carrier, S'.carrier)) y)) :
    stateMapOfHomeomorph α hα f.toHomeomorph he = stateMap α hα f hf :=
  rfl

/-- On a manifold without points, where a state is a number, the number does not change. -/
theorem stateMap_stateUnitEquiv [IsEmpty S.carrier] [IsEmpty S'.carrier]
    (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f)
    (z : ℂ) : stateMap α hα f hf (stateUnitEquiv α hα S z) = stateUnitEquiv α hα S' z :=
  rfl

/-- The identity acts as the identity. -/
theorem stateMap_refl
    (h : S.orientation.Preserves S.orientation (Diffeomorph.refl (𝓡 d) S.carrier ∞))
    (φ : StateSpace α hα S) :
    stateMap α hα (Diffeomorph.refl (𝓡 d) S.carrier ∞) h φ = φ :=
  Subtype.ext (funext fun τ => funext fun y => congrArg₂ φ.1 (PathTransport.comap_id τ)
    (singularChainPush_id' d y))

/-- The isometries of two diffeomorphisms compose to the isometry of the composite. -/
theorem stateMap_trans (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (g : S'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S''.carrier)
    (hg : S'.orientation.Preserves S''.orientation g)
    (hfg : S.orientation.Preserves S''.orientation (f.trans g)) (φ : StateSpace α hα S) :
    stateMap α hα (f.trans g) hfg φ = stateMap α hα g hg (stateMap α hα f hf φ) :=
  Subtype.ext (funext fun τ => funext fun y => congrArg₂ φ.1
    (PathTransport.comap_comap τ ⟨g, g.continuous⟩ ⟨f, f.continuous⟩).symm
    (singularChainPush_comp d ⟨f.symm, f.symm.continuous⟩ ⟨g.symm, g.symm.continuous⟩ y))

/-- **The mapping cylinder.**  The isometry of a diffeomorphism is the amplitude of the bordism
attached to it, the cylinder whose outgoing end is read through the diffeomorphism. -/
theorem isAmplitude_stateMap (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    IsAmplitude α hα (ofDiffeo f hf) (stateMap α hα f hf).toLinearEquiv.toLinearMap := by
  obtain ⟨Φ, hΦ⟩ := exists_isAmplitude_bordism (α := α) (hα := hα) (ofDiffeo f hf)
  have h : Φ = (stateMap α hα f hf).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun φ => state_ext fun τ y hy => apply_eq_of_isAmplitude_ofDiffeo f hf hΦ φ τ hy
  exact h ▸ hΦ

/-- The exchange of the two parts of a disjoint union exchanges the parts of a chain. -/
theorem push_sumComm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : singularChain X d)
    (y : singularChain Y d) :
    singularChainPush d (Homeomorph.sumComm X Y : C(X ⊕ Y, Y ⊕ X)) (sumChainEquiv d (x, y)) =
      sumChainEquiv d (y, x) := by
  have h : singularChainPush d (Homeomorph.sumComm X Y : C(X ⊕ Y, Y ⊕ X))
      (singularChainPush d ContinuousMap.sumInl x + singularChainPush d ContinuousMap.sumInr y) =
      singularChainPush d ContinuousMap.sumInl y + singularChainPush d ContinuousMap.sumInr x := by
    rw [map_add, ← singularChainPush_comp, ← singularChainPush_comp, add_comm]
    rfl
  exact h

/-- Under the exchange of the two parts of a disjoint union the fundamental cycles correspond. -/
theorem isFundamentalCycle_sumComm (y : singularChain (S.sum S').carrier d) :
    Manifold.IsFundamentalCycle (S.sum S').orientation y ↔
      Manifold.IsFundamentalCycle (S'.sum S).orientation (singularChainPush d
        (Homeomorph.sumComm S.carrier S'.carrier :
          C(S.carrier ⊕ S'.carrier, S'.carrier ⊕ S.carrier)) y) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (sumChainEquiv d).surjective y
  have h := push_sumComm a b
  refine isFundamentalCycle_sumChainEquiv.trans ?_
  refine Iff.trans ?_ (iff_of_eq (congrArg _ h.symm))
  exact and_comm.trans isFundamentalCycle_sumChainEquiv.symm

/-- **The exchange of two parts** of a disjoint union carries the product of two states to their
product in the other order. -/
theorem stateMapOfHomeomorph_sumComm (f : StateSpace α hα S) (f' : StateSpace α hα S') :
    stateMapOfHomeomorph (S := S.sum S') (S' := S'.sum S) α hα
      (Homeomorph.sumComm S.carrier S'.carrier) isFundamentalCycle_sumComm (productState f f') =
        productState f' f := by
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  obtain ⟨⟨b, a⟩, rfl⟩ := (sumChainEquiv d).surjective y
  refine (congrArg (productState f f' _) (push_sumComm b a)).trans ?_
  exact (productState_apply f f' _ a b).trans
    ((mul_comm _ _).trans (productState_apply f' f τ b a).symm)

end Published2.FiniteGauge.StateMapTest
