/-
Tests for the functor of finite gauge theory.
-/
import Canon.FiniteGauge.Amplitude.Sanity
import Canon.Published2.FiniteGauge.TheoryFunctor

/-!
# Tests for the functor of finite gauge theory

* The objects are the state spaces, and the class of a bordism goes to the amplitude of the
  bordism, which is characterised by the path integral.
* A diffeomorphism acts by the transport of states.
* A closed manifold acts by its Dijkgraaf–Witten invariant, a sphere by `1 / |G|`; so the functor
  does not send all closed manifolds to the identity.
* For the sign of the group of two elements a point goes to the zero space.
-/

namespace Published2.FiniteGaugeTests

universe u

open AlgebraicTopology BordismB CategoryTheory Published2.FiniteGauge
open _root_.FiniteGauge hiding amplitude isAmplitude_amplitude
open scoped Manifold ContDiff

variable {G : Type u} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' : ClosedOrientedManifold d}

/-- A manifold goes to its state space. -/
theorem theoryFunctor_obj (S : ClosedOrientedManifold d) :
    (theoryFunctor α hα).obj S = ModuleCat.of ℂ (StateSpace α hα S) :=
  rfl

/-- The class of a bordism goes to the amplitude of the bordism, and to no other linear map. -/
theorem theoryFunctor_map_mk_iff (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    (theoryFunctor α hα).map (Hom.mk W) = ModuleCat.ofHom Φ ↔ IsAmplitude α hα W Φ := by
  constructor
  · intro h
    have h' : classAmplitude α hα (Hom.mk W) = Φ := congrArg ModuleCat.Hom.hom h
    rw [← h']
    exact isAmplitude_amplitude α hα W
  · exact fun h => congrArg ModuleCat.ofHom (classAmplitude_mk_eq h)

/-- The class of a diffeomorphism goes to the transport of states along it. -/
theorem theoryFunctor_map_ofDiffeo_apply (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (φ : StateSpace α hα S)
    (τ' : PathTransport S'.carrier G) {y' : singularChain S'.carrier d}
    (hy' : Manifold.IsFundamentalCycle S'.orientation y') :
    (show StateSpace α hα S' from ((theoryFunctor α hα).map (Hom.ofDiffeo f hf)).hom φ) τ' y' =
      φ (τ'.comap ⟨f, f.continuous⟩)
        (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y') :=
  apply_eq_of_isAmplitude_ofDiffeo f hf (isAmplitude_amplitude α hα _) φ τ' hy'

/-- A closed manifold acts on the states of the empty manifold by the multiplication by its
Dijkgraaf–Witten invariant. -/
theorem theoryFunctor_map_closed
    (M : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)) {z : ℂ}
    (hz : IsDijkgraafWittenInvariant α hα M.orientation z) :
    (theoryFunctor α hα).map (Hom.mk M) = ModuleCat.ofHom (z • LinearMap.id) :=
  (theoryFunctor_map_mk_iff M _).2 ((isAmplitude_iff_eq_smul hz _).2 rfl)

/-- A sphere acts by `1 / |G|`. -/
theorem theoryFunctor_map_sphere (hd : 1 ≤ d) :
    (theoryFunctor α hα).map (Hom.mk (BordismB.sphere d)) =
      ModuleCat.ofHom ((Nat.card G : ℂ)⁻¹ • LinearMap.id) :=
  (theoryFunctor_map_mk_iff _ _).2 ((isAmplitude_sphere_iff_of_one_le hd hα _).2 rfl)

/-- For a group with more than one element the sphere does not act by the identity. -/
theorem theoryFunctor_map_sphere_ne_id [Nontrivial G] (hd : 1 ≤ d) :
    (theoryFunctor α hα).map (Hom.mk (BordismB.sphere d)) ≠
      𝟙 ((theoryFunctor α hα).obj (ClosedOrientedManifold.empty d)) := by
  intro h
  have h₁ := congrArg ModuleCat.Hom.hom ((theoryFunctor_map_sphere (hα := hα) hd).symm.trans h)
  have h₂ : (Nat.card G : ℂ)⁻¹ = 1 :=
    eq_of_smul_id_eq_smul_id (α := α) (hα := hα) (h₁.trans (one_smul ℂ LinearMap.id).symm)
  have h₃ := Finite.one_lt_card (α := G)
  rw [inv_eq_one, Nat.cast_eq_one] at h₂
  exact h₃.ne' h₂

/-- For the sign of the group of two elements a point goes to the zero space. -/
theorem subsingleton_theoryFunctor_obj_point
    (hα : groupCohomology.IsMulCocycleOf (1 : ℤˣ →* MulAut Circle)
      fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1) :
    Subsingleton ((theoryFunctor _ hα).obj point) := by
  have h (f : StateSpace _ hα point) : f = 0 :=
    StateSpace.eq_zero_of_point_of_ne_one (g := -1) (fun h => by
      rw [if_neg (by decide)] at h
      have h₁ := congrArg (fun z : Circle => (z : ℂ)) h
      simp only [Circle.coe_neg, Circle.coe_one] at h₁
      norm_num at h₁) f
  exact ⟨fun f g => (h f).trans (h g).symm⟩

end Published2.FiniteGaugeTests
