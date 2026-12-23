/-
Tests for finite gauge theory as a topological quantum field theory.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Lemmas.Bordism.ReverseCylinder
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeAdjoint
import Canon.Published2.FiniteGauge.StateUnit.Sanity
import Canon.Published2.FiniteGauge.Theory
import Canon.Published2.FiniteGauge.TheoryFunctor.Sanity

/-!
# Tests for finite gauge theory

* The values are the state spaces and the amplitudes, the comparison maps are the constant functions
  and the products of states.
* With the inner products of the state spaces the theory is a unitary theory with values in Hilbert
  spaces: the comparison maps are isometries, and a bordism with the opposite orientation goes to
  the adjoint map.
* The theory sends a closed manifold to its Dijkgraaf–Witten invariant, and a sphere to `1 / |G|`.
  So groups of different orders have different theories.
* For the sign of the group of two elements the theory of dimension one sends a point to zero.
-/

namespace Published2.FiniteGaugeTests

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Published2.FiniteGauge
open _root_.FiniteGauge hiding amplitude isAmplitude_amplitude
open Functor.LaxMonoidal
open scoped ContDiff InnerProductSpace Manifold TensorProduct

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' : ClosedOrientedManifold d}

/-- A manifold goes to its state space. -/
theorem theory_obj (S : ClosedOrientedManifold d) :
    (theory α hα).obj S = ModuleCat.of ℂ (StateSpace α hα S) :=
  rfl

/-- The class of a bordism goes to the amplitude of the bordism, and to no other linear map. -/
theorem theory_map_mk_iff (W : BordismB S S') (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    (theory α hα).map (Hom.mk W) = ModuleCat.ofHom Φ ↔ IsAmplitude α hα W Φ :=
  theoryFunctor_map_mk_iff W Φ

/-- The comparison of the unit objects sends a number to the constant function with this value. -/
theorem theory_unit_apply (z : ℂ) (τ : PathTransport (ClosedOrientedManifold.empty d).carrier G)
    (y : singularChain (ClosedOrientedManifold.empty d).carrier d) :
    (show StateSpace α hα (ClosedOrientedManifold.empty d) from
      (ε (theory α hα).toFunctor).hom z) τ y = z :=
  rfl

/-- The comparison of the tensor products sends `f ⊗ f'` to the product of the states `f` and
`f'`. -/
theorem theory_tensor_apply (f : StateSpace α hα S) (f' : StateSpace α hα S') :
    (μ (theory α hα).toFunctor S S').hom (f ⊗ₜ f') = productState f f' :=
  rfl

/-- On a space of finite dimension every linear form is the inner product with one vector. -/
theorem bijective_innerₛₗ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Function.Bijective (innerₛₗ ℂ : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) :=
  have := FiniteDimensional.complete ℂ E
  ⟨fun _ _ h => ext_inner_right ℂ fun v => LinearMap.congr_fun h v, fun l =>
    ⟨(InnerProductSpace.toDual ℂ E).symm (LinearMap.toContinuousLinearMap l),
      LinearMap.ext fun _ => InnerProductSpace.toDual_symm_apply⟩⟩

/-- The amplitude of the bordism of a diffeomorphism preserves the inner products. -/
theorem inner_classAmplitude_ofDiffeo (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (x y : StateSpace α hα S) :
    ⟪classAmplitude α hα (Hom.ofDiffeo f hf : S ⟶ S') x,
      classAmplitude α hα (Hom.ofDiffeo f hf : S ⟶ S') y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h : (Hom.ofDiffeo f hf : S ⟶ S') ≫ (Hom.reverse (Hom.ofDiffeo f hf) : S' ⟶ S) = 𝟙 S := by
    rw [show Hom.reverse (Hom.ofDiffeo f hf) = (ClosedOrientedManifold.isoOfDiffeo f hf).inv from
      Hom.mk_eq_mk_iff.2 (ofDiffeo_reverse_equiv f hf)]
    exact (ClosedOrientedManifold.isoOfDiffeo f hf).hom_inv_id
  rw [inner_classAmplitude, ← LinearMap.comp_apply, ← classAmplitude_comp, h, classAmplitude_id,
    LinearMap.id_apply]

/-- On a line with a unit vector `e 1` every vector is its inner product with `e 1`, times `e 1`. -/
theorem apply_inner_apply_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : ℂ ≃ₗ[ℂ] E) (he : ⟪e 1, e 1⟫_ℂ = 1) (v : E) : e ⟪e 1, v⟫_ℂ = v := by
  obtain ⟨c, rfl⟩ := e.surjective v
  have h : e c = c • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, inner_smul_right, he, mul_one, h]

/-- The amplitude of a compact manifold with the opposite orientation is the inner product with the
vector of the manifold. -/
theorem classAmplitude_reverse_vector
    {e : ℂ ≃ₗ[ℂ] StateSpace α hα (ClosedOrientedManifold.empty d)} (he : ⟪e 1, e 1⟫_ℂ = 1)
    (W : ClosedOrientedManifold.empty d ⟶ S) (y : StateSpace α hα S) :
    classAmplitude α hα (Hom.reverse W : S ⟶ ClosedOrientedManifold.empty d) y =
      e ⟪classAmplitude α hα W (e 1), y⟫_ℂ :=
  (apply_inner_apply_one e he _).symm.trans (congrArg e (inner_classAmplitude W (e 1) y).symm)

/-- **The theory is hermitian.**  With the inner products of the state spaces it is a unitary theory
with values in Hilbert spaces. -/
theorem isHilbertUnitary_theory : (theory α hα).IsHilbertUnitary fun S =>
    (innerₛₗ ℂ : StateSpace α hα S →ₗ⋆[ℂ] StateSpace α hα S →ₗ[ℂ] ℂ) where
  symm S x y := (inner_conj_symm (E := StateSpace α hα S) y x).symm
  bijective S := bijective_innerₛₗ (StateSpace α hα S)
  map_ofDiffeo f hf x y := inner_classAmplitude_ofDiffeo f hf x y
  map_reverse_vector W y := by
    have h := classAmplitude_reverse_vector (α := α) (hα := hα)
      ((inner_stateUnitEquiv (S := ClosedOrientedManifold.empty d) 1 1).trans (by simp)) W y
    exact h
  map_reverse W x y := inner_classAmplitude W x y
  re_pos S x hx := (re_inner_self_pos (𝕜 := ℂ) (E := StateSpace α hα S)).2 hx
  map_μ S T x x' y y' := inner_productState (hα := hα) x x' y y'
  map_ε := (inner_stateUnitEquiv (S := ClosedOrientedManifold.empty d) 1 1).trans (by simp)

/-- The theory multiplies the states of the empty manifold by the Dijkgraaf–Witten invariant of a
closed manifold. -/
theorem theory_map_closed
    (M : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)) {z : ℂ}
    (hz : IsDijkgraafWittenInvariant α hα M.orientation z) :
    (theory α hα).map (Hom.mk M) = ModuleCat.ofHom (z • LinearMap.id) :=
  theoryFunctor_map_closed M hz

/-- Groups of different orders have different theories. -/
theorem isEmpty_theory_iso {H : Type} [Group H] [Finite H] {β : (Fin (d + 1) → H) → Circle}
    {hβ : groupCohomology.IsMulCocycleOf (1 : H →* MulAut Circle) β} (hd : 1 ≤ d)
    (h : Nat.card G ≠ Nat.card H) : IsEmpty (theory α hα ≅ theory β hβ) := by
  refine ⟨fun e => h ?_⟩
  let φ : (theoryFunctor α hα).obj (ClosedOrientedManifold.empty d) ⟶
      (theoryFunctor β hβ).obj (ClosedOrientedManifold.empty d) := e.hom.hom.hom.app _
  let ψ : (theoryFunctor β hβ).obj (ClosedOrientedManifold.empty d) ⟶
      (theoryFunctor α hα).obj (ClosedOrientedManifold.empty d) := e.inv.hom.hom.app _
  have hφ : φ ≫ ψ = 𝟙 _ := congrArg (fun f : theory α hα ⟶ theory α hα =>
    f.hom.hom.app (ClosedOrientedManifold.empty d)) e.hom_inv_id
  have h₁ : (theoryFunctor α hα).map (Hom.mk (BordismB.sphere d)) ≫ φ =
      φ ≫ (theoryFunctor β hβ).map (Hom.mk (BordismB.sphere d)) := e.hom.hom.hom.naturality _
  rw [theoryFunctor_map_sphere hd, theoryFunctor_map_sphere hd] at h₁
  let x : StateSpace α hα (ClosedOrientedManifold.empty d) := stateUnitEquiv α hα _ 1
  have h₂ : φ.hom x ≠ 0 := fun h => by
    have h' : ψ.hom (φ.hom x) = x := congrArg (fun f => f.hom x) hφ
    rw [h, map_zero] at h'
    exact one_ne_zero
      ((stateUnitEquiv α hα (ClosedOrientedManifold.empty d)).map_eq_zero_iff.1 h'.symm)
  have h₃ : (Nat.card G : ℂ)⁻¹ • φ.hom x = (Nat.card H : ℂ)⁻¹ • φ.hom x :=
    (φ.hom.map_smul (Nat.card G : ℂ)⁻¹ x).symm.trans (congrArg (fun f => f.hom x) h₁)
  exact_mod_cast inv_injective (smul_left_injective ℂ h₂ h₃)

/-- For the sign of the group of two elements a point goes to the zero space. -/
theorem subsingleton_theory_obj_point
    (hα : groupCohomology.IsMulCocycleOf (1 : ℤˣ →* MulAut Circle)
      fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1) :
    Subsingleton ((theory _ hα).obj point) :=
  subsingleton_theoryFunctor_obj_point hα

end Published2.FiniteGaugeTests
