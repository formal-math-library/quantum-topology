import Canon.RepresentationTheory.GeometricLanglands.KacMoody.VectorField
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Topology.Instances.Rat

universe u v w

open Polynomial

namespace Derivation.VectorFieldSanity

/-- The derivative `d/dX` is a `k`-derivation of `k[X]`, and it is the only one sending
`X` to `1`.
Catalogue: rt-def-derivation. -/
theorem derivative_isDerivation (k : Type u) [CommRing k] :
    (∃ D : Derivation k k[X] k[X], ∀ p, D p = derivative p) ∧
      ∀ D : Derivation k k[X] k[X], D X = 1 → ∀ p, D p = derivative p := by
  refine ⟨⟨derivative', fun _ ↦ rfl⟩, fun D h p ↦ ?_⟩
  have hD : D = derivative' := derivation_ext (by rw [h]; exact derivative_X.symm)
  subst hD; rfl

/-- `ℚ[X]` with the topology pulled back along evaluation at `0` (open sets are unions of
cosets of `(X)`). -/
abbrev PolyAtZero : Type := ℚ[X]

noncomputable instance : TopologicalSpace PolyAtZero :=
  TopologicalSpace.induced (evalRingHom (0 : ℚ)) inferInstance

instance : IsTopologicalAddGroup PolyAtZero := topologicalAddGroup_induced (evalRingHom (0 : ℚ))

instance : ContinuousConstSMul ℚ PolyAtZero where
  continuous_const_smul c := by
    refine continuous_induced_rng.2 ?_
    have h (p : PolyAtZero) : evalRingHom (0 : ℚ) (c • p) = c • evalRingHom (0 : ℚ) p := by
      simp [eval_smul]
    exact ((continuous_induced_dom (f := (evalRingHom (0 : ℚ) : PolyAtZero → ℚ))).const_smul
      c).congr fun p ↦ (h p).symm

/-- Non-instance: `d/dX` is not continuous on `ℚ[X]` with the topology pulled back from
evaluation at `0` (`X` and `0` are inseparable but `X' = 1`, `0' = 0`), so it is not a vector field.
Catalogue: rt-def-vector-field-lu-topological-lie-algebra-vect-lu. -/
theorem derivative_not_mem_vectorFields :
    (derivative' : Derivation ℚ PolyAtZero PolyAtZero) ∉ Derivation.vectorFields ℚ PolyAtZero := by
  intro h
  have h' : Continuous (derivative' : Derivation ℚ PolyAtZero PolyAtZero) := h
  have hc := continuous_induced_rng.1 h'
  obtain ⟨s, -, hs⟩ :=
    isOpen_induced_iff.1 ((isClosed_singleton (x := (0 : ℚ))).isOpen_compl.preimage hc)
  have hX : (X : PolyAtZero) ∈ (evalRingHom (0 : ℚ) ∘ (derivative' : PolyAtZero → PolyAtZero)) ⁻¹'
      ({0} : Set ℚ)ᶜ := by
    show eval 0 (derivative (X : ℚ[X])) ∉ ({0} : Set ℚ)
    simp
  rw [← hs] at hX
  have h0 : (0 : PolyAtZero) ∈ (evalRingHom (0 : ℚ) : PolyAtZero → ℚ) ⁻¹' s := by simpa using hX
  rw [hs] at h0
  exact absurd (show eval 0 (derivative (0 : ℚ[X])) ∈ ({0} : Set ℚ) by simp) h0

/-- Degenerate case: on a discrete algebra every derivation is a vector field.
Catalogue: rt-def-vector-field-lu-topological-lie-algebra-vect-lu. -/
theorem vectorFields_eq_top_of_discrete (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul R A] : Derivation.vectorFields R A = ⊤ := by
  ext D
  exact ⟨fun _ ↦ trivial, fun _ ↦ (continuous_of_discreteTopology : Continuous D)⟩

end Derivation.VectorFieldSanity

namespace LieAlgebra.VectorFieldSanity

attribute [local instance 100] LieRing.ofAssociativeRing

open SemiDirectSum UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]
  {g : Type w} [LieRing g] [LieAlgebra k g] (τ : g →ₗ⁅k⁆ Derivation k A A)

/-- The coboundary `ξ ↦ τ(ξ) f` of `f ∈ O(U)`. -/
def coboundary (f : A) : g →ₗ[k] A where
  toFun ξ := τ ξ f
  map_add' ξ η := by simp
  map_smul' c ξ := by simp

/-- Characterisation (easiest instance): every coboundary `ξ ↦ τ(ξ) f` satisfies relation (1).
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem coboundary_mem_oneCocycles (f : A) : coboundary τ f ∈ oneCocycles τ := by
  show ∀ ξ η : g, τ ⁅ξ, η⁆ f = τ ξ (τ η f) - τ η (τ ξ f)
  intro ξ η
  rw [LieHom.map_lie]; rfl

/-- The image in `U°(U)` of an element of `O(U) ⋊ 𝔤`. -/
noncomputable abbrev of (x : A ⋊⁅actionLieDerivation τ⁆ g) : SmashEnvelopingAlgebra τ :=
  RingQuot.mkAlgHom k (SmashRel τ) (ι k x)

/-- Characterisation: the unit of `O(U)` is the unit of `U°(U)`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem of_one : of τ (inl _ 1) = 1 := by
  show RingQuot.mkAlgHom k (SmashRel τ) (ι k (inl _ 1)) = 1
  rw [← RingQuot.mkAlgHom_rel k (SmashRel.one (τ := τ)), map_one]

/-- Characterisation: `O(U) → U°(U)` is multiplicative.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem of_mul (a b : A) : of τ (inl _ a) * of τ (inl _ b) = of τ (inl _ (a * b)) := by
  rw [← map_mul]; exact RingQuot.mkAlgHom_rel k (SmashRel.mul a b)

/-- Degenerate case: if `O(U) = 0` then `U°(U) = 0`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem subsingleton_of_punit (σ : g →ₗ⁅k⁆ Derivation k PUnit PUnit) :
    Subsingleton (SmashEnvelopingAlgebra σ) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (RingQuot.mkAlgHom k (SmashRel σ)), RingQuot.mkAlgHom_rel k SmashRel.one]
  show (0 : SmashEnvelopingAlgebra σ) = RingQuot.mkAlgHom k (SmashRel σ) (ι k (inl _ 0))
  simp only [map_zero]

/-- Characterisation: in `U°(U)`, `[ξ, f] = τ(ξ) f`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem of_inr_commutator (ξ : g) (f : A) :
    of τ (inr _ ξ) * of τ (inl _ f) - of τ (inl _ f) * of τ (inr _ ξ) = of τ (inl _ (τ ξ f)) := by
  have h := congrArg (RingQuot.mkAlgHom k (SmashRel τ)) ((ι k).map_lie (inr _ ξ) (inl _ f))
  rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul] at h
  refine h.symm.trans ?_
  show _ = RingQuot.mkAlgHom k (SmashRel τ) (ι k (inl _ (τ ξ f)))
  congr 2
  ext
  · show ⁅(0 : A), f⁆ + τ ξ f - actionLieDerivation τ 0 0 = τ ξ f
    simp [LieRing.of_associative_ring_bracket]
  · show ⁅ξ, (0 : g)⁆ = 0
    simp

/-- Characterisation (the source's formula): `ρ_ω(1 ⊗ ξ) = 1 ⊗ ξ - ω(ξ) ⊗ 1`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem cocycleAut_inr (ω : oneCocycles τ) (ξ : g) :
    cocycleAut τ ω (of τ (inr _ ξ)) = of τ (inr _ ξ) - of τ (inl _ ((ω : g →ₗ[k] A) ξ)) := by
  have hs : cocycleShear τ ω (inr _ ξ) = inr _ ξ - inl _ ((ω : g →ₗ[k] A) ξ) := by
    ext <;> simp [cocycleShear]
  show cocycleEndo τ ω (RingQuot.mkAlgHom k (SmashRel τ) (ι k (inr _ ξ))) = _
  simp only [cocycleEndo, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply, lift_ι_apply,
    LieHom.comp_apply, hs, map_sub]

/-- Characterisation (the source's formula): `ρ_ω(f ⊗ ξ) = f ⊗ ξ - f ω(ξ) ⊗ 1`; in particular
`ρ_ω` fixes `O(U)`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem cocycleAut_inl_mul_inr (ω : oneCocycles τ) (f : A) (ξ : g) :
    cocycleAut τ ω (of τ (inl _ f) * of τ (inr _ ξ)) =
      of τ (inl _ f) * of τ (inr _ ξ) - of τ (inl _ (f * (ω : g →ₗ[k] A) ξ)) := by
  have hs : cocycleShear τ ω (inr _ ξ) = inr _ ξ - inl _ ((ω : g →ₗ[k] A) ξ) := by
    ext <;> simp [cocycleShear]
  have hf : cocycleShear τ ω (inl _ f) = inl _ f := by ext <;> simp [cocycleShear]
  show cocycleEndo τ ω (RingQuot.mkAlgHom k (SmashRel τ) (ι k (inl _ f)) *
    RingQuot.mkAlgHom k (SmashRel τ) (ι k (inr _ ξ))) = _
  simp only [map_mul, cocycleEndo, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply,
    lift_ι_apply, LieHom.comp_apply, hs, hf, map_sub, mul_sub]
  rw [of_mul]

/-- Characterisation: `ω ↦ ρ_ω` is additive, `ρ_{ω'} ∘ ρ_ω = ρ_{ω + ω'}`.
Catalogue: rt-con-automorphisms-u-u-parametrized-1-cocycles. -/
theorem cocycleAut_trans (ω ω' : oneCocycles τ) :
    (cocycleAut τ ω).trans (cocycleAut τ ω') = cocycleAut τ (ω + ω') := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext x
  show cocycleEndo τ ω' (cocycleEndo τ ω (RingQuot.mkAlgHom k (SmashRel τ) (ι k x))) =
    cocycleEndo τ (ω + ω') (RingQuot.mkAlgHom k (SmashRel τ) (ι k x))
  simp only [cocycleEndo, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply, lift_ι_apply,
    LieHom.comp_apply]
  congr 2
  ext
  · simp [cocycleShear]; abel
  · simp [cocycleShear]

end LieAlgebra.VectorFieldSanity
