/-
Tests for pullbacks and homotopies of tangential structures.
-/
import Canon.Lemmas.Links3.Submanifold.CircleHomotopy
import Canon.Published3.Submanifold.StructureHomotopy

/-!
# Tests for pullbacks and homotopies of tangential structures

* The pullback along the identity changes nothing, and the pullback along a composite is the
  composite of the pullbacks.
* Complex conjugation reverses the framings of the unit circle.
* Homotopy is reflexive and symmetric.
* Two framings of the circle are homotopic exactly when they have the same sign.
-/

namespace Published3.Submanifold.StructureHomotopySanity

open Bundle HigherBord ComplexConjugate

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {M : {M : Set V // IsSubmanifold n M}}

/-- Property: the pullback of a structure along the identity is the structure itself. -/
theorem pullback_id [FiniteDimensional ℝ V] (σ : TangentialStructure F E M) :
    σ.pullback (ContinuousMap.id M.1) (fun x => LinearEquiv.refl ℝ (tangentSpace M.1 (x : V)))
      (continuous_snd.comp continuous_subtype_val) = σ :=
  rfl

/-- Property: the pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp [FiniteDimensional ℝ V] {L N : {M : Set V // IsSubmanifold n M}}
    (σ : TangentialStructure F E N) (φ : C(M.1, N.1)) (ψ : C(L.1, M.1))
    (Φ : ∀ x : M.1, tangentSpace M.1 (x : V) ≃ₗ[ℝ] tangentSpace N.1 (φ x : V))
    (Ψ : ∀ x : L.1, tangentSpace L.1 (x : V) ≃ₗ[ℝ] tangentSpace M.1 (ψ x : V))
    (hΦ : Continuous fun p : TangentBundle M => (Φ p.1.1 ⟨p.1.2, p.2⟩ : V))
    (hΨ : Continuous fun p : TangentBundle L => (Ψ p.1.1 ⟨p.1.2, p.2⟩ : V))
    (h : Continuous fun p : TangentBundle L => (Φ (ψ p.1.1) (Ψ p.1.1 ⟨p.1.2, p.2⟩) : V)) :
    (σ.pullback φ Φ hΦ).pullback ψ Ψ hΨ =
      σ.pullback (φ.comp ψ) (fun x => (Ψ x).trans (Φ (ψ x))) h :=
  rfl

/-- Property: a structure is homotopic to itself. -/
theorem homotopy_refl (σ : TangentialStructure F E M) : Nonempty (σ.Homotopy σ) :=
  ⟨⟨fun _ => σ, rfl, rfl, σ.continuous_total.comp continuous_snd⟩⟩

/-- Property: a homotopy of structures can be reversed. -/
theorem homotopy_symm (σ τ : TangentialStructure F E M) (h : Nonempty (σ.Homotopy τ)) :
    Nonempty (τ.Homotopy σ) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨fun t => H.stage (unitInterval.symm t), by rw [unitInterval.symm_zero, H.stage_one],
    by rw [unitInterval.symm_one, H.stage_zero],
    H.continuous_total.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩⟩

end General

/-- Example: the framings of the unit circle by two continuous nowhere vanishing functions are
homotopic exactly when the functions have the same sign. -/
theorem nonempty_homotopy_iff (σ τ : TangentialStructure ℝ (Bundle.Trivial PUnit.{1} ℝ) circle) :
    Nonempty (σ.Homotopy τ) ↔ ∀ z : circle.1, 0 <
      (σ.triv z ⟨((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ)), mul_I_mul_mem z.2 1⟩ *
        τ.triv z ⟨((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ)), mul_I_mul_mem z.2 1⟩ : ℝ) :=
  CircleFraming.nonempty_homotopy_iff σ τ

/-- Example: complex conjugation is covered by isomorphisms of the tangent lines of the unit circle,
and the pullback of a framing along it sends the unit tangent vector `I * z` at `z` to minus the
value of the framing on the unit tangent vector at the conjugate of `z`. -/
theorem pullback_conj_apply
    (σ : TangentialStructure ℝ (Bundle.Trivial PUnit.{1} ℝ) circle) (z : circle.1)
    (h : Continuous fun p : TangentBundle circle => (conjTangent p.1.1 ⟨p.1.2, p.2⟩ : ℂ)) :
    ((σ.pullback conjCircle conjTangent h).triv z
      ⟨((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ)), mul_I_mul_mem z.2 1⟩ : ℝ) =
      -σ.triv (conjCircle z) ⟨((1 : ℝ) : ℂ) * (Complex.I * (conjCircle z : ℂ)),
        mul_I_mul_mem (conjCircle z).2 1⟩ := by
  rw [← map_neg]
  refine congrArg (σ.triv (conjCircle z)) (Subtype.ext ?_)
  change conj (((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ))) =
    -(((1 : ℝ) : ℂ) * (Complex.I * conj (z : ℂ)))
  simp

end Published3.Submanifold.StructureHomotopySanity
