/-
Tests of equivariant differential forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Links2.FlatForm.Line
import Canon.Lemmas.Links2.FlatForm.Moebius
import Canon.Published2.FlatForm.Equivariant

/-!
# Equivariant differential forms: tests

* A function is an equivariant form when it is an equivariant map (`isEquivariant_ofFunction_iff`).
* The exterior derivative of an equivariant form is equivariant (`isEquivariant_extDeriv`).
* The one-form `dx` on the line is equivariant under the multiplications `x ↦ a x` if these act on
  the values by the same rule, and not if they act trivially (`isEquivariant_scaling`,
  `not_isEquivariant_one`).
* For the integers, which translate the line and change the sign of the values, the equivariant
  forms are the forms on the circle with values in the Möbius bundle: `cos (π x)` and `cos (π x) dx`
  are examples (`isEquivariant_ofFunction_cos`, `isEquivariant_cos_dx`), and every continuous
  section has a zero (`exists_eq_zero`).
-/

noncomputable section

namespace Published2.FlatForm.EquivariantTests

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Γ : Type*} [Group Γ] [MulAction Γ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A function is an equivariant form of degree zero when it is an equivariant map. -/
theorem isEquivariant_ofFunction_iff (ρ : Γ →* V →L[ℝ] V) (f : M → V) :
    IsEquivariant I ρ (DifferentialForm.ofFunction I f) ↔
      ∀ (g : Γ) (x : M), f (g • x) = ρ g (f x) := by
  refine forall₂_congr fun g x => ⟨fun h => congrArg (fun α => α 0) h, fun h => ?_⟩
  ext v
  exact h

/-- The exterior derivative of a smooth equivariant form is equivariant. -/
theorem isEquivariant_extDeriv [IsManifold I ∞ M] (hΓ : ∀ g : Γ, ContMDiff I I ∞ (g • · : M → M))
    {ρ : Γ →* V →L[ℝ] V} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm I η) (h : IsEquivariant I ρ η) :
    IsEquivariant I ρ (Manifold.extDeriv I η) := by
  intro g x
  have h1 : Manifold.pullback I I (g • ·) η = fun x => (ρ g).compContinuousAlternatingMap (η x) :=
    funext (h g)
  have h2 := congrFun (Manifold.extDeriv_pullback hη (hΓ g)) x
  rw [h1] at h2
  exact h2.symm.trans (Manifold.extDeriv_comp_continuousLinearMap (ρ g) hη x)

/-! ### The line -/

/-- The one-form `dx` on the line is equivariant for the multiplications. -/
theorem isEquivariant_scaling :
    IsEquivariant 𝓘(ℝ) scaling (DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ)) := fun a x =>
  ContinuousAlternatingMap.ext fun v =>
    (pullback_dx a x v).trans (congrArg (scaling a) (dx_apply x v).symm)

/-- The one-form `dx` on the line is not invariant under the multiplications. -/
theorem not_isEquivariant_one :
    ¬ IsEquivariant 𝓘(ℝ) (1 : ℝˣ →* ℝ →L[ℝ] ℝ)
      (DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ)) := by
  intro h
  have h1 := congrArg (fun α => α fun _ => (1 : ℝ)) (h (Units.mk0 2 two_ne_zero) (1 : ℝ))
  have h2 := (pullback_dx (Units.mk0 2 two_ne_zero) 1 fun _ => 1).symm.trans
    (h1.trans (dx_apply 1 fun _ => 1))
  simp [scaling] at h2

/-! ### The Möbius bundle -/

section Moebius

attribute [local instance] translations

/-- The function `cos (π x)` is a section of the Möbius bundle over the circle. -/
theorem isEquivariant_ofFunction_cos : IsEquivariant 𝓘(ℝ) parity
    (DifferentialForm.ofFunction 𝓘(ℝ) fun x : ℝ => Real.cos (Real.pi * x)) :=
  (isEquivariant_ofFunction_iff _ _).2 cos_translation

/-- The one-form `cos (π x) dx` has values in the Möbius bundle over the circle. -/
theorem isEquivariant_cos_dx : IsEquivariant 𝓘(ℝ) parity fun x : ℝ =>
    Real.cos (Real.pi * x) • DifferentialForm.differential 𝓘(ℝ) (id : ℝ → ℝ) x :=
  isEquivariant_cos

/-- Every continuous section of the Möbius bundle has a zero. -/
theorem exists_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : IsEquivariant 𝓘(ℝ) parity (DifferentialForm.ofFunction 𝓘(ℝ) f)) : ∃ x, f x = 0 := by
  have h1 := (isEquivariant_ofFunction_iff _ _).1 h (.ofAdd 1) 0
  have h2 : Multiplicative.ofAdd (1 : ℤ) • (0 : ℝ) = 1 :=
    (add_zero ((1 : ℤ) : ℝ)).trans Int.cast_one
  have h3 : f 1 = -f 0 := by
    rw [← h2, h1]
    simp [parity, scaling]
  rcases le_total (f 0) 0 with h4 | h4
  · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h4⟩ ⟨1, h3 ▸ neg_nonneg.2 h4⟩
  · exact mem_range_of_exists_le_of_exists_ge hf ⟨1, h3 ▸ neg_nonpos.2 h4⟩ ⟨0, h4⟩

end Moebius

end Published2.FlatForm.EquivariantTests

end
