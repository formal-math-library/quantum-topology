import Canon.Published2.AffineEquivariant
import Canon.Published2.FlatForm.Equivariant
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for maps that are equivariant for an affine action

The cocycle of such a map, constant maps, an example on the line and one that fails, and the
differential of the map as an equivariant form.
-/

namespace Published2.AffineEquivariant.Sanity

open scoped Manifold ContDiff

section Algebra

universe u

variable {k Γ V : Type u} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V] {M : Type*}
  [MulAction Γ M] {ρ : Representation k Γ V} {c d : Γ → V} {f f' : M → V}

/-- The function `c` of an equivariant map is a cocycle. -/
theorem mem_cocycles (h : IsEquivariant ρ c f) (p : M) :
    c ∈ groupCohomology.cocycles₁ (Rep.of ρ) := by
  rw [groupCohomology.mem_cocycles₁_iff]
  intro g g'
  have h1 := h (g * g') p
  rw [mul_smul, h, h, map_add, map_mul, Module.End.mul_apply, add_assoc] at h1
  exact (add_left_cancel h1).symm

/-- There is a constant equivariant map exactly when the cocycle is a coboundary. -/
theorem exists_const_iff [Nonempty M] : (∃ v, IsEquivariant ρ c fun _ : M => v) ↔
    c ∈ groupCohomology.coboundaries₁ (Rep.of ρ) := by
  obtain ⟨p⟩ := ‹Nonempty M›
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨-v, funext fun g => ?_⟩
    have h := hv g p
    change ρ g (-v) - -v = c g
    rw [map_neg, sub_neg_eq_add, neg_add_eq_iff_eq_add, ← h]
  · rintro ⟨v, rfl⟩
    refine ⟨-v, fun g _ => ?_⟩
    change -v = ρ g (-v) + (ρ g v - v)
    rw [map_neg]
    abel

/-- Two maps that are equivariant for the same cocycle differ by a map that commutes with the
action of the group. -/
theorem sub (h : IsEquivariant ρ c f) (h' : IsEquivariant ρ c f') (g : Γ) (p : M) :
    (f - f') (g • p) = ρ g ((f - f') p) := by
  simp [h g p, h' g p]

end Algebra

/-- The identity of the line is equivariant for the translations, with trivial linear action. -/
theorem isEquivariant_id : IsEquivariant (1 : Representation ℝ (Multiplicative ℝ) ℝ)
    Multiplicative.toAdd (id : ℝ → ℝ) :=
  fun g p => add_comm (Multiplicative.toAdd g) p

/-- The identity of the line is not invariant under the translations. -/
theorem not_isEquivariant_id :
    ¬IsEquivariant (1 : Representation ℝ (Multiplicative ℝ) ℝ) 0 (id : ℝ → ℝ) := fun h => by
  simpa using h (.ofAdd 1) 0

/-- The differential of an equivariant map is an equivariant form. -/
theorem isEquivariant_differential {E H M V Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Group Γ] [MulAction Γ M]
    (hΓ : ∀ g : Γ, MDifferentiable I I (g • · : M → M)) {ρ : Representation ℝ Γ V}
    {σ : Γ →* V →L[ℝ] V} (hσ : ∀ g v, ρ g v = σ g v) {c : Γ → V} {f : M → V}
    (hf : MDifferentiable I 𝓘(ℝ, V) f) (h : IsEquivariant ρ c f) :
    FlatForm.IsEquivariant I σ (DifferentialForm.differential I f) := by
  intro g x
  have h1 := ((hf (g • x)).hasMFDerivAt.comp x (hΓ g x).hasMFDerivAt)
  have h2 := (((σ g).hasFDerivAt.add_const (c g)).hasMFDerivAt.comp x (hf x).hasMFDerivAt)
  have h3 : f ∘ (g • ·) = (fun v => σ g v + c g) ∘ f := funext fun p => by
    simp [h g p, hσ]
  rw [h3] at h1
  ext v
  exact congrArg (fun L => L (v 0)) (hasMFDerivAt_unique h1 h2)

end Published2.AffineEquivariant.Sanity
