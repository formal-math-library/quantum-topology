import Canon.Lemmas.DAHA.NonsymmetricLift.Induced
import Canon.Lemmas.DAHA.RankOne.SphericalAction
import Canon.Lemmas.FurtherProofs.BerestSamuelson.AffineHecke
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Skein.DAHADeformation.Statements

/-!
# The conjecture of Berest and Samuelson for a knot, reduced to two properties

The statement `Skein.knot_daha_deformation_conjecture` is the conjecture for two-bridge knots; for
all knots Lean contradicts our formal reading of it, by `ConjectureProofs.DAHA.not_knot_daha_deformation_conjecture`. Of its
clauses, existence and uniqueness of the peripheral action and the nonsymmetric module hold for
every knot.
This file proves that for a given knot and parameter it is equivalent to two properties of the
nonsymmetric skein module: it embeds in its localisation, and the operator `T₀` keeps it inside
the localisation for all parameters; at trivial parameters the second property always holds.

* `ConjectureProofs.DAHA.knot_daha_deformation_iff`: the equivalence.
* `ConjectureProofs.DAHA.exists_affineHeckeOperator_one_smul`: trivial parameters.
-/

open scoped Manifold
open Metric

noncomputable section

namespace ConjectureProofs.DAHA

open Skein _root_.DAHA.RankOne

variable {A : ℂˣ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A))

/-- At trivial parameters `T₀` keeps the image of the nonsymmetric module. -/
theorem exists_affineHeckeOperator_one_smul (x : InducedModule ρ) :
    ∃ y, affineHeckeOperator A 1 1 • localizationMap A (InducedModule ρ) x =
      localizationMap A (InducedModule ρ) y := by
  have h : affineHeckeOperator A 1 1 = toDifferenceAlgebra A (s A * Y A) := by
    rw [affineHeckeOperator, inv_one, Units.val_one, sub_self, mul_zero, zero_smul, zero_smul,
      add_zero, map_zero, map_zero, one_smul]
    exact sub_eq_self.2 ((congrArg (· * _) (zero_mul _)).trans (zero_mul _))
  rw [h]
  exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩

/-- The conjecture for `K` and `A` is the injectivity of the localisation and the preservation
of the nonsymmetric module by `T₀`. -/
theorem knot_daha_deformation_iff :
    ((∃! ρ, IsKnotPeripheralAction (R := ℂ) K A ρ) ∧
    ∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
    IsNonsymmetricModule ρ (toInducedModule ρ) ∧
    Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
    ∀ t₁ t₂ : ℂˣ,
      (∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) ∧
      ∃ act : sphericalAlgebra A t₁ t₂ →ₙₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A),
        (∀ a x, localizationMap A (InducedModule ρ) (toInducedModule ρ (act a x)) =
          (a : DifferenceAlgebra ℂ A) •
            localizationMap A (InducedModule ρ) (toInducedModule ρ x)) ∧
        (∃ he, act ⟨toDifferenceAlgebra A (symmetrizer A), he⟩ = 1) ∧
        (t₁ = 1 → t₂ = 1 → ∀ w : QuantumTorus.symmetricSubalgebra A detForm,
          ∃ hw, act ⟨toDifferenceAlgebra A (symmetrizer A * ofTorus A w * symmetrizer A), hw⟩ =
            ρ w)) ↔
    ∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
      Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
      ∀ (t₁ t₂ : ℂˣ) (x : InducedModule ρ), ∃ y,
        affineHeckeOperator A t₁ t₂ • localizationMap A (InducedModule ρ) x =
          localizationMap A (InducedModule ρ) y := by
  constructor
  · rintro ⟨-, h⟩ ρ hρ
    obtain ⟨-, hi, hp⟩ := h ρ hρ
    exact ⟨hi, fun t₁ t₂ x => (hp t₁ t₂).1 _
      (deformedAlgebra_eq_adjoin A t₁ t₂ ▸ Algebra.subset_adjoin (by simp)) x⟩
  · intro h
    refine ⟨existsUnique_isKnotPeripheralAction K ℂ A, fun ρ hρ => ?_⟩
    obtain ⟨hi, hp⟩ := h ρ hρ
    refine ⟨isNonsymmetricModule_inducedModule ρ, hi, fun t₁ t₂ => ?_⟩
    have hpres := fun (a : DifferenceAlgebra ℂ A) (ha : a ∈ deformedAlgebra A t₁ t₂) =>
      exists_smul_of_mem_deformedAlgebra t₁ t₂ (hp t₁ t₂) ha
    refine ⟨hpres, exists_sphericalAlgebra_action ρ
      (hi.comp (isNonsymmetricModule_inducedModule ρ).1) t₁ t₂ ?_⟩
    rintro _ ⟨a, ha, rfl⟩ x
    obtain ⟨y, hy⟩ := hpres a ha (toInducedModule ρ x)
    have hz' : symmetrizer A • (symmetrizer A • y) = symmetrizer A • y := by
      rw [smul_smul, symmetrizer_mul_symmetrizer]
    obtain ⟨w, hw⟩ := ((isNonsymmetricModule_inducedModule ρ).2.1 (symmetrizer A • y)).2 hz'
    refine ⟨w, ?_⟩
    have e := symmetrizer_smul_localizationMap_toInducedModule ρ x
    simp only [LinearMap.coe_comp, Function.comp_apply] at e ⊢
    rw [mul_smul, e, mul_smul, hy, hw]
    exact OreLocalization.smul_div_one

end ConjectureProofs.DAHA

end
