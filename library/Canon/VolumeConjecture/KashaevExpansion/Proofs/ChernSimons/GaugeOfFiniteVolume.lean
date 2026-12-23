/-
Gauges of structures of finite volume.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence

/-!
# Gauges of structures of finite volume

The cusp coordinates of a structure of finite volume form a cusp system, so the structure has a
gauge as soon as its group lifts to `SL(2, ℂ)`.

## Main results

* `VolumeConjecture.Expansion.exists_isGauge_of_volume_lt_top`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure
open SpineCalculus.InfinitesimalRigidity (cuspTranslation IsCuspSystem cuspTranslation_apply)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The cusp coordinates of a structure form a cusp system at height one. -/
theorem isCuspSystem_of_isCuspCoordinates {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
    {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) :
    IsCuspSystem S.Γ g fun _ => (1 : ℝ) := by
  refine ⟨fun _ => one_pos, fun i j γ hγ p hp hγp => ?_, fun i => ?_, ?_⟩
  · have hne : (γ '' horoball (g i) ∩ horoball (g j)).Nonempty :=
      ⟨γ (moebius (g i) p), ⟨_, ⟨p, hp, rfl⟩, rfl⟩,
        ⟨(moebius (g j))⁻¹ (γ (moebius (g i) p)), hγp,
          (moebius (g j)).apply_inv_self (γ (moebius (g i) p))⟩⟩
    obtain ⟨hij, hcl⟩ := h.eq_of_nonempty i j γ hγ hne
    obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hcl
    exact ⟨hij, w, eq_conj_translation hw⟩
  · refine ⟨closedBall 0 (‖a i‖ + ‖b i‖), isCompact_closedBall _ _, fun z => ?_⟩
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (h.linearIndependent i) z
    refine ⟨(-x : ℤ) * a i + (-y : ℤ) * b i, ?_, mem_closedBall_zero_iff.2 ?_⟩
    · have hmem : ∀ (γ : S.Γ) (c : ℂ), (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift c p) → ∀ n : ℤ, cuspTranslation (g i) (n * c) ∈ S.Γ := by
        intro γ c hc n
        have e : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n = cuspTranslation (g i) (n * c) := by
          rw [eq_conj_translation hc, conj_zpow, translation_zpow]
          rfl
        exact e ▸ S.Γ.zpow_mem γ.2 n
      rw [SpineCalculus.InfinitesimalRigidity.cuspTranslation_add]
      exact S.Γ.mul_mem (hmem _ _ (h.shift_meridian i) _) (hmem _ _ (h.shift_longitude i) _)
    · rwa [show z + ((-x : ℤ) * a i + (-y : ℤ) * b i) = z - (x * a i + y * b i) by
        push_cast; ring]
  · obtain ⟨K, hK, hcov⟩ := h.exists_cover
    refine ⟨K, hK, fun p => ?_⟩
    obtain ⟨γ, hγ, hp | hp⟩ := hcov p
    · exact ⟨γ, hγ, Or.inl hp⟩
    · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hp
      refine ⟨γ, hγ, Or.inr ⟨i, ?_⟩⟩
      rw [← he]
      exact lt_of_lt_of_eq hq (congrArg UpperHalfSpace.t (IsometryEquiv.inv_apply_self _ q).symm)

/-- **A structure of finite volume with a lift of its group has a gauge.** -/
theorem exists_isGauge_of_volume_lt_top (hS : S.volume < ⊤) (L : S.Γ →* SL(2, ℂ))
    (hL : ∀ γ, moebius (L γ) = γ) : ∃ g, S.IsGauge g := by
  obtain ⟨k, m, l, g, a, b, h⟩ :=
    exists_isCuspCoordinates (fun γ hγ => MonoidHom.mem_range.2 ⟨L ⟨γ, hγ⟩, hL _⟩) hS
  exact exists_isGauge S L hL (isCuspSystem_of_isCuspCoordinates h)

end VolumeConjecture.Expansion
