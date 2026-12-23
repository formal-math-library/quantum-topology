/-
The existence of gauges.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.FirstColumn

/-!
# The existence of a gauge

A structure whose group has a cusp system and a lift to `SL(2, ℂ)` has a gauge: a nowhere
vanishing equivariant vector field that is a multiple of the vectors of the cusps high in the
cusps, completed by its companion.

## Main results

* `VolumeConjecture.Expansion.exists_gauge_of_column`
* `VolumeConjecture.Expansion.exists_isGauge`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

/-- An equivariant nowhere vanishing field is the first column of an equivariant map. -/
theorem exists_gauge_of_column {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {L : S.Γ →* SL(2, ℂ)} (hL : ∀ γ, moebius (L γ) = γ) {v : ℂ × ℝ → Fin 2 → ℂ}
    (hv : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v y) (hv0 : ∀ p, v (coords p) ≠ 0)
    (hve : ∀ (γ : S.Γ) p,
      v (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (coords p)) :
    ∃ g : UpperHalfSpace → SL(2, ℂ), ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
      (∀ (γ : S.Γ) p, g (γ • p) = L γ * g p) ∧
      ∀ p i, (g p : Matrix (Fin 2) (Fin 2) ℂ) i 0 = v (coords p) i := by
  let g : UpperHalfSpace → SL(2, ℂ) := fun p =>
    ⟨!![v (coords p) 0, companion (coords p) (v (coords p)) 0;
      v (coords p) 1, companion (coords p) (v (coords p)) 1], by
      rw [det_fin_two_of]
      exact det_companion p.t_pos (hv0 p)⟩
  refine ⟨g, fun y hy => ?_, fun γ p => ?_, fun p i => by fin_cases i <;> rfl⟩
  · obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    refine ContDiffAt.contDiffWithinAt ?_
    have h2 := contDiffAt_companion hy (hv _ hy) (hv0 p)
    refine ContDiffAt.congr_of_eventuallyEq (f := fun y i j => (!![v y 0, companion y (v y) 0;
      v y 1, companion y (v y) 1] : Matrix (Fin 2) (Fin 2) ℂ) i j) ?_ ?_
    · refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      exacts [contDiffAt_pi.1 (hv _ hy) 0, contDiffAt_pi.1 h2 0, contDiffAt_pi.1 (hv _ hy) 1,
        contDiffAt_pi.1 h2 1]
    · filter_upwards [isOpen_upperHalf.mem_nhds hy] with y' hy'
      rw [gaugeEntries, dif_pos (show 0 < y'.2 from hy')]
      rfl
  · have h1 := hve γ p
    have h2 : companion (coords (γ • p)) (v (coords (γ • p))) =
        (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ companion (coords p) (v (coords p)) := by
      rw [h1, show γ • p = moebius (L γ) p by rw [hL]; rfl, companion_moebius]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show (g (γ • p) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((L γ : Matrix (Fin 2) (Fin 2) ℂ) * (g p : Matrix (Fin 2) (Fin 2) ℂ)) i j
    fin_cases i <;> fin_cases j
    · simpa [g, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
    · simpa [g, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
    · simpa [g, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
    · simpa [g, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1

/-- **The existence of a gauge** of a structure with a cusp system and a lift of its group. -/
theorem exists_isGauge {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (L : S.Γ →* SL(2, ℂ)) (hL : ∀ γ, moebius (L γ) = γ) {ι : Type*} [Finite ι] {H : ι → SL(2, ℂ)}
    {ht : ι → ℝ} (hsys : IsCuspSystem S.Γ H ht) : ∃ g, S.IsGauge g := by
  obtain ⟨v, T, hT, hv, hv0, hve, hvc⟩ := exists_firstColumn hsys hL
  obtain ⟨g, hg, hge, hg0⟩ := exists_gauge_of_column hL hv hv0 hve
  refine ⟨g, hg, fun γ hγ p => ?_, ?_⟩
  · rw [show g (γ p) = L ⟨γ, hγ⟩ * g p from hge ⟨γ, hγ⟩ p, map_mul, hL]
  · obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above T
    refine ⟨K, hK, fun p hp => ?_⟩
    obtain ⟨γ, hγ, hK' | ⟨i, hi⟩⟩ := hcov p
    · exact absurd hK' (hp γ hγ)
    have hT0 : 0 < T i := (hsys.pos i).trans_le (hT i)
    let δ : S.Γ := ⟨γ, hγ⟩
    set D : SL(2, ℂ) := dilationMatrix (T i) hT0 with hD
    have hmove : ∀ x : UpperHalfSpace,
        δ • moebius ((L δ)⁻¹ * H i * D) x = moebius (H i) (moebius D x) := by
      intro x
      rw [map_mul, map_mul, map_inv, hL]
      show γ (γ.symm (moebius (H i) (moebius D x))) = _
      rw [IsometryEquiv.apply_symm_apply]
    refine ⟨(L δ)⁻¹ * H i * D, ⟨moebius D⁻¹ ((moebius (H i))⁻¹ (δ • p)), ?_, ?_⟩, ?_⟩
    · show 1 < (moebius D⁻¹ ((moebius (H i))⁻¹ (δ • p))).t
      have h1 := dilationMatrix_smul_t (T i) hT0 (moebius D⁻¹ ((moebius (H i))⁻¹ (δ • p)))
      rw [← moebius_apply, ← hD, map_inv, IsometryEquiv.apply_inv_self] at h1
      have h2 : T i < ((moebius (H i))⁻¹ (δ • p)).t := hi
      rw [h1] at h2
      by_contra hle
      rw [map_inv] at hle
      linarith [mul_le_of_le_one_right hT0.le (not_lt.1 hle)]
    · show moebius _ _ = p
      refine (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace).injective ?_
      exact (hmove _).trans (by rw [map_inv, IsometryEquiv.apply_inv_self,
        IsometryEquiv.apply_inv_self]; rfl)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := hvc i (moebius D x) (by
        rw [moebius_apply, hD, dilationMatrix_smul_t]
        exact lt_mul_of_one_lt_right hT0 hx)
      have he : v (coords (moebius (H i) (moebius D x))) =
          (L δ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (coords (((L δ)⁻¹ * H i * D) • x)) := by
        rw [← hve, ← hmove]
        rfl
      set q : UpperHalfSpace := ((L δ)⁻¹ * H i * D) • x
      have hcol : v (coords q) = c •
          (((L δ)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (H i) := by
        rw [← mulVec_smul, ← hc, he, ← coe_mul_mulVec, inv_mul_cancel]
        exact (one_mulVec _).symm
      have key : ((((L δ)⁻¹ * H i * D)⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
          ((((L δ)⁻¹ * H i * D)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * v (coords q) 0 +
          ((((L δ)⁻¹ * H i * D)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * v (coords q) 1 := by
        show ((((L δ)⁻¹ * H i * D)⁻¹ : SL(2, ℂ)) * (g q : Matrix (Fin 2) (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, hg0, hg0]
      refine key.trans ?_
      have h3 := congrFun (congrArg (fun u : Fin 2 → ℂ =>
        ((((L δ)⁻¹ * H i * D)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) hcol) 1
      simp only [mulVec_smul, ← coe_mul_mulVec] at h3
      rw [show ((L δ)⁻¹ * H i * D)⁻¹ * (L δ)⁻¹ = D⁻¹ * (H i)⁻¹ by group, coe_mul_mulVec] at h3
      have h4 : (((H i)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn (H i) =
          ![1, 0] := by
        have hd := (H i).det_coe
        rw [det_fin_two] at hd
        funext m
        fin_cases m <;>
          simp [cuspColumn, adjugate_fin_two, mulVec, dotProduct,
            Fin.sum_univ_two]
        · linear_combination hd
        · ring
      rw [h4] at h3
      have hDv : (dilationMatrix (T i) hT0)⁻¹ 1 0 = 0 := by
        show adjugate (dilationMatrix (T i) hT0 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
        rw [adjugate_fin_two]
        simp [dilationMatrix]
      simp [mulVec, dotProduct, Fin.sum_univ_two, hD] at h3 hDv ⊢
      rw [h3, hDv, mul_zero]

end VolumeConjecture.Expansion
