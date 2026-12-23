import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleBands
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.MarkedTwists
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding

/-!
# The bands across the holes on one side of the chord

The embedding of the surface without its point furthest to the left keeps the sides and the
sheets and translates the upper edges of the holes, so it carries the band across a hole on the
upper side to one from the edge of the next hole of the next surface to the rim, although not to
the band across that hole.

## Main results

* `Canon.StandardSurface.isHoleBand_sideEmbedding_arcBand`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g k : ℕ}

/-- The image of the band across a hole is a band from the edge of the next hole to the rim. -/
theorem isHoleBand_sideEmbedding_arcBand (hg : 0 < g) (hk : k < g) :
    IsHoleBand (g + 1) true (k + 1) (sideEmbedding g ∘ puncturedArcBand g true hk) := by
  have hb₀ := isHoleBand_arcBand hk true
  have hp : ∀ u, (puncturedArcBand g true hk u).1 = arcBand g k true u := fun _ => rfl
  have hw : ∀ u, plane (arcBand g k true u) ∈ sideDomain g := fun u =>
    hp u ▸ plane_mem_sideDomain hg (ne_base _)
  have he : ∀ u, incl (sideEmbedding g (puncturedArcBand g true hk u)) =
      sidePoint g (incl (arcBand g k true u)) := fun u => incl_sideEmbedding hg _
  have hμ : ∀ u, 0 < √(sideStretch g (plane (arcBand g k true u))) := fun u =>
    Real.sqrt_pos.2 (profile_sidePlane hg (hw u)).1
  refine ⟨(isAnnularBand_puncturedArcBand true hk).comp_of_injective
    (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
    (fun x => (isOrientationPreserving_sideEmbedding hg x).bijective),
    fun u => ?_, fun u τ h => ?_, fun u h => ?_, fun t => ?_, fun t => ?_⟩
  · have hs := (squeezeScale_spec (hw u) 0).1
    have hp' := zero_lt_one.trans_le (one_le_pushScale hg (fromCentre (plane (arcBand g k true u))))
    have hy : 0 < incl (arcBand g k true u) 1 := by
      simpa [sign] using (arcBand_coord hk true u).2
    show 0 < sign true * incl (sideEmbedding g (puncturedArcBand g true hk u)) 1
    rw [he]
    simpa [sign, sidePoint, sidePlane, plane, radialPush] using mul_pos hs (mul_pos hp' hy)
  · show 0 ≤ sign τ * incl (sideEmbedding g (puncturedArcBand g true hk u)) 2
    rw [he, show sidePoint g (incl (arcBand g k true u)) 2 =
      √(sideStretch g (plane (arcBand g k true u))) * incl (arcBand g k true u) 2 from rfl,
      mul_left_comm]
    exact mul_nonneg (hμ u).le (hb₀.sheet u τ h)
  · show incl (sideEmbedding g (puncturedArcBand g true hk u)) 2 ≠ 0
    rw [he]
    exact mul_ne_zero (hμ u).ne' (hb₀.height u h)
  · refine isEmbedding_incl.injective ?_
    have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    have hi := incl_arcBand_half hk true t
    have ha := abs_lt.1 (abs_arcAbscissa (k := k) t)
    simp only [holeAbscissa] at ha
    have hh : holeEdge k (arcAbscissa k t) ^ 2 ≤ 1 := by
      rw [holeEdge, Real.sq_sqrt' ]
      exact max_le (by nlinarith) zero_le_one
    rw [show (sideEmbedding g ∘ puncturedArcBand g true hk) (1 / 2, t) =
        sideEmbedding g (puncturedArcBand g true hk (1 / 2, t)) from rfl,
      incl_sideEmbedding_of_le hg _ ?_ ?_, hp, hi,
      incl_arcBand_half (Nat.succ_lt_succ hk) true t]
    · refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [arcAbscissa, holeAbscissa, holeEdge, sign]
      ring_nf
    · rw [hp, hi]
      simp [sign]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [hp, hi]
      simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
  · obtain ⟨-, hρ⟩ := sideRatio_mul hg (hw (0, t))
    have h0 : rimFactor g (plane (arcBand g k true (0, t))) = 0 := by
      simpa [factor, rimFactor, plane] using hb₀.outer t
    rw [h0, mul_zero] at hρ
    show factor (g + 1) none (incl (sideEmbedding g (puncturedArcBand g true hk (0, t)))) = 0
    rw [he]
    simpa [factor, rimFactor, plane, sidePoint] using hρ

end Canon.StandardSurface

end
