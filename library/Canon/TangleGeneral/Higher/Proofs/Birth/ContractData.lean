import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.Flatten

/-!
# The classes of births read the cubic term by its sign

The classes of births read of the cubic term only its sign on the kernel, so data with one Hessian
and cubic terms of one sign there are in them together.

## Main results

* `TangleGeneral.Higher.IsPairClass.congr_sign`: only the sign of the cubic term counts.
-/

open Set CobordismGeneral
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N} {f g : (Fin N → ℝ) → ℝ} {Λ t : ℝ}

section Class

variable {k n j : ℕ} {ι : Type*} {G : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J J' : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- **The class of births reads of the cubic term only its sign** on the kernel. -/
theorem IsPairClass.congr_sign (hH : ∀ u v, J'.hessian u v = J.hessian u v)
    (hl : J'.label = J.label)
    (hC : ∀ (v : Fin (n + 1) → ℝ) (a : ℝ), (∀ w, J.hessian v w = 0) → 0 < a * J.cubic v →
      0 < a * J'.cubic v)
    (h : IsPairClass G j J) : IsPairClass G j J' := by
  have hh : J'.hessian = J.hessian := funext fun u ↦ funext (hH u)
  refine ⟨Or.imp (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi, CriticalData.IsMorse.congr (J := slopeData 1 J)
    (J' := slopeData 1 J') hh (congrArg Prod.fst hl) hm⟩) ?_ h.1, fun a ↦ ?_⟩
  · rintro ⟨i, hi, hk, P, v, z, ⟨h₁, h₂, h₃, h₄, h₅⟩, hPv, hv0, hker, hpos, hlin, hz, hzero, hone,
      hcub⟩
    have hl' : (slopeData 1 J').label = (slopeData 1 J).label := congrArg Prod.fst hl
    have hh' : (slopeData 1 J').hessian = (slopeData 1 J).hessian := hh
    exact ⟨i, hi, hk, P, v, z, ⟨h₁, h₂, h₃, by rwa [hh'], by rwa [hh']⟩, hPv, hv0, by rwa [hh'],
      by rwa [hh'], by rwa [hl'], hz, by rwa [hl'], by rwa [hl'], hC v _ hker hcub⟩
  · have hl' : (slopeData (G a) J').label = (slopeData (G a) J).label := congrArg Prod.fst hl
    have hh' : (slopeData (G a) J').hessian = (slopeData (G a) J).hessian := hh
    have hM : (slopeData (G a) J').hessianMatrix = (slopeData (G a) J).hessianMatrix := by
      simp only [CriticalData.hessianMatrix, hh']
    have hS : ∀ u, (slopeData (G a) J').slope u = (slopeData (G a) J).slope u := fun u ↦ by
      simp only [slopeData, hl]
    obtain ⟨hm, hb⟩ := h.2 a
    refine ⟨fun hj P hP u hu hneg ↦ (hm hj P (hM ▸ hP) u hu (by rwa [← hh'])).trans_eq ?_,
      fun i hi hle hn P hP ↦ ?_⟩
    · simp only [CriticalData.morsePairing, hS, hl']
    · obtain ⟨hb₁, hb₂⟩ := hb i hi hle hn P (hM ▸ hP)
      refine ⟨fun u hu hneg ht ↦ (hb₁ u hu (by rwa [← hh'])
        (by simpa only [CriticalData.IsTimed, hl'] using ht)).trans_eq ?_, fun v hv h₁ hker ↦ ?_⟩
      · simp only [CriticalData.morsePairing, hS, hl']
      · have hker' : ∀ w, J.hessian v w = 0 := fun w ↦ (hH v w).symm.trans (hker w)
        rw [hS]
        exact hC v _ hker' (hb₂ v hv h₁ hker')

end Class

end TangleGeneral.Higher
