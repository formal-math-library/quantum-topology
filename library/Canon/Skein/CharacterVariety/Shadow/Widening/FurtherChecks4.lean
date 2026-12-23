import Canon.Skein.CharacterVariety.Shadow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FiniteTypeSurface

namespace FurtherChecks3

/-- The centre of the polygon model: the point of `F̄ = ClosedSurface g` glued from the centre `0`
of the disc, an interior point and so its own class.
See more: fkl-unicity, §5.2, unnumbered (p. 32, prose) (auxiliary; a puncture of `F = F̄ ∖ V`).
Catalogue: qt-def-the-quotient-variety-x0-f. -/
def centre (g : ℕ) : ClosedSurface g :=
  Quotient.mk _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Only the centre `0` of the disc is glued to the centre of the polygon model.
See more: fkl-unicity, §5.2, unnumbered (p. 32, prose) (auxiliary; a puncture of `F = F̄ ∖ V`).
Catalogue: qt-def-the-quotient-variety-x0-f. -/
theorem eq_zero_of_mk_eq_centre {g : ℕ} (z : Metric.closedBall (0 : ℂ) 1)
    (h : (Quotient.mk _ z : ClosedSurface g) = centre g) : (z : ℂ) = 0 := by
  have h' := Quotient.exact h
  simp only [Setoid.ker_def, Canon.Skein.polygonCode, norm_zero, zero_lt_one, if_true] at h'
  split_ifs at h' with hz
  exact Sum.inl.inj h'

/-- The surface `F_{g,1} = F̄ ∖ {centre}` of genus `g` with one puncture is path-connected: it is
the image of `ℂ ∖ {0}` under `w ↦ [w / max 1 ‖w‖]`.
See more: fkl-unicity, §5.2, unnumbered (p. 32, prose) (auxiliary; the hypothesis of
`H¹(F̄; ℤ/2) ⊆ H¹(F; ℤ/2)`, met for one punctured surface).
Catalogue: qt-def-the-quotient-variety-x0-f. -/
instance pathConnectedSpace_compl_centre (g : ℕ) :
    PathConnectedSpace (FiniteTypeSurface g {centre g}) := by
  have hS : PathConnectedSpace ({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0)
  have hm : ∀ w : ℂ, 0 < max 1 ‖w‖ := fun w => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr : ∀ w : ℂ, (max 1 ‖w‖)⁻¹ • w ∈ Metric.closedBall (0 : ℂ) 1 := fun w => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hm w)), inv_mul_le_iff₀ (hm w), mul_one]
    exact le_max_right _ _
  have hv : ∀ w : ({0}ᶜ : Set ℂ),
      (Quotient.mk _ ⟨(max 1 ‖(w : ℂ)‖)⁻¹ • (w : ℂ), hr w⟩ : ClosedSurface g) ∉
        ({centre g} : Finset (ClosedSurface g)) := fun w h => by
    have h0 := eq_zero_of_mk_eq_centre _ (Finset.mem_singleton.1 h)
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact (inv_pos.2 (hm w)).ne' h1
    · exact w.2 h1
  refine Function.Surjective.pathConnectedSpace
    (f := fun w : ({0}ᶜ : Set ℂ) => (⟨_, hv w⟩ : FiniteTypeSurface g {centre g})) ?_ ?_
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    have hz : (z : ℂ) ≠ 0 := fun h0 => hx (Finset.mem_singleton.2 (by
      rw [centre]
      exact congrArg (Quotient.mk _) (Subtype.ext h0)))
    refine ⟨⟨z, hz⟩, Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext ?_))⟩
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    change (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = z
    rw [max_eq_left h1, inv_one, one_smul]
  · refine Continuous.subtype_mk (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)) _
    exact ((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀
      fun w => (hm w).ne').smul continuous_subtype_val

end FurtherChecks3

end FiniteTypeSurface
