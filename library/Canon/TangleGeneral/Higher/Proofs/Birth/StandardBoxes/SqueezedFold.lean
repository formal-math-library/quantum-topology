import Canon.TangleGeneral.Higher.Proofs.Birth.StarValues
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStar

/-!
# Straight folds over squeezed intervals

Over the squeezed intervals of a family about a profile every smooth profile with a positive third
derivative which has the values of the family along the fold over the span is a straight fold
between the points at one third, as the extension of the profile of the family is.

## Main results

* `TangleGeneral.Higher.FoldStar.isStraightFold_squeezedEnd`: **the straight fold.**
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow.Sites (IsStraightFold)
open CobordismGeneral.Generation (StarProfile)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- **The values along the fold are a straight fold over the squeezed intervals**, for any smooth
inflected profile which has them over the span. -/
theorem FoldStar.isStraightFold_squeezedEnd (C : FoldStar σ) (hn : 0 < n)
    (hc : HasMemberCharts σ p) {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hi : ∀ s : ExtSimplex l, ∃ x₀, IsInflectedProfile (fun X ↦ g (X, s.1)) x₀)
    (heq : ∀ s : ExtSimplex l, ∀ Y ∈ Ioo
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s),
      g (Y, s.1) = foldValue σ (Y, s)) :
    IsStraightFold (lastTwoIntervals (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1))
      (fun z ↦ g (z.1, z.2.1))
      C.toProfile.straightStart C.toProfile.straightEnd := by
  have hs := C.toProfile.isStraightFold_squeeze
  have elo : ∀ r j s, (lastTwoIntervals (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)).lo r j s =
      C.toProfile.squeezedGrid.lo r j s := fun r j s ↦
    (foldIntervals_one C.toProfile C.isSmooth hn r j s).1
  have ehi : ∀ r j s, (lastTwoIntervals (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)).hi r j s =
      C.toProfile.squeezedGrid.hi r j s := fun r j s ↦
    (foldIntervals_one C.toProfile C.isSmooth hn r j s).2
  -- inside the span the profile and the extension agree near each point
  have near : ∀ (s : ExtSimplex l) X, X ∈ Ioo (C.toProfile.squeezedGrid.lo 0 0 s)
      (C.toProfile.squeezedGrid.hi 0 (Fin.last _) s) →
      g (X, s.1) = C.toProfile.extension (X, s) ∧
        deriv (fun x ↦ g (x, s.1)) X = deriv (fun x ↦ C.toProfile.extension (x, s)) X := by
    intro s X hX
    have h : (fun x ↦ g (x, s.1)) =ᶠ[𝓝 X] fun x ↦ C.toProfile.extension (x, s) := by
      filter_upwards [Ioo_mem_nhds hX.1 hX.2] with Y hY
      have hY' : Y ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) :=
        ⟨(elo 0 0 s).trans_lt hY.1, hY.2.trans_eq (ehi 0 (Fin.last _) s).symm⟩
      obtain ⟨hf, -⟩ := foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hY')
      rw [heq s Y hY', C.foldValue_eq_profile hn hc (C.mem_foldSet_iff_profile.2 hf)]
      exact (C.toProfile.extension_of_mem
        ⟨(le_of_eq (if_pos (C.toProfile.first_zero_last s).1).symm).trans hY.1.le,
          hY.2.le.trans (le_of_eq (if_neg (C.toProfile.first_zero_last s).2))⟩).2.1.symm
    exact ⟨h.eq_of_nhds, h.deriv_eq⟩
  have mid : ∀ (s : ExtSimplex l) X,
      X ∈ Icc (C.toProfile.straightStart s) (C.toProfile.straightEnd s) →
      X ∈ Ioo (C.toProfile.squeezedGrid.lo 0 0 s)
        (C.toProfile.squeezedGrid.hi 0 (Fin.last _) s) := fun s X hX ↦
    ⟨(hs.inside s).1.trans_le hX.1, hX.2.trans_lt (hs.inside s).2.2⟩
  refine
    { smooth := IsSmoothAlongFibres.of_contDiff_param (g := g) hg
        (φ := fun s : ExtSimplex l ↦ s.1) continuous_subtype_val _
      third := fun s X ↦ let ⟨x₀, hx⟩ := hi s; hx.third X
      inside := fun s ↦ by rw [elo, ehi]; exact hs.inside s
      first := fun s j ↦ by rw [elo, ehi]; exact hs.first s j
      left := fun s X h₀ h₁ ↦ ?_
      right := fun s X h₀ h₁ ↦ ?_
      rise := fun s X hX j hj ↦ ?_
      window := fun s X hX h₀ ↦ ?_ }
  · rw [elo] at h₀
    obtain ⟨e, e'⟩ := near s X ⟨h₀, h₁.trans_lt ((hs.inside s).2.1.trans (hs.inside s).2.2)⟩
    simp only [elo, e, e']
    exact hs.left s X h₀ h₁
  · rw [ehi] at h₁
    obtain ⟨e, e'⟩ := near s X ⟨((hs.inside s).1.trans (hs.inside s).2.1).trans_le h₀, h₁⟩
    simp only [ehi, e, e']
    exact hs.right s X h₀ h₁
  · obtain ⟨e, e'⟩ := near s X (mid s X hX)
    simp only [elo, ehi, e] at hj
    rw [e']
    exact hs.rise s X hX j hj
  · obtain ⟨e, e'⟩ := near s X (mid s X hX)
    simp only [e'] at h₀
    simp only [elo, ehi, e]
    exact hs.window s X hX h₀

end TangleGeneral.Higher

end
