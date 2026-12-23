import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StraightOut
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomBeyond
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomStar

/-!
# The gap of the normalised intervals of the last time

The intervals of the last time around a straight member leave a gap at the critical values of its
profile, which holds those of the chosen cubic at the end.  These lie at the cube of the radius of
the cubic from the value at the inflection, so after a zoom by this shift and size in the last time
the gap reaches beyond one on both sides, and all the intervals surround the start point.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_zoomed_gap`: **the gap beyond one.**
* `TangleGeneral.Higher.IsStraightFrame.sideOf_startPoint_ends`: the intervals are on both sides.
-/

open Matrix Set HigherBord
open CobordismLow.Sites (IsStraightFold pairProfile)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
  {J : ∀ b, IntSimplex (K b) l} {t₁ t₂ : C(ExtSimplex l, ℝ)}
  (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
  (hdown : ∀ s : ExtSimplex l,
    IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
      deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0)
  (hspan : ∀ s : ExtSimplex l,
    F.centre s.1 ax ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
  (hmodel : F.model = modelProfile F.profile)
  (havoid : Avoids (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))))
  (hcont : Continuous (F.startPoint ax (Fin.last (k + n)))) {s : ExtSimplex l}
  (hneg : F.endSlope s.1 < 0)
include h hμ hdown hspan hmodel havoid hcont hneg

/-- The gap holds the value at the inflection and those at the cube of the radius from it. -/
theorem exists_gap_endValue :
    ∃ g₁ g₂, ((J (Fin.last (k + n))).a 0 s ≤ g₁ ∧
        g₂ ≤ (J (Fin.last (k + n))).b (Fin.last _) s) ∧
      (∀ j, (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = true →
          g₂ ≤ (J (Fin.last (k + n))).a j s) ∧
        (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = false →
          (J (Fin.last (k + n))).b j s ≤ g₁)) ∧
      g₁ < F.endValue s.1 - inflectionRadius (F.endSlope s.1) ^ 3 ∧
      F.endValue s.1 + inflectionRadius (F.endSlope s.1) ^ 3 < g₂ := by
  obtain ⟨g₁, g₂, hwin, hgap, hcrit⟩ :=
    F.exists_gap_startPoint hμ hdown hspan havoid hcont s
  set r := inflectionRadius (F.endSlope s.1)
  have hc : F.endSlope s.1 = -(3 / 2) * r ^ 2 := eq_of_inflectionRadius hneg
  have key : ∀ X : ℝ, X ^ 2 = 1 → F.endValue s.1 + r ^ 3 * pairProfile 0 X ∈ Ioo g₁ g₂ := by
    intro X hX
    have hd : deriv (fun Y ↦ F.model (Y, s.1)) (F.endInflection s.1 + r * X) = 0 := by
      rw [show (fun Y ↦ F.model (Y, s.1)) = inflectionCubic (F.endInflection s.1)
          (F.endValue s.1) (F.endSlope s.1) from funext (h.model_eq_inflectionCubic hmodel s.1),
        deriv_inflectionCubic, hc]
      linear_combination (3 * r ^ 2 / 2) * hX
    have hv : F.model (F.endInflection s.1 + r * X, s.1) ∈ Ioo g₁ g₂ := by
      rw [hmodel] at hd ⊢
      exact modelProfile_critical_mem (hdown s).1 hcrit hd
    rw [h.model_eq_inflectionCubic hmodel, hc, inflectionCubic_normal] at hv
    exact hv
  refine ⟨g₁, g₂, hwin, hgap, ?_, ?_⟩
  · have := (key 1 (one_pow 2)).1
    simp only [pairProfile] at this
    linarith
  · have := (key (-1) (by norm_num)).2
    simp only [pairProfile] at this
    linarith

/-- **The zoomed gap reaches beyond one**, for the shift to the value at the inflection and the
size of the cube of the radius in the last time. -/
theorem exists_zoomed_gap {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w r, 0 < a w r)
    (hshift : b s.1 (Fin.last (k + n)) = F.endValue s.1)
    (hsize : a s.1 (Fin.last (k + n)) = inflectionRadius (F.endSlope s.1) ^ 3) :
    ∃ g₁ g₂ : ℝ,
      let J' := zoomIntervals hb ha hpos J (Fin.last (k + n))
      (g₁ < -1 ∧ 1 < g₂) ∧ (J'.a 0 s ≤ g₁ ∧ g₂ ≤ J'.b (Fin.last _) s) ∧
        ∀ j, (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = true →
            g₂ ≤ J'.a j s) ∧
          (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = false →
            J'.b j s ≤ g₁) := by
  obtain ⟨g₁, g₂, ⟨h₁, h₂⟩, hgap, hlo, hhi⟩ :=
    h.exists_gap_endValue hμ hdown hspan hmodel havoid hcont hneg
  set e := b s.1 (Fin.last (k + n))
  set A := a s.1 (Fin.last (k + n))
  have hA : 0 < A := hpos _ _
  have hmono : ∀ {x y : ℝ}, x ≤ y → (x - e) / A ≤ (y - e) / A := fun hxy ↦
    div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hA.le
  refine ⟨(g₁ - e) / A, (g₂ - e) / A, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
  · rw [div_lt_iff₀ hA]; linarith
  · rw [lt_div_iff₀ hA]; linarith
  · rw [(zoomIntervals_eq hb ha hpos J _ 0 s).1]; exact hmono h₁
  · rw [(zoomIntervals_eq hb ha hpos J _ _ s).2]; exact hmono h₂
  · rw [(zoomIntervals_eq hb ha hpos J _ j s).1]; exact hmono ((hgap j).1 hj)
  · rw [(zoomIntervals_eq hb ha hpos J _ j s).2]; exact hmono ((hgap j).2 hj)

/-- **The intervals surround the start point**, that of the last time by the gap. -/
theorem sideOf_startPoint_ends (hs : IsSurrounded (F.startPoint ax) J) (r : Fin (k + (n + 1))) :
    sideOf (F.startPoint ax r) (J r) 0 = false ∧
      sideOf (F.startPoint ax r) (J r) (Fin.last _) = true := by
  rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
  · obtain ⟨g₁, g₂, ⟨h₁, h₂⟩, -, hlo, hhi⟩ :=
      h.exists_gap_endValue hμ hdown hspan hmodel havoid hcont hneg
    have hr₀ := pow_pos (inflectionRadius_pos hneg) 3
    have hi : F.endInflection s.1 = F.centre s.1 ax := by
      refine IsInflectedProfile.spanInflection_eq ?_ rfl
      rw [hmodel]
      exact (isInflectedProfile_modelProfile (hdown s).1).1
    have hv : F.startPoint ax (Fin.last (k + n)) s = F.endValue s.1 := by
      rw [StraightFrame.endValue, hi, hmodel,
        congrFun (modelProfile_eq (hdown s).1) (F.centre s.1 ax),
        (isInflectedProfile_inflectionCubic _ _ _).2.2]
      exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    refine havoid.sideOf_ends hcont (s := s) ?_
    rw [hv]
    exact ⟨by linarith, by linarith⟩
  · exact (hs.avoids r hr).sideOf_ends (hs.continuous r) (s := s) (hs.mem r hr s)

end TangleGeneral.Higher.IsStraightFrame
