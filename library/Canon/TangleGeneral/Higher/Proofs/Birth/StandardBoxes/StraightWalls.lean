import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsOut
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStar

/-!
# A straight move over the walls

The profiles of a straight move lie on straight lines between two profiles with the inflection.
When the critical values of these two are in a gap of the intervals of the last time and both are
beyond the window at the walls of the axis, so is each profile on the lines.  So over walls far
enough out the whole move is placed.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.beyond`: **beyond the window a profile stays there.**
* `TangleGeneral.Higher.isWalledFold_of_inflected`: the conditions on an inflected profile.
* `TangleGeneral.Higher.IsStraightFrame.isWalledFold_out`: the profiles over the walls.
* `TangleGeneral.Higher.IsStraightFrame.isPlanePlaced_straight_out`: **the move over walls is
  placed.**
-/

open Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **A profile beyond the window stays there**, when its critical values are within. -/
theorem IsInflectedProfile.beyond {μ : ℝ → ℝ} {x₀ lo hi p q X : ℝ}
    (h : IsInflectedProfile μ x₀) (hv : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) :
    (μ p ≤ lo → X ≤ p → μ X ≤ lo) ∧ (hi ≤ μ q → q ≤ X → hi ≤ μ X) := by
  have key : ∀ {μ : ℝ → ℝ} {x₀ lo hi q X : ℝ}, IsInflectedProfile μ x₀ →
      (∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) → hi ≤ μ q → q ≤ X → hi ≤ μ X := by
    intro μ x₀ lo hi q X h hv hq hX
    by_contra hlt
    rw [not_le] at hlt
    rcases hX.eq_or_lt with rfl | hX
    · linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope μ hX h.contDiff.continuous.continuousOn
      (h.contDiff.differentiable (by simp)).differentiableOn
    have hneg : deriv μ ξ < 0 := hslope ▸ div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨⟨a, ha, hda⟩, -⟩ := h.exists_critical ((h.deriv_le ξ).trans hneg.le)
    rcases le_total q x₀ with e | e
    · exact ((h.ge_of_critical ha hda e).trans_lt (hv a hda).2).not_ge hq
    · exact (h.mem_of_deriv_nonpos hv
        ((h.strictMonoOn_deriv e (e.trans hξ.1.le) hξ.1).le.trans hneg.le)).2.not_ge hq
  refine ⟨fun hp hX ↦ ?_, key h hv⟩
  obtain ⟨hm, he⟩ := h.mirror
  have := key hm (lo := -hi) (hi := -lo) (fun Y hY ↦ ?_) (q := -p) (X := -X) (by simpa using hp)
    (neg_le_neg hX)
  · simpa using this
  · obtain ⟨l₁, l₂⟩ := hv (-Y) (he Y ▸ hY)
    exact ⟨neg_lt_neg l₂, neg_lt_neg l₁⟩

/-- **An inflected profile has the conditions**: when it has left the window at two points of the
axis between the sides of its intervals and its critical values are in a gap between those of the
last time. -/
theorem isWalledFold_of_inflected {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {side : ∀ i, Fin (K i + 1) → Bool} {M : BoxMember k n K} {x₀ u v g₁ g₂ : ℝ}
    (h : IsInflectedProfile M.profile x₀)
    (hv : ∀ Y, deriv M.profile Y = 0 → M.profile Y ∈ Ioo g₁ g₂)
    (hwin : M.lo (Fin.last (k + n)) 0 ≤ g₁ ∧ g₂ ≤ M.hi (Fin.last (k + n)) (Fin.last _))
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → ∀ j,
      (side r.castSucc j = true → v ≤ M.lo r.castSucc j) ∧
        (side r.castSucc j = false → M.hi r.castSucc j ≤ u))
    (hu : M.profile u ≤ M.lo (Fin.last (k + n)) 0)
    (hv' : M.hi (Fin.last (k + n)) (Fin.last _) ≤ M.profile v)
    (hgap : ∀ j, (side (Fin.last (k + n)) j = true → g₂ ≤ M.lo (Fin.last (k + n)) j) ∧
      (side (Fin.last (k + n)) j = false → M.hi (Fin.last (k + n)) j ≤ g₁)) :
    IsWalledFold side M := by
  refine ⟨fun r hr j X ↦ ?_, fun X hX j ↦ ⟨fun e ↦ (hv X hX).2.trans_le ((hgap j).1 e),
    fun e ↦ ((hgap j).2 e).trans_lt (hv X hX).1⟩⟩
  have hb := h.beyond (p := u) (q := v) (X := X) fun Y hY ↦
    Ioo_subset_Ioo hwin.1 hwin.2 (hv Y hY)
  exact ⟨fun e hX ↦ hb.2 hv' (((haxis r hr j).1 e).trans hX),
    fun e hX ↦ hb.1 hu (hX.trans ((haxis r hr j).2 e))⟩

variable {k n i l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}

/-- **The sides of the intervals in a gap**: those of a number in it. -/
theorem sideOf_gap {K : ℕ} {c g₁ g₂ : ExtSimplex l → ℝ} {J : IntSimplex K l} (h : Avoids c J)
    (hc : Continuous c) (hmem : ∀ s, c s ∈ Icc (g₁ s) (g₂ s))
    (hgap : ∀ s j, J.b j s ≤ g₁ s ∨ g₂ s ≤ J.a j s) (s : ExtSimplex l) (j : Fin (K + 1)) :
    (sideOf c J j = true → g₂ s ≤ J.a j s) ∧ (sideOf c J j = false → J.b j s ≤ g₁ s) := by
  obtain ⟨h₁, h₂⟩ := h.sideOf_spec hc s j
  refine ⟨fun e ↦ (hgap s j).resolve_left fun e' ↦ ?_,
    fun e ↦ (hgap s j).resolve_right fun e' ↦ ?_⟩
  · linarith [h₁ e, J.lt j s, (hmem s).1]
  · linarith [h₂ e, J.lt j s, (hmem s).2]

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
  {p : Fin (n + 1)} {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
  (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s) {g₁ g₂ : ExtSimplex l → ℝ}

/-- **The profiles on the way over the walls** avoid the intervals of the last time and are beyond
them over those of the axis, when both ends are beyond at the walls. -/
theorem isWalledFold_out
    (hgap : ∀ s j, (sideOf (c (Fin.last (k + n))) (J (Fin.last (k + n))) j = true →
        g₂ s ≤ (J (Fin.last (k + n))).a j s) ∧
      (sideOf (c (Fin.last (k + n))) (J (Fin.last (k + n))) j = false →
        (J (Fin.last (k + n))).b j s ≤ g₁ s))
    (hwin : ∀ s, (J (Fin.last (k + n))).a 0 s ≤ g₁ s ∧
      g₂ s ≤ (J (Fin.last (k + n))).b (Fin.last _) s)
    (hv : ∀ (s : ExtSimplex l) Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 →
      F.profile (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hv' : ∀ (s : ExtSimplex l) Y, deriv (fun x ↦ F.model (x, s.1)) Y = 0 →
      F.model (Y, s.1) ∈ Ioo (g₁ s) (g₂ s))
    (hlo : ∀ s : ExtSimplex l, F.profile (-M s, s.1) ≤ (J (Fin.last (k + n))).a 0 s ∧
      F.model (-M s, s.1) ≤ (J (Fin.last (k + n))).a 0 s)
    (hhi : ∀ s : ExtSimplex l, (J (Fin.last (k + n))).b (Fin.last _) s ≤ F.profile (M s, s.1) ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤ F.model (M s, s.1))
    (s : ExtSimplex l) (τ : I) :
    IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side
      ((h.saddlePath hax hn hR hRc).member (s, τ)
        (fun a b ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) a).a b s)
        fun a b ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) a).b b s) := by
  obtain ⟨x₀, hμ, hν, hsign⟩ := h.inflected s.1
  set t := pieceClock 2 (τ : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 := pieceClock_mem 2 _
  have comb : ∀ {S : Set ℝ} {a b : ℝ}, Convex ℝ S → a ∈ S → b ∈ S → (1 - t) * a + t * b ∈ S :=
    fun hS ha hb ↦ hS ha hb (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  refine isWalledFold_of_inflected (u := -M s) (v := M s) (g₁ := g₁ s) (g₂ := g₂ s)
    (hμ.blend hν ht) (fun Y hY ↦ ?_) ?_ (fun r hr j ↦ ?_) ?_ ?_ (fun j ↦ ?_)
  all_goals simp only [SaddlePath.member, outIntervals, if_true]
  · by_cases hc : deriv (fun x ↦ F.profile (x, s.1)) x₀ ≤ 0
    · exact hμ.blend_critical_mem hν hc (hsign.1 hc) (hv s) (hv' s) ht hY
    · refine absurd hY ((hμ.blend hν ht).deriv_ne_zero ?_ Y)
      rw [hμ.deriv_blend hν]
      exact comb (convex_Ioi 0) (not_le.1 hc) (not_le.1 (mt hsign.2 hc))
  · exact hwin s
  · have hrad : outRadius p N M r.castSucc s = M s := by
      have h' : ¬((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) := by omega
      simp [outRadius, outPiece, h', hr]
    obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := c) (J := J) hN hM hN₀ hM₀
      (Fin.castSucc_lt_last r).ne j s
    constructor <;> intro hside
    · change sideOf (c r.castSucc) (J r.castSucc) j = true at hside
      change M s ≤ (outIntervals _ _ J (fun _ ↦ 1) _).a j s
      rw [ea, if_pos hside, hrad]
    · change sideOf (c r.castSucc) (J r.castSucc) j = false at hside
      change (outIntervals _ _ J (fun _ ↦ 1) _).b j s ≤ -M s
      rw [eb, hside, if_neg Bool.false_ne_true, hrad]
  · exact comb (convex_Iic _) (mem_Iic.2 (hlo s).1) (mem_Iic.2 (hlo s).2)
  · exact comb (convex_Ici _) (mem_Ici.2 (hhi s).1) (mem_Ici.2 (hhi s).2)
  · exact hgap s j

variable {W : AxisWindow (ExtSimplex l)}

/-- **The move over walls far enough out is placed** at all times. -/
theorem isPlanePlaced_straight_out (hp : (p : ℕ) = i) (hC : CoversBox p J W N M)
    (hfar : ∀ s, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR hRc) W s (N s))
    (hfold : ∀ (s : ExtSimplex l) (τ : I), IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side
      ((h.saddlePath hax hn hR hRc).member (s, τ)
        (fun a b ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) a).a b s)
        fun a b ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) a).b b s))
    (w : Fin (l + 1) → ℝ) :
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J fun _ ↦ 1) := by
  refine h.isPlanePlaced_of_walled (p := p) hax hn hR hRc w _ fun s τ _ ↦ ?_
  obtain ⟨B, hB, -, -⟩ := (hfar s).isWalled_outPlaces hN hM hN₀ hM₀ hC
    (h.isSaddle_saddlePath hax hn hR hp hRc) τ
  exact ⟨_, B, hB, hfold s τ⟩

end IsStraightFrame

end TangleGeneral.Higher
