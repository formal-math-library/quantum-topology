import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallNumbers
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightChoices

/-!
# The straight move over the walls of the start

The critical values of the start are in a gap of the intervals of the last time around the point
over the centre, and so are those of the chosen profile at the end.  Both profiles have left the
window beyond the intervals along the axis and a natural bound.  So over walls out with the sides
of the point over the centre and numbers above these bounds the straight move is placed at all
times.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.endReach`: **the bound from the profile at the end.**

## Main results

* `TangleGeneral.Higher.StraightFrame.exists_gap_startPoint`: the gap.
* `TangleGeneral.Higher.StraightFrame.beyond_walls`: beyond the window at the walls.
* `TangleGeneral.Higher.IsStraightFrame.isPlanePlaced_startPoint_out`: **the move is placed.**
-/

open Matrix Set HigherBord
open CobordismLow.Sites (IsStraightFold)
open TangleGeneral (spanInflection)
open scoped ContDiff

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The bound at a parameter beyond which the chosen profile at the end has left the window of
given intervals. -/
def StraightFrame.endReach (F : StraightFrame k n i l) (J : ∀ b, IntSimplex (K b) l)
    (s : ExtSimplex l) : ℝ :=
  modelWindow F.profile (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (J (Fin.last (k + n))).a 0 s)
    (fun _ ↦ (J (Fin.last (k + n))).b (Fin.last _) s) s.1

/-- It depends on the profile and the window there alone. -/
theorem StraightFrame.endReach_congr {m : ℕ} {F : StraightFrame k n i l}
    {F' : StraightFrame k n i m} {s : ExtSimplex l} {s' : ExtSimplex m}
    {J : ∀ b, IntSimplex (K b) l} {J' : ∀ b, IntSimplex (K b) m}
    (h : F.fixed s.1 = F'.fixed s'.1)
    (ha : (J (Fin.last (k + n))).a 0 s = (J' (Fin.last (k + n))).a 0 s')
    (hb : (J (Fin.last (k + n))).b (Fin.last _) s =
      (J' (Fin.last (k + n))).b (Fin.last _) s') :
    F.endReach J s = F'.endReach J' s' := by
  have e : (fun X ↦ F.profile (X, s.1)) = fun X ↦ F'.profile (X, s'.1) :=
    funext fun X ↦ congrArg (fun G ↦ G.profile (X, 0)) h
  have e₁ : spanInflection F.profile s.1 = spanInflection F'.profile s'.1 := by
    simp only [spanInflection, e]
  simp only [endReach, modelWindow, modelProfile, e₁, ha, hb, congrFun e _]

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F)
include h

/-- It varies continuously. -/
theorem IsStraightFrame.continuous_endReach (J : ∀ b, IntSimplex (K b) l) :
    Continuous (F.endReach J) := by
  have hi : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀ := fun u ↦
    let ⟨x₀, h₁, _⟩ := h.inflected u
    ⟨x₀, h₁⟩
  have hm := contDiff_modelProfile h.contDiff_profile hi
  have hx := contDiff_spanInflection h.contDiff_profile hi
  have hp : Continuous fun u : Fin (l + 1) → ℝ ↦
      modelProfile F.profile (spanInflection F.profile u, u) :=
    hm.continuous.comp (hx.continuous.prodMk continuous_id)
  have hd : Continuous fun u : Fin (l + 1) → ℝ ↦
      deriv (fun X ↦ modelProfile F.profile (X, u)) (spanInflection F.profile u) := by
    simpa [iteratedDeriv_one, Function.comp_def] using
      (contDiff_iteratedDeriv_slice hm 1).continuous.comp (hx.continuous.prodMk continuous_id)
  have ha := (J (Fin.last (k + n))).continuous_a 0
  have hb := (J (Fin.last (k + n))).continuous_b (Fin.last _)
  have hv : Continuous fun s : ExtSimplex l ↦ s.1 := continuous_subtype_val
  exact ((((((continuous_const.add ((hx.continuous.comp hv).pow 2)).add
    (continuous_const.pow 2)).add (continuous_const.pow 2)).add (ha.pow 2)).add (hb.pow 2)).add
      ((hp.comp hv).pow 2)).add ((hd.comp hv).pow 2)

variable {ax : Fin (k + n)} {a₀ : ι} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {J : ∀ b, IntSimplex (K b) l}
  {t₁ t₂ : C(ExtSimplex l, ℝ)}
  (hμ : IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
  (hdown : ∀ s : ExtSimplex l,
    IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
      deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0)
  (hspan : ∀ s : ExtSimplex l,
    F.centre s.1 ax ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
include hμ hdown hspan

omit [Fintype ι] h in
/-- **A gap of the intervals of the last time holds the critical values**, on the sides of the
point over the centre. -/
theorem StraightFrame.exists_gap_startPoint
    (havoid : Avoids (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))))
    (hcont : Continuous (F.startPoint ax (Fin.last (k + n)))) (s : ExtSimplex l) :
    ∃ g₁ g₂, ((J (Fin.last (k + n))).a 0 s ≤ g₁ ∧
        g₂ ≤ (J (Fin.last (k + n))).b (Fin.last _) s) ∧
      (∀ j, (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = true →
          g₂ ≤ (J (Fin.last (k + n))).a j s) ∧
        (sideOf (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) j = false →
          (J (Fin.last (k + n))).b j s ≤ g₁)) ∧
      ∀ Y, deriv (fun x ↦ F.profile (x, s.1)) Y = 0 → F.profile (Y, s.1) ∈ Ioo g₁ g₂ := by
  set I := J (Fin.last (k + n))
  set c := F.startPoint ax (Fin.last (k + n))
  have hval : c s = F.profile (F.centre s.1 ax, s.1) := Fin.snoc_last (α := fun _ ↦ ℝ) _ _
  refine ⟨Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ if sideOf c I j then I.a 0 s else max (I.a 0 s) (I.b j s),
    Finset.univ.inf' Finset.univ_nonempty
      fun j ↦ if sideOf c I j then min (I.b (Fin.last _) s) (I.a j s) else I.b (Fin.last _) s,
    ⟨?_, ?_⟩, fun j ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩, fun Y hY ↦ ?_⟩
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
    split_ifs
    exacts [le_rfl, le_max_left _ _]
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (by rw [if_pos e]; exact min_le_right _ _)
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j))
    rw [e, if_neg Bool.false_ne_true]
    exact le_max_right _ _
  have hwin := critical_mem_window_straightFold hμ (hdown s).1 (hspan s) (hdown s).2 hY
  have hside := fun j ↦ critical_side_straightFold hμ (hdown s).1
    (fun _ ↦ critical_mem_window_straightFold hμ (hdown s).1 (hspan s) (hdown s).2) hY j
  refine ⟨(Finset.sup'_lt_iff _).2 fun j _ ↦ ?_, (Finset.lt_inf'_iff _).2 fun j _ ↦ ?_⟩
  all_goals
    have hj := havoid.sideOf_spec hcont s j
    rw [hval] at hj
    split_ifs with e
  · exact hwin.1
  · exact max_lt hwin.1 ((hside j).2 (hj.2 (Bool.eq_false_iff.2 e)))
  · exact lt_min hwin.2 ((hside j).1 (hj.1 e))
  · exact hwin.2

variable {N M : ExtSimplex l → ℝ} {W : AxisWindow (ExtSimplex l)}
  (hC : CoversBox p J W N M) (hmodel : F.model = modelProfile F.profile)
  (hM : ∀ s, F.endReach J s ≤ M s)
include hn hax hC hmodel hM

omit [Fintype ι] h in
/-- **At the walls both profiles are beyond the window.** -/
theorem StraightFrame.beyond_walls (s : ExtSimplex l) :
    (F.profile (-M s, s.1) ≤ (J (Fin.last (k + n))).a 0 s ∧
        F.model (-M s, s.1) ≤ (J (Fin.last (k + n))).a 0 s) ∧
      ((J (Fin.last (k + n))).b (Fin.last _) s ≤ F.profile (M s, s.1) ∧
        (J (Fin.last (k + n))).b (Fin.last _) s ≤ F.model (M s, s.1)) := by
  have hax' : (ax.castSucc : Fin (k + (n + 1))) = axisDir k n :=
    Fin.ext (by simp [axisDir]; omega)
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last hn
  have hrad : outRadius p N M (axisDir k n) s = M s := by
    rw [← hax']
    have h' : ¬((ax : ℕ) < k ∨ (ax : ℕ) + p + 1 < k + n) := by omega
    simp [outRadius, outPiece, h', hax]
  have h₁ : -M s ≤ (J (axisDir k n)).a 0 s := hrad ▸ hC.below _ hne s
  have h₂ : (J (axisDir k n)).b (Fin.last _) s ≤ M s := hrad ▸ hC.above _ hne s
  obtain ⟨hp₁, hpq, hq⟩ := hμ.inside s
  have hv := fun (Y : ℝ) ↦ critical_mem_window_straightFold hμ (hdown s).1 (hspan s) (hdown s).2
    (X := Y)
  have hb := (hdown s).1.beyond (p := t₁ s) (q := t₂ s) (X := -M s)
    hv
  have hb' := (hdown s).1.beyond (p := t₁ s) (q := t₂ s) (X := M s)
    hv
  have hm := fun X : ℝ ↦ modelProfile_beyond (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (0 : ℝ))
    (lo := fun _ ↦ (J (Fin.last (k + n))).a 0 s)
    (hi := fun _ ↦ (J (Fin.last (k + n))).b (Fin.last _) s) (X := X) (hdown s).1
  have hreach := hM s
  rw [hmodel]
  exact ⟨⟨hb.1 (hμ.left s _ hp₁ le_rfl).1 (h₁.trans hp₁.le),
      ((hm (-M s)).1 (neg_le_neg hreach)).1⟩,
    hb'.2 (hμ.right s _ le_rfl hq).1 (hq.le.trans h₂), ((hm (M s)).2 hreach).1⟩

include hR hp in
/-- **Over walls out with the sides of the point over the centre the move is placed** at all
times, for numbers far for the move and above the bound. -/
theorem IsStraightFrame.isPlanePlaced_startPoint_out
    (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
    (hNs : ExtSimplex.IsSmooth N) (hMs : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s)
    (hM₀ : ∀ s, 0 ≤ M s) (hs : IsSurrounded (F.startPoint ax) J)
    (havoid : Avoids (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))))
    (hfar : ∀ s, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR hRc) W s (N s))
    (w : Fin (l + 1) → ℝ) :
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w)
      (outIntervals p (outPlaces p (F.startPoint ax) J hNs hMs hN₀ hM₀) J fun _ ↦ 1) := by
  choose g₁ g₂ hwin hgap hcrit using fun s ↦
    F.exists_gap_startPoint hμ hdown hspan havoid (hs.continuous _) s
  have hb := F.beyond_walls hax hn hμ hdown hspan hC hmodel hM
  exact h.isPlanePlaced_straight_out hax hn hR hRc hNs hMs hN₀ hM₀ hp hC hfar
    (h.isWalledFold_out hax hn hR hRc hNs hMs hN₀ hM₀ (g₁ := g₁) (g₂ := g₂) hgap hwin hcrit
      (fun s Y hY ↦ by
        rw [hmodel] at hY ⊢
        exact modelProfile_critical_mem (hdown s).1 (hcrit s) hY)
      (fun s ↦ (hb s).1) fun s ↦ (hb s).2) w

end TangleGeneral.Higher
