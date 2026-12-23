import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Higher.Proofs.Meets.EndIntervals
import Canon.TangleGeneral.Higher.Proofs.Meets.EndMemberWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# The ends of straight moves at the starts of a meet at the top axis

A straight move of fields at the top axis whose framing is that at the end of the chosen map at the
frame of a parameter of a meet, with no centre and the cubic of the start before the map as model,
has its member at the time one between walls over the intervals of a start before the factors of
the squeeze, and the cubic is beyond their windows there.

## Main results

* `TangleGeneral.Higher.IsTopFields.isWalled_meetEndIntervals`: **the end between walls.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open scoped unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L)
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (c : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) {κ : Type*} [Fintype κ]
  {R₀ : κ → Matrix (Fin (m + 2)) (Fin (k + (m + 1))) ℝ}
  {F : TopFields k (m + 1) m L.unop.len} {a₀ : κ}

/-- **The end between walls** over the intervals, on the sides of the start. -/
theorem IsTopFields.isWalled_meetEndIntervals (h : IsTopFields R₀ F)
    (hR₀ : ∀ (a : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hn : 0 < m + 1) (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1))
    (hRc : ∀ a b, Continuous fun s : ExtSimplex L.unop.len ↦ F.readSlopes R₀ s.1 a₀ a b)
    {s : ExtSimplex L.unop.len} (b : Bool) (hcentre : F.centre s.1 = 0)
    (hframing : F.framing s.1 = topEndFraming b (startDir (smoothPoint z s).1)
      (meetFraming hone (startDir (smoothPoint z s).1))
      (meetMapFactor (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1)))
    (hmodel : ∀ X, F.model (X, s.1) = pairProfile 0
      (X / axisEntry (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1))))
    {side : ∀ i, Fin ((K.unop i).len + 1) → Bool}
    (hside : ∀ i, side i =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c i)) :
    let J₁ := meetEndIntervals hone z c
    let E := (h.isStraightFrame_frame.saddlePath hax hn (h.readSlopes_lift hR₀) hRc).member (s, 1)
      (fun a b ↦ (J₁ a).a b s) fun a b ↦ (J₁ a).b b s
    IsWalled (Fin.last (m + 1)) side
        (imageBudget (Fin.last (m + 1))
          (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1))) E ∧
      IsWalledFold side E := by
  set D := startDir (smoothPoint z s).1 with hD
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec hone (smoothPoint z s).2
  obtain ⟨a₁, ha₁⟩ := id hone
  have h1 := ha₁ ▸ hdual a₁
  have hc : 0 < axisEntry (meetMap (Fin.last (m + 1)) hone D) :=
    (isRowPositive_meetLinear h1 hδ).axisEntry_pos
  obtain ⟨haxis, hlast, hother⟩ := meetEndIntervals_standard hone z c s hside
  simp only [meetValue_eq, ← hD] at haxis hother
  have hprofile : ∀ X, (h.isStraightFrame_frame.saddlePath hax hn (h.readSlopes_lift hR₀)
      hRc).profile (X, (s, 1)) =
        pairProfile 0 (X / axisEntry (meetMap (Fin.last (m + 1)) hone D)) := fun X ↦
    ((h.isStraightFrame_frame.saddlePath_one hax hn (h.readSlopes_lift hR₀) hRc s
      (fun a b ↦ (meetEndIntervals hone z c a).a b s)
      fun a b ↦ (meetEndIntervals hone z c a).b b s).2.2.2.1 X).trans (hmodel X)
  have hend := h.isWalled_topEndFraming hR₀ b (injective_startDir _) h1 hδ hn hax hRc hcentre
    hframing (K := fun a ↦ (K.unop a).len) (side := side)
    (lo := fun a b ↦ (meetEndIntervals hone z c a).a b s)
    (hi := fun a b ↦ (meetEndIntervals hone z c a).b b s)
    (fun X hX ↦ abs_le.2 ?_) (fun r hr ↦ (haxis r hr).1) hlast.1 hother
  swap
  · rw [hmodel, show ∀ Y, pairProfile 0 Y = pairAxisProfile true (fun _ ↦ (0 : ℝ)) (Y, s.1) from
      fun Y ↦ by simp [pairAxisProfile, TangleGeneral.Generation.chirality]]
    refine pairAxisProfile_mem true (fun _ ↦ left_mem_Icc.2 zero_le_one) s _ ?_
    obtain ⟨l₁, l₂⟩ := hX
    change -(4 * axisEntry (meetMap (Fin.last (m + 1)) hone D)) ≤ X at l₁
    change X ≤ 4 * axisEntry (meetMap (Fin.last (m + 1)) hone D) at l₂
    exact ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_iff₀ hc]; linarith⟩
  refine ⟨hend, isWalledFold_pairProfile (left_mem_Icc.2 zero_le_one) hc hprofile
    (fun r hr j ↦ ?_) hlast.1 hlast.2⟩
  have hs : squeezeScale (Fin.last (m + 1)) (meetMap (Fin.last (m + 1)) hone D) r =
      (axisEntry (meetMap (Fin.last (m + 1)) hone D))⁻¹ := by
    obtain rfl : r = Fin.last (k + m) := Fin.ext (by simp; omega)
    rw [squeezeScale, if_pos (isRow_last _), if_pos rfl]
  obtain ⟨e₁, e₂⟩ := (haxis r hr).2 j
  rw [hs, le_inv_mul_iff₀ hc] at e₁
  rw [hs, inv_mul_le_iff₀ hc] at e₂
  exact ⟨fun e ↦ (mul_comm _ _).trans_le (e₁ e), fun e ↦ (e₂ e).trans_eq (by ring)⟩

end TangleGeneral.Higher
