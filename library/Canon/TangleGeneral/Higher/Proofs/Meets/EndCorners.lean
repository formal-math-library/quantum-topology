import Canon.TangleGeneral.Higher.Proofs.Meets.EndIntervals
import Canon.TangleGeneral.Higher.Proofs.Meets.EndMemberWalls

/-!
# The ends of moves of framings at the starts of a meet

A move of framings which ends at the framing, product and cubic of the chosen map at the frame of
a parameter of a meet has its member at the time one between walls over the intervals of a start
before the factors of the squeeze, and its profile is beyond their windows there.

## Main definitions

* `TangleGeneral.Higher.IsMeetEndAt`: **ends at the model of the chosen map.**

## Main results

* `TangleGeneral.Higher.IsMeetEndAt.isWalled_meetEndIntervals`: **the end between walls.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open scoped unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) {L : SimplexCategoryᵒᵖ}

/-- **Ends at the model of the chosen map** at the frame of a parameter of a meet: no centre, its
framing, its product off the axis, the scale and factor of the flat weights and the cubic of the
start before the map. -/
structure IsMeetEndAt (D : DualEnds k (m + 1) (p : ℕ) L.unop.len)
    (z : (meetFrameSet p g : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) : Prop where
  /-- No centre. -/
  centre : D.centre s.1 = 0
  /-- The framing of the map. -/
  framing : D.endFraming s.1 = meetEndFraming (startDir (smoothPoint z s).1)
    (meetFraming (p := p) hone (startDir (smoothPoint z s).1))
  /-- Its product on vectors without a coordinate along the axis. -/
  product : ∀ r, r (Fin.last (k + m)) = 0 → r ⬝ᵥ D.endProduct s.1 *ᵥ r =
    r ⬝ᵥ meetEndProduct (startDir (smoothPoint z s).1)
      (meetFraming (p := p) hone (startDir (smoothPoint z s).1))
      (meetMapFactor p hone (startDir (smoothPoint z s).1)) *ᵥ r
  /-- The scale of the flat weights. -/
  scale : D.endScale s.1 = (3 * ((m : ℝ) + 2))⁻¹
  /-- A factor at least that of the flat weights. -/
  factor : 6 * ((m : ℝ) + 2) ≤ D.endFactor s.1
  /-- The cubic before the map. -/
  profile : ∀ X, D.endProfile (X, s.1) = pairAxisProfile true (fun _ ↦ 0)
    (X / axisEntry (meetMap p hone (startDir (smoothPoint z s).1)), s.1)

variable (hp : (p : ℕ) ≤ m) {hone} {z : (meetFrameSet p g : SSet.{0}).obj L}
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {c : K.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))}
  {D : DualEnds k (m + 1) (p : ℕ) L.unop.len} {κ : Type*} [Fintype κ]
  {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : κ}

include hp in
/-- **The end between walls** over the intervals, on the sides of the start. -/
theorem IsMeetEndAt.isWalled_meetEndIntervals {s : ExtSimplex L.unop.len}
    (he : IsMeetEndAt hone D z s) (h : IsDualEnds R₀ a₀ D)
    (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1)) (hm : 0 < m + 1)
    (hR₀ : ∀ (a : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - ((p : ℕ) + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hR : R₀ a₀ = slopeMatrix p 1) {side : ∀ i, Fin ((K.unop i).len + 1) → Bool}
    (hside : ∀ i, side i =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals c i)) :
    let J₁ := meetEndIntervals hone z c
    let E := (h.saddlePath hax hm hR₀).member (s, 1) (fun a b ↦ (J₁ a).a b s)
      fun a b ↦ (J₁ a).b b s
    IsWalled p side (imageBudget p (meetMap p hone (startDir (smoothPoint z s).1))) E ∧
      IsWalledFold side E := by
  set F := startDir (smoothPoint z s).1 with hF
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec hone (smoothPoint z s).2
  obtain ⟨a₁, ha₁⟩ := id hone
  have h1 := ha₁ ▸ hdual a₁
  have hc : 0 < axisEntry (meetMap p hone F) :=
    (isRowPositive_meetLinear h1 hδ).axisEntry_pos
  -- the intervals times the factors
  obtain ⟨haxis, hlast, hother⟩ := meetEndIntervals_standard hone z c s hside
  simp only [meetValue_eq, ← hF] at haxis hother
  have hprofile : ∀ X, (h.saddlePath hax hm hR₀).profile (X, (s, 1)) =
      CobordismLow.Sites.pairProfile 0 (X / axisEntry (meetMap p hone F)) := fun X ↦ by
    have e := (h.saddlePath_end hax hm hR₀ s
      (fun a b ↦ (meetEndIntervals hone z c a).a b s)
      fun a b ↦ (meetEndIntervals hone z c a).b b s).2.2.2.1 X
    rw [show (h.saddlePath hax hm hR₀).profile (X, (s, 1)) = D.endProfile (X, s.1) from e,
      he.profile, pairAxisProfile]
    simp [TangleGeneral.Generation.chirality, hF]
  have hend := h.isWalled_meetEnd hax hm hR₀ hp h1 hδ hR he.centre he.framing he.product he.scale
    he.factor (K := fun a ↦ (K.unop a).len) (side := side)
    (lo := fun a b ↦ (meetEndIntervals hone z c a).a b s)
    (hi := fun a b ↦ (meetEndIntervals hone z c a).b b s)
    (fun X hX ↦ abs_le.2 ?_) (fun r hr ↦ (haxis r hr).1) hlast.1 hother
  swap
  · rw [he.profile]
    refine pairAxisProfile_mem true (fun _ ↦ left_mem_Icc.2 zero_le_one) s _ ?_
    obtain ⟨l₁, l₂⟩ := hX
    change -(4 * axisEntry (meetMap p hone F)) ≤ X at l₁
    change X ≤ 4 * axisEntry (meetMap p hone F) at l₂
    exact ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_iff₀ hc]; linarith⟩
  have hfold₁ : IsWalledFold side ((h.saddlePath hax hm hR₀).member (s, 1)
      (fun a b ↦ (meetEndIntervals hone z c a).a b s)
      fun a b ↦ (meetEndIntervals hone z c a).b b s) := by
    refine isWalledFold_pairProfile (left_mem_Icc.2 zero_le_one) hc hprofile (fun r hr j ↦ ?_)
      hlast.1 hlast.2
    have hs : squeezeScale p (meetMap p hone F) r = (axisEntry (meetMap p hone F))⁻¹ := by
      obtain rfl : r = Fin.last (k + m) := Fin.ext (by simp; omega)
      rw [squeezeScale, if_pos (isRow_last p), if_pos rfl]
    obtain ⟨e₁, e₂⟩ := (haxis r hr).2 j
    rw [hs, le_inv_mul_iff₀ hc] at e₁
    rw [hs, inv_mul_le_iff₀ hc] at e₂
    exact ⟨fun e ↦ (mul_comm _ _).trans_le (e₁ e),
      fun e ↦ (e₂ e).trans_eq (by ring)⟩
  exact ⟨hend, hfold₁⟩

end TangleGeneral.Higher
