import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Crossings

/-!
# Crossing chords meet transversally

If three increasing labels always give a positively oriented triangle of points, straight chords
with interleaved ends meet transversally at an interior point of both.
-/

noncomputable section

open Set

namespace Canon.Skein.BandModel

open ChordCalculus

variable {α : Type*} [LinearOrder α] {P : α → Plane} {a b c d : α}

/-- The ends of a chord lie strictly on either side of a chord they interleave with. -/
lemma area_mul_area_neg_of_crosses (hac : a ≠ c) (hne : b ≠ a ∧ b ≠ c ∧ d ≠ a ∧ d ≠ c)
    (hP : ∀ u ∈ ({a, b, c, d} : Set α), ∀ v ∈ ({a, b, c, d} : Set α),
      ∀ w ∈ ({a, b, c, d} : Set α), u < v → v < w → 0 < area (P v - P u) (P w - P u))
    (hx : Crosses (a, c) (b, d)) :
    area (P c - P a) (P b - P a) * area (P c - P a) (P d - P a) < 0 := by
  wlog hlt : a < c generalizing a c
  · have h := this hac.symm ⟨hne.2.1, hne.1, hne.2.2.2, hne.2.2.1⟩
      (fun u hu v hv w hw => hP u (by simp at hu ⊢; tauto) v (by simp at hv ⊢; tauto) w
        (by simp at hw ⊢; tauto))
      ((crosses_swap_left (a, c) (b, d)).2 hx) ((not_lt.1 hlt).lt_of_ne hac.symm)
    have e : ∀ q, area (P a - P c) (q - P c) = -area (P c - P a) (q - P a) := fun q => by
      simp only [area, PiLp.sub_apply]; ring
    rwa [e, e, neg_mul_neg] at h
  have key : ∀ q ∈ ({a, b, c, d} : Set α), q ≠ a → q ≠ c →
      (Between (a, c) q → area (P c - P a) (P q - P a) < 0) ∧
        (¬Between (a, c) q → 0 < area (P c - P a) (P q - P a)) := by
    intro q hq hqa hqc
    have ma : a ∈ ({a, b, c, d} : Set α) := by simp
    have mc : c ∈ ({a, b, c, d} : Set α) := by simp
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have := hP a ma q hq c mc h₁ h₂
        simp only [area] at this ⊢; linarith
      · exact absurd hlt (h₁.trans h₂).not_gt
    · rcases lt_or_gt_of_ne hqa with h' | h'
      · have := hP q hq a ma c mc h' hlt
        simp only [area, PiLp.sub_apply] at this ⊢; linarith
      · exact hP a ma c mc q hq hlt
          (lt_of_le_of_ne (not_lt.1 fun h => hb (.inl ⟨h', h⟩)) hqc.symm)
  obtain ⟨kb, kb'⟩ := key b (by simp) hne.1 hne.2.1
  obtain ⟨kd, kd'⟩ := key d (by simp) hne.2.2.1 hne.2.2.2
  unfold Crosses at hx
  by_cases hb : Between (a, c) b
  · exact mul_neg_of_neg_of_pos (kb hb) (kd' fun h => hx (iff_of_true hb h))
  · exact mul_neg_of_pos_of_neg (kb' hb) (kd (not_not.1 fun h => hx (iff_of_false hb h)))

/-- Straight chords with interleaved ends meet transversally at an interior point of both. -/
theorem exists_meeting_of_crosses (hnd : [a, c, b, d].Nodup)
    (hP : ∀ u ∈ ({a, b, c, d} : Set α), ∀ v ∈ ({a, b, c, d} : Set α),
      ∀ w ∈ ({a, b, c, d} : Set α), u < v → v < w → 0 < area (P v - P u) (P w - P u))
    (hx : Crosses (a, c) (b, d)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      P a + s • (P c - P a) = P b + t • (P d - P b) ∧ area (P c - P a) (P d - P b) ≠ 0 := by
  have hx' : Crosses (b, d) (a, c) := (crosses_comm (x := (a, c)) (y := (b, d)) hnd).1 hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hac, hab, had⟩, ⟨hcb, hcd⟩, hbd⟩ := hnd
  have hA := area_mul_area_neg_of_crosses hac ⟨Ne.symm hab, Ne.symm hcb, Ne.symm had, Ne.symm hcd⟩
    hP hx
  have hB := area_mul_area_neg_of_crosses hbd ⟨hab, had, hcb, hcd⟩
    (fun u hu v hv w hw => hP u (by simp at hu ⊢; tauto) v (by simp at hv ⊢; tauto) w
      (by simp at hw ⊢; tauto)) hx'
  set Ab := area (P c - P a) (P b - P a)
  set Ad := area (P c - P a) (P d - P a)
  set Ba := area (P d - P b) (P a - P b)
  set Bc := area (P d - P b) (P c - P b)
  set D := area (P c - P a) (P d - P b)
  have hDA : Ad - Ab = D := by simp only [Ad, Ab, D, area, PiLp.sub_apply]; ring
  have hDB : Ba - Bc = D := by simp only [Ba, Bc, D, area, PiLp.sub_apply]; ring
  have hDne : D ≠ 0 := fun h => by rw [h, sub_eq_zero] at hDA; rw [hDA] at hA; nlinarith
  have hs : Ba / D ∈ Ioo (0 : ℝ) 1 := by
    rw [← hDB] at hDne ⊢
    rcases lt_or_gt_of_ne hDne with h | h
    · exact ⟨div_pos_of_neg_of_neg (by nlinarith) h, (div_lt_one_of_neg h).2 (by nlinarith)⟩
    · exact ⟨div_pos (by nlinarith) h, (div_lt_one h).2 (by nlinarith)⟩
  have ht : -Ab / D ∈ Ioo (0 : ℝ) 1 := by
    rw [← hDA] at hDne ⊢
    rcases lt_or_gt_of_ne hDne with h | h
    · exact ⟨div_pos_of_neg_of_neg (by nlinarith) h, (div_lt_one_of_neg h).2 (by nlinarith)⟩
    · exact ⟨div_pos (by nlinarith) h, (div_lt_one h).2 (by nlinarith)⟩
  refine ⟨Ba / D, hs, -Ab / D, ht, ?_, hDne⟩
  have h0 : (D : ℝ) • (P a - P b) + Ba • (P c - P a) + Ab • (P d - P b) = 0 := by
    ext i
    fin_cases i <;> simp [Ba, Ab, D, area] <;> ring
  have h1 : P a + (Ba / D) • (P c - P a) - (P b + (-Ab / D) • (P d - P b)) =
      D⁻¹ • ((D : ℝ) • (P a - P b) + Ba • (P c - P a) + Ab • (P d - P b)) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hDne, one_smul,
      neg_div, neg_smul, div_eq_inv_mul, div_eq_inv_mul]
    abel
  rw [h0, smul_zero] at h1
  exact sub_eq_zero.1 h1

end Canon.Skein.BandModel
