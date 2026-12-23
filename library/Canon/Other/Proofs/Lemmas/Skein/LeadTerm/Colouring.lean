import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.BoundedWeight
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Admissible
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Colourings of the fan triangulation

A colouring of a polygon whose sides are paired into bands gives a number to each band and to each
boundary between consecutive sides, zero at the two ends, so that on each side some of the ends
close and the others open. Colourings are closed under addition and are bounded by the band
numbers.

## Main results

* `Canon.Skein.LeadTerm.colouring_iff_isAdmissible`
* `Canon.Skein.LeadTerm.colouring_inr_le`
-/

namespace Canon.Skein.LeadTerm

variable {κ : Type*} {n : ℕ} (band : Fin n → κ)

/-- The colourings: at the side `v` some `j` ends close, at most as many as arrive and as lie on
the side, and the others open. -/
def colourings : AddSubmonoid (κ ⊕ Fin (n + 1) → ℕ) where
  carrier := {c | c (.inr 0) = 0 ∧ c (.inr (Fin.last n)) = 0 ∧ ∀ v : Fin n,
    ∃ j, j ≤ c (.inr v.castSucc) ∧ j ≤ c (.inl (band v)) ∧
      c (.inr v.succ) + 2 * j = c (.inr v.castSucc) + c (.inl (band v))}
  zero_mem' := ⟨rfl, rfl, fun _ => ⟨0, le_rfl, le_rfl, rfl⟩⟩
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], fun v => ?_⟩
    obtain ⟨i, hi₁, hi₂, hi₃⟩ := ha.2.2 v
    obtain ⟨j, hj₁, hj₂, hj₃⟩ := hb.2.2 v
    exact ⟨i + j, by simp only [Pi.add_apply]; omega, by simp only [Pi.add_apply]; omega,
      by simp only [Pi.add_apply]; omega⟩

/-- The number at the boundary in front of the side `j`, zero beyond the polygon. -/
def cutWeight (c : κ ⊕ Fin (n + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : j < n + 1 then c (.inr ⟨j, h⟩) else 0

/-- A colouring is an admissible system of weights for the ends on the sides. -/
theorem colouring_iff_isAdmissible {P : Type*} [LinearOrder P] (side : P → ℕ) (pts : Finset P)
    (hside : ∀ p ∈ pts, side p < n) (c : κ ⊕ Fin (n + 1) → ℕ)
    (hcard : ∀ v : Fin n, {p ∈ pts | side p = v}.card = c (.inl (band v))) :
    c ∈ colourings band ↔ IsAdmissible side pts n (cutWeight c) := by
  have hcut : ∀ v : Fin n, cutWeight c v = c (.inr v.castSucc) ∧
      cutWeight c (v + 1) = c (.inr v.succ) := fun v =>
    ⟨dif_pos (by omega), dif_pos (by omega)⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨hside, (dif_pos (Nat.succ_pos n)).trans h0, fun j hj => ?_, fun j hj => ?_⟩
    · rcases hj.eq_or_lt with rfl | hj
      · exact (dif_pos (Nat.lt_succ_self n)).trans h1
      · exact dif_neg (by omega)
    · have := h2 ⟨j, hj⟩
      rw [← (hcut ⟨j, hj⟩).1, ← (hcut ⟨j, hj⟩).2, ← hcard ⟨j, hj⟩] at this
      exact this
  · intro h
    refine ⟨(dif_pos (Nat.succ_pos n)).symm.trans h.zero,
      (dif_pos (Nat.lt_succ_self n)).symm.trans (h.top n le_rfl), fun v => ?_⟩
    obtain ⟨j, hj⟩ := h.step v v.2
    rw [(hcut v).1, (hcut v).2, hcard v] at hj
    exact ⟨j, hj⟩

variable [Fintype κ]

/-- A boundary carries at most as many chords as there are ends on the sides. -/
theorem colouring_inr_le {c : κ ⊕ Fin (n + 1) → ℕ} (hc : c ∈ colourings band) (j : Fin (n + 1)) :
    c (.inr j) ≤ n * ∑ b, c (.inl b) := by
  suffices ∀ j : Fin (n + 1), c (.inr j) ≤ (j : ℕ) * ∑ b, c (.inl b) from
    (this j).trans (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2))
  intro j
  induction j using Fin.induction with
  | zero => simp [hc.1]
  | succ v ih =>
    obtain ⟨i, -, -, hi⟩ := hc.2.2 v
    have := Finset.single_le_sum (f := fun b => c (.inl b)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (band v))
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_mul] at ih ⊢
    omega

/-- Every coordinate of a colouring is bounded by a multiple of the sum of the band numbers. -/
theorem colouring_apply_le (c : colourings band) (i : κ ⊕ Fin (n + 1)) :
    (c : κ ⊕ Fin (n + 1) → ℕ) i ≤ (n + 1) * ∑ b, (c : κ ⊕ Fin (n + 1) → ℕ) (.inl b) := by
  rcases i with b | j
  · exact (Finset.single_le_sum (f := fun b => (c : κ ⊕ Fin (n + 1) → ℕ) (.inl b))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (Nat.le_mul_of_pos_left _ n.succ_pos)
  · exact (colouring_inr_le band c.2 j).trans (Nat.mul_le_mul_right _ n.le_succ)

end Canon.Skein.LeadTerm
