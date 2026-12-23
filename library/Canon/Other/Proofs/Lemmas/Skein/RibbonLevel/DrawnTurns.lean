import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnRuns
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventLegs

/-!
# Turns of a layout near the turns of curves

A layout that orders its nodes along each curve by height as the inscribed polygon does turns at
one node next to each turn of a curve, and between these nodes its heights are strictly monotone.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.KeepsOrder`: a layout orders its nodes as the curves do.
* `Canon.Skein.RibbonLevel.Strands.Family.turnIndex`: the node at which a layout turns.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.Run.grid_step`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Strands.Family

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} (F : K.Family) (s : ℝ) {N : ℕ} (L : Layout (K.shape N))

/-- Where `φ` is less at one point of a curve at the grid of parameters than at another, it is
less at the node of the one. -/
def KeepsOrder (φ : Point → ℝ) : Prop :=
  ∀ (e : K.Curve) (l l' : ℤ), (e.isRight → l ∈ Icc 0 ((N : ℤ) + 1) ∧ l' ∈ Icc 0 ((N : ℤ) + 1)) →
    φ (F.curve e s (l / (N + 1 : ℝ))).1 < φ (F.curve e s (l' / (N + 1 : ℝ))).1 →
    φ (K.grid N L e l).1 < φ (K.grid N L e l').1

open Classical in
/-- The node of the layout at a cut: at an end of an arc the node there, at a turn the higher or
the lower of the two nodes next to it as the height is greatest or least. -/
def turnIndex (e : K.Curve) (t : ℝ) : ℤ :=
  if e.isRight ∧ (t = 0 ∨ t = 1) then ⌊t * (N + 1)⌋
  else if IsLocalMax (fun w => (F.curve e s w).1 1) t then
    if (K.grid N L e ⌊t * (N + 1)⌋).1 1 < (K.grid N L e (⌊t * (N + 1)⌋ + 1)).1 1 then
      ⌊t * (N + 1)⌋ + 1 else ⌊t * (N + 1)⌋
  else
    if (K.grid N L e (⌊t * (N + 1)⌋ + 1)).1 1 < (K.grid N L e ⌊t * (N + 1)⌋).1 1 then
      ⌊t * (N + 1)⌋ + 1 else ⌊t * (N + 1)⌋

variable {F s}

/-- The node at a cut is next to it. -/
theorem turnIndex_mem (e : K.Curve) (t : ℝ) :
    F.turnIndex s L e t ∈ Icc ⌊t * (N + 1)⌋ (⌊t * (N + 1)⌋ + 1) := by
  unfold turnIndex
  split_ifs <;> simp

/-- The parameter of the node at a cut is near the cut. -/
theorem abs_turnIndex_sub_le (e : K.Curve) (t : ℝ) :
    |(F.turnIndex s L e t : ℝ) - t * (N + 1)| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := F.turnIndex_mem (s := s) L e t
  have h₁' : ((⌊t * (N + 1)⌋ : ℤ) : ℝ) ≤ F.turnIndex s L e t := Int.cast_le.2 h₁
  have h₂' : (F.turnIndex s L e t : ℝ) ≤ ((⌊t * (N + 1)⌋ + 1 : ℤ) : ℝ) := Int.cast_le.2 h₂
  push_cast at h₂'
  have := Int.floor_le (t * (N + 1))
  have := Int.lt_floor_add_one (t * (N + 1))
  rw [abs_le]
  constructor <;> linarith

/-- At an end of an arc the node is that end. -/
theorem turnIndex_end (i : Fin K.numEdges) :
    F.turnIndex s L (.inr i) 0 = 0 ∧ F.turnIndex s L (.inr i) 1 = N + 1 := by
  constructor <;> rw [turnIndex, if_pos ⟨rfl, by simp⟩]
  · simp
  · simp

/-- The node at a cut is one of its curve. -/
theorem turnIndex_mem_range {e : K.Curve} {t : ℝ} (ht : F.IsCut s e t)
    (he : e.isRight) : F.turnIndex s L e t ∈ Icc 0 ((N : ℤ) + 1) := by
  obtain ⟨h₁, h₂⟩ := F.turnIndex_mem (s := s) L e t
  rcases ht.mem_Icc he with ⟨h0, h1⟩
  rcases h1.eq_or_lt with rfl | h1
  · obtain ⟨i, rfl⟩ : ∃ i, e = .inr i := by rcases e with i | i <;> simp at he ⊢
    rw [(F.turnIndex_end (s := s) L i).2]
    constructor <;> omega
  · have hM : (0 : ℝ) < N + 1 := by positivity
    have a₁ : 0 ≤ ⌊t * (N + 1)⌋ := Int.floor_nonneg.2 (by positivity)
    have a₂ : ⌊t * (N + 1)⌋ < (N : ℤ) + 1 := Int.floor_lt.2 (by push_cast; nlinarith)
    constructor <;> omega

/-- The grid of a circle repeats with each round. -/
theorem grid_add_mul {i : Fin K.numLoops} (l m : ℤ) :
    K.grid N L (.inl i) (l + m * (N + 1)) = K.grid N L (.inl i) l := by
  simp only [grid, wrap_add_mul]

/-- A round later the node is a round later. -/
theorem turnIndex_add_intCast (i : Fin K.numLoops) (t : ℝ) (m : ℤ) :
    F.turnIndex s L (.inl i) (t + m) = F.turnIndex s L (.inl i) t + m * (N + 1) := by
  have hfl : ⌊(t + m) * (N + 1)⌋ = ⌊t * (N + 1)⌋ + m * (N + 1) := by
    rw [show (t + (m : ℝ)) * (N + 1) = t * (N + 1) + ((m * (N + 1) : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  have shift : ∀ (c : ℝ) (m : ℤ), IsLocalMax (fun w => (F.curve (.inl i) s w).1 1) c →
      IsLocalMax (fun w => (F.curve (.inl i) s w).1 1) (c + m) := fun c m h => by
    have hf : (fun w => (F.curve (.inl i) s w).1 1) ∘ (fun w => w - (m : ℝ)) =
        fun w => (F.curve (.inl i) s w).1 1 := funext fun w => by
      simp only [Function.comp_apply]
      rw [show w - (m : ℝ) = w + ((-m : ℤ) : ℝ) by push_cast; ring,
        F.curve_add_intCast (e := .inl i) (by simp)]
    rw [← hf]
    refine IsMaxFilter.comp_tendsto ?_
      ((by fun_prop : Continuous fun w : ℝ => w - m).tendsto' _ _ rfl)
    simp only [add_sub_cancel_right]
    exact h
  have hmax : IsLocalMax (fun w => (F.curve (.inl i) s w).1 1) (t + m) ↔
      IsLocalMax (fun w => (F.curve (.inl i) s w).1 1) t :=
    ⟨fun h => by simpa using shift _ (-m) h, shift t m⟩
  have hg : K.grid N L (.inl i) (⌊t * (N + 1)⌋ + m * (N + 1) + 1) =
      K.grid N L (.inl i) (⌊t * (N + 1)⌋ + 1) := by
    rw [show ⌊t * (N + 1)⌋ + m * (N + 1) + 1 = ⌊t * (N + 1)⌋ + 1 + m * (N + 1) by ring,
      grid_add_mul]
  simp only [turnIndex, hfl, hmax, hg, grid_add_mul]
  simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, if_false]
  split_ifs <;> first | ring1 | omega | tauto

variable (hs : L.HasSlopes)
include hs

/-- Neighbouring nodes of a curve differ in height. -/
theorem grid_height_ne {e : K.Curve} {l : ℤ} (hl : InRange N e l) :
    (K.grid N L e l).1 1 ≠ (K.grid N L e (l + 1)).1 1 := fun h => by
  refine hs (K.pieceAt N e l) ?_
  rw [dir_pieceAt L hl, PiLp.sub_apply, h, sub_self]

variable {L}

/-- Between the nodes at the ends of a long run the heights of the nodes are strictly monotone,
in the sense of the run. -/
theorem Run.grid_step (hKO : F.KeepsOrder s L fun z => z 1) (p : F.Run s)
    (hlong : 2 ≤ (N + 1 : ℝ) * (p.stop - p.start)) {l : ℤ}
    (h₁ : F.turnIndex s L p.curve p.start ≤ l) (h₂ : l < F.turnIndex s L p.curve p.stop) :
    InRange N p.curve l ∧ bif p.strandEnd.2 then
      (K.grid N L p.curve l).1 1 < (K.grid N L p.curve (l + 1)).1 1
      else (K.grid N L p.curve (l + 1)).1 1 < (K.grid N L p.curve l).1 1 := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hN : 0 < N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    rcases hc : p.curve with i | i
    · rw [hc] at h₁ h₂
      have key : ∀ w, (K.grid 0 L (.inl i) w).1 1 = (K.grid 0 L (.inl i) 0).1 1 := fun w => by
        simpa using congrArg (fun z : Point × Point => z.1 1) (grid_add_mul L (i := i) 0 w)
      exact grid_height_ne L hs (e := .inl i) (l := 0) (by simp [InRange])
        ((key 0).trans (key (0 + 1)).symm)
    · have h0 := p.isCut_start.mem_Icc (by simp [hc])
      have h1 := p.isCut_stop.mem_Icc (by simp [hc])
      norm_num at hlong
      linarith [h0.1, h1.2]
  have hrange : InRange N p.curve l := fun he => by
    obtain ⟨_, _⟩ := F.turnIndex_mem_range (s := s) L p.isCut_start he
    obtain ⟨_, _⟩ := F.turnIndex_mem_range (s := s) L p.isCut_stop he
    constructor <;> omega
  refine ⟨hrange, ?_⟩
  set l₀ := ⌊p.start * (N + 1 : ℝ)⌋
  set l₁ := ⌊p.stop * (N + 1 : ℝ)⌋
  have hne := grid_height_ne L hs hrange
  have inside : p.start * (N + 1 : ℝ) ≤ l → (l : ℝ) + 1 ≤ p.stop * (N + 1 : ℝ) →
      bif p.strandEnd.2 then
        (K.grid N L p.curve l).1 1 < (K.grid N L p.curve (l + 1)).1 1
        else (K.grid N L p.curve (l + 1)).1 1 < (K.grid N L p.curve l).1 1 := by
    intro ha hb
    have hl : (l : ℝ) / (N + 1 : ℝ) ∈ Icc p.start p.stop :=
      ⟨(le_div_iff₀ hM).2 ha, (div_le_iff₀ hM).2 (by linarith)⟩
    have hl' : ((l + 1 : ℤ) : ℝ) / (N + 1 : ℝ) ∈ Icc p.start p.stop := by
      push_cast
      exact ⟨(le_div_iff₀ hM).2 (by linarith), (div_le_iff₀ hM).2 hb⟩
    have hlt : (l : ℝ) / (N + 1 : ℝ) < ((l + 1 : ℤ) : ℝ) / (N + 1 : ℝ) := by
      push_cast; exact (div_lt_div_iff_of_pos_right hM).2 (by linarith)
    have hr : p.curve.isRight → l ∈ Icc 0 ((N : ℤ) + 1) ∧ l + 1 ∈ Icc 0 ((N : ℤ) + 1) :=
      fun he => by
        obtain ⟨a, b⟩ := hrange he
        constructor <;> constructor <;> omega
    rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
      ⟨hm, hlt'⟩ | ⟨hm, hlt'⟩
    · simp only [Run.strandEnd, decide_eq_true hlt', cond_true]
      exact hKO _ _ _ hr (hm hl hl' hlt)
    · simp only [Run.strandEnd, decide_eq_false hlt'.not_gt, cond_false]
      exact hKO _ _ _ (fun he => (hr he).symm) (hm hl hl' hlt)
  have hl₀ : (l₀ : ℝ) ≤ p.start * (N + 1 : ℝ) := Int.floor_le _
  have hl₀' : p.start * (N + 1 : ℝ) < l₀ + 1 := Int.lt_floor_add_one _
  have hl₁ : (l₁ : ℝ) ≤ p.stop * (N + 1 : ℝ) := Int.floor_le _
  have hl₁' : p.stop * (N + 1 : ℝ) < l₁ + 1 := Int.lt_floor_add_one _
  have hgap : l₀ + 1 ≤ l₁ := by
    have : ((l₀ + 1 : ℤ) : ℝ) ≤ p.stop * (N + 1 : ℝ) := by push_cast; nlinarith
    exact Int.le_floor.2 this
  obtain ⟨a₀, a₁⟩ := F.turnIndex_mem (s := s) L p.curve p.start
  obtain ⟨b₀, b₁⟩ := F.turnIndex_mem (s := s) L p.curve p.stop
  by_cases hin : p.start * (N + 1 : ℝ) ≤ l ∧ (l : ℝ) + 1 ≤ p.stop * (N + 1 : ℝ)
  · exact inside hin.1 hin.2
  have hcase : l = l₀ ∧ p.start * (N + 1 : ℝ) ≠ l₀ ∧ F.turnIndex s L p.curve p.start = l₀ ∨
      l = l₁ ∧ F.turnIndex s L p.curve p.stop = l₁ + 1 := by
    by_cases hA : l₀ + 1 ≤ l
    · refine .inr ?_
      have : p.start * (N + 1 : ℝ) ≤ l := by
        have : ((l₀ + 1 : ℤ) : ℝ) ≤ l := Int.cast_le.2 hA
        push_cast at this; linarith
      have : ¬((l : ℝ) + 1 ≤ p.stop * (N + 1 : ℝ)) := fun h => hin ⟨‹_›, h⟩
      have hle : l₁ ≤ l := by
        by_contra hlt
        have : ((l + 1 : ℤ) : ℝ) ≤ l₁ := Int.cast_le.2 (by omega)
        push_cast at this; linarith
      constructor <;> omega
    · refine .inl ⟨by omega, fun e => hin ⟨?_, ?_⟩, by omega⟩
      · rw [e]; exact Int.cast_le.2 (by omega)
      · have : ((l + 1 : ℤ) : ℝ) ≤ l₁ := Int.cast_le.2 (by omega)
        push_cast at this; linarith
  rcases hcase with ⟨rfl, hne₀, hτ⟩ | ⟨rfl, hτ⟩
  · -- the first node of two round the lower cut
    have hturn : ¬(p.curve.isRight ∧ (p.start = 0 ∨ p.start = 1)) := by
      rintro ⟨-, h | h⟩ <;> rw [h] at hne₀ <;> simp [l₀, h] at hne₀
    rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
      ⟨hm, hlt'⟩ | ⟨hm, hlt'⟩
    · have hmax : ¬IsLocalMax (fun w => (F.curve p.curve s w).1 1) p.start := fun h => by
        obtain ⟨w, hw, hle⟩ := (((Eventually.filter_mono nhdsWithin_le_nhds h).and
          (Ioo_mem_nhdsGT p.start_lt_stop)).mono fun w h => And.intro h.2 h.1).exists
        exact (hm (left_mem_Icc.2 p.start_lt_stop.le) (Ioo_subset_Icc_self hw) hw.1).not_ge hle
      rw [turnIndex, if_neg hturn, if_neg hmax] at hτ
      simp only [Run.strandEnd, decide_eq_true hlt', cond_true]
      split_ifs at hτ with h
      · omega
      · exact lt_of_le_of_ne (not_lt.1 h) hne
    · have hmax : IsLocalMax (fun w => (F.curve p.curve s w).1 1) p.start := by
        rcases (p.isCut_start.resolve_left hturn).2 with h | h
        · obtain ⟨w, hw, hle⟩ := (((Eventually.filter_mono nhdsWithin_le_nhds h).and
            (Ioo_mem_nhdsGT p.start_lt_stop)).mono fun w h => And.intro h.2 h.1).exists
          exact absurd hle
            (hm (left_mem_Icc.2 p.start_lt_stop.le) (Ioo_subset_Icc_self hw) hw.1).not_ge
        · exact h
      rw [turnIndex, if_neg hturn, if_pos hmax] at hτ
      simp only [Run.strandEnd, decide_eq_false hlt'.not_gt, cond_false]
      split_ifs at hτ with h
      · omega
      · exact lt_of_le_of_ne (not_lt.1 h) hne.symm
  · -- the second node of two round the upper cut
    have hturn : ¬(p.curve.isRight ∧ (p.stop = 0 ∨ p.stop = 1)) := fun h => by
      rw [turnIndex, if_pos h] at hτ
      omega
    rcases height_monotone_cases p.start_lt_stop p.continuousOn_path p.injOn_path with
      ⟨hm, hlt'⟩ | ⟨hm, hlt'⟩
    · have hmax : IsLocalMax (fun w => (F.curve p.curve s w).1 1) p.stop := by
        rcases (p.isCut_stop.resolve_left hturn).2 with h | h
        · obtain ⟨w, hw, hle⟩ := (((Eventually.filter_mono nhdsWithin_le_nhds h).and
            (Ioo_mem_nhdsLT p.start_lt_stop)).mono fun w h => And.intro h.2 h.1).exists
          exact absurd hle
            (hm (Ioo_subset_Icc_self hw) (right_mem_Icc.2 p.start_lt_stop.le) hw.2).not_ge
        · exact h
      rw [turnIndex, if_neg hturn, if_pos hmax] at hτ
      simp only [Run.strandEnd, decide_eq_true hlt', cond_true]
      split_ifs at hτ with h
      · exact h
      · exact absurd hτ (by simp [l₁])
    · have hmax : ¬IsLocalMax (fun w => (F.curve p.curve s w).1 1) p.stop := fun h => by
        obtain ⟨w, hw, hle⟩ := (((Eventually.filter_mono nhdsWithin_le_nhds h).and
          (Ioo_mem_nhdsLT p.start_lt_stop)).mono fun w h => And.intro h.2 h.1).exists
        exact (hm (Ioo_subset_Icc_self hw) (right_mem_Icc.2 p.start_lt_stop.le) hw.2).not_ge hle
      rw [turnIndex, if_neg hturn, if_neg hmax] at hτ
      simp only [Run.strandEnd, decide_eq_false hlt'.not_gt, cond_false]
      split_ifs at hτ with h
      · exact h
      · exact absurd hτ (by simp [l₁])

end Canon.Skein.RibbonLevel.Strands.Family

end
