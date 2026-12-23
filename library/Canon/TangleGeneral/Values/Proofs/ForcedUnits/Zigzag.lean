import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Paths
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.ShapeMember
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# The embedded zigzag over the configuration of a birth

The graph of a cubic in the last space coordinate and the time is cut by one family of intervals:
below the middle time the first cut of space misses it, above the second one.  So it is clear
of the faces in the configuration of a birth, and the reflected graph of those in the mirrored
configuration.

## Main definitions

* `TangleGeneral.Values.pairIntervals`: the intervals.
* `TangleGeneral.Values.cubicPath`: the graphs.

## Main results

* `TangleGeneral.Values.or_of_mem_avoiding`: the vertices of faces in the configurations.
* `TangleGeneral.Values.isClear_cubic`: a cubic over the intervals.
-/

open CategoryTheory Opposite HigherBord
open CobordismGeneral.Values (mirrorRegion)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The intervals of the configuration: four in space and three in time. -/
def pairIntervals (l : ℕ) :
    ∀ r : Fin 2, IntSimplex (CobordismLow.Local.pairIndex r).len l
  | 0 => fixedIntervals (![-20, -13 / 10, 3 / 10, 15] : Fin 4 → ℝ)
      (![-15, -3 / 10, 13 / 10, 20] : Fin 4 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) l
  | 1 => fixedIntervals (![-9, -1 / 4, 8] : Fin 3 → ℝ)
      (![-8, 1 / 4, 9] : Fin 3 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) l

/-- The height of the zigzag and of its reflection. -/
def cubicHeight (σ : ℝ) (q : ℝ × (Fin 1 → ℝ)) : ℝ :=
  σ * (q.1 ^ 3 - 3 * q.1)

/-- It is smooth. -/
theorem contDiff_cubicHeight (σ : ℝ) : ContDiff ℝ ∞ (cubicHeight σ) := by
  unfold cubicHeight
  fun_prop

/-- The zigzag. -/
abbrev cubicPath (σ : ℝ) : PlanePath 0 :=
  graphPath (cubicHeight σ) (contDiff_cubicHeight σ)

/-- Far out the cubic leaves the times of the configuration. -/
theorem nine_lt_abs_cubic {τ : ℝ} (h : 3 ≤ |τ|) : 9 < |τ ^ 3 - 3 * τ| := by
  rw [show τ ^ 3 - 3 * τ = τ * (τ ^ 2 - 3) by ring, abs_mul]
  have h6 : 6 ≤ |τ ^ 2 - 3| := by
    rw [← sq_abs τ]
    exact le_trans (by nlinarith) (le_abs_self _)
  nlinarith [abs_nonneg τ]

/-- The values of the cubic over the two inner intervals. -/
theorem cubic_cut {τ : ℝ} (h₁ : 3 / 10 ≤ τ) (h₂ : τ ≤ 13 / 10) :
    τ ^ 3 - 3 * τ < -1 / 4 ∧ -2 ≤ τ ^ 3 - 3 * τ := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂),
    sq_nonneg (τ - 1), mul_nonneg (sq_nonneg (τ - 1)) (by linarith : (0 : ℝ) ≤ τ + 2)]

/-- Where the cubic turns it has the values `±2`. -/
theorem abs_cubic_of_deriv {τ : ℝ} (h : 3 * τ ^ 2 - 3 = 0) : |τ ^ 3 - 3 * τ| = 2 := by
  have h2 : τ ^ 2 = 1 := by linarith
  have h3 : τ ^ 3 - 3 * τ = -2 * τ := by linear_combination τ * h2
  rw [h3, abs_mul, show |τ| = 1 from (sq_eq_one_iff.1 h2).elim (fun e ↦ by simp [e])
    fun e ↦ by simp [e]]
  norm_num

variable {K : Fin 2 → SimplexCategory} {θ : K ⟶ CobordismLow.Local.pairIndex}

/-- The bounds of the three time intervals. -/
theorem time_bounds (c : Fin 3) :
    (-9 ≤ (![-9, -1 / 4, 8] : Fin 3 → ℝ) c ∧ (![-8, 1 / 4, 9] : Fin 3 → ℝ) c ≤ 9) ∧
      (c ≠ 2 → (![-8, 1 / 4, 9] : Fin 3 → ℝ) c ≤ 1 / 4) ∧
      (c ≠ 0 → -1 / 4 ≤ (![-9, -1 / 4, 8] : Fin 3 → ℝ) c) ∧
      (c = 2 → (![-9, -1 / 4, 8] : Fin 3 → ℝ) c = 8) ∧
      (c = 0 → (![-8, 1 / 4, 9] : Fin 3 → ℝ) c = -8) := by
  fin_cases c <;> norm_num [Fin.ext_iff]

/-- **A cubic is clear of the intervals of a face** which selects a cut only with times on one
side of the middle: below for the first cut and above for the second, or the other way round for
the reflected cubic. -/
theorem isClear_cubic {σ : ℝ}
    (h : σ = 1 ∧ ((∀ x, (θ 0).toOrderHom x ≠ (1 : Fin 4)) ∨
          (∀ y, (θ 1).toOrderHom y ≠ (2 : Fin 3)) ∨ ∀ y, (θ 1).toOrderHom y = (2 : Fin 3)) ∧
        ((∀ x, (θ 0).toOrderHom x ≠ (2 : Fin 4)) ∨
          (∀ y, (θ 1).toOrderHom y ≠ (0 : Fin 3)) ∨ ∀ y, (θ 1).toOrderHom y = (0 : Fin 3)) ∨
      σ = -1 ∧ ((∀ x, (θ 0).toOrderHom x ≠ (1 : Fin 4)) ∨
          (∀ y, (θ 1).toOrderHom y ≠ (0 : Fin 3)) ∨ ∀ y, (θ 1).toOrderHom y = (0 : Fin 3)) ∧
        ((∀ x, (θ 0).toOrderHom x ≠ (2 : Fin 4)) ∨
          (∀ y, (θ 1).toOrderHom y ≠ (2 : Fin 3)) ∨ ∀ y, (θ 1).toOrderHom y = (2 : Fin 3))) :
    (cubicPath σ).IsClear (pairIntervals 0) θ := by
  refine ⟨fun τ s _ ht x hx ↦ ?_, fun τ s _ x hx₁ hx₂ ↦ ?_⟩
  · change (![-20, -13 / 10, 3 / 10, 15] : Fin 4 → ℝ) ((θ 0).toOrderHom x) ≤ τ at hx
    change (![-15, -3 / 10, 13 / 10, 20] : Fin 4 → ℝ) ((θ 0).toOrderHom x) < τ
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨⟨b₀, -⟩, -, haboveL, hbotL, -⟩ := time_bounds ((θ 1).toOrderHom 0)
    obtain ⟨⟨-, b₁⟩, hbelowL, -, -, htopL⟩ := time_bounds ((θ 1).toOrderHom (Fin.last _))
    obtain ⟨t₁, t₂⟩ : (![-9, -1 / 4, 8] : Fin 3 → ℝ) ((θ 1).toOrderHom 0) < cubicHeight σ (τ, s.1)
        ∧ cubicHeight σ (τ, s.1) < (![-8, 1 / 4, 9] : Fin 3 → ℝ) ((θ 1).toOrderHom (Fin.last _)) :=
      ht
    simp only [cubicHeight] at t₁ t₂
    have below : (∀ y, (θ 1).toOrderHom y ≠ (2 : Fin 3)) →
        σ * (τ ^ 3 - 3 * τ) < 1 / 4 := fun h ↦ t₂.trans_le (hbelowL (h _))
    have above : (∀ y, (θ 1).toOrderHom y ≠ (0 : Fin 3)) →
        -1 / 4 < σ * (τ ^ 3 - 3 * τ) := fun h ↦ (haboveL (h _)).trans_lt t₁
    have top : (∀ y, (θ 1).toOrderHom y = (2 : Fin 3)) → 8 < σ * (τ ^ 3 - 3 * τ) := fun h ↦
      (hbotL (h _)).symm.trans_lt t₁
    have bottom : (∀ y, (θ 1).toOrderHom y = (0 : Fin 3)) → σ * (τ ^ 3 - 3 * τ) < -8 := fun h ↦
      t₂.trans_eq (htopL (h _))
    have hout : 3 ≤ |τ| → False := fun h3 ↦ by
      have h9 := nine_lt_abs_cubic h3
      have h9' : |σ * (τ ^ 3 - 3 * τ)| ≤ 9 := abs_le.2 ⟨by linarith, by linarith⟩
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp only [one_mul, neg_one_mul, abs_neg] at h9' <;> linarith
    rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) ((θ 0).toOrderHom x) with
      hc' | hc' | hc' | hc' <;> rw [hc'] at hx hc
    · exact hout (le_abs.2 (Or.inr (by
        change τ ≤ -15 at hc
        linarith)))
    · change -13 / 10 ≤ τ at hx
      change τ ≤ -3 / 10 at hc
      obtain ⟨ha, hb⟩ := cubic_cut (τ := -τ) (by linarith) (by linarith)
      rw [show (-τ) ^ 3 - 3 * -τ = -(τ ^ 3 - 3 * τ) by ring] at ha hb
      rcases h with ⟨rfl, h₁, -⟩ | ⟨rfl, h₁, -⟩ <;>
        rcases h₁.resolve_left (fun h ↦ h x hc') with h' | h'
      · linarith [below h']
      · linarith [top h']
      · linarith [above h']
      · linarith [bottom h']
    · change 3 / 10 ≤ τ at hx
      change τ ≤ 13 / 10 at hc
      obtain ⟨ha, hb⟩ := cubic_cut hx hc
      rcases h with ⟨rfl, -, h₂⟩ | ⟨rfl, -, h₂⟩ <;>
        rcases h₂.resolve_left (fun h ↦ h x hc') with h' | h'
      · linarith [above h']
      · linarith [bottom h']
      · linarith [below h']
      · linarith [top h']
    · exact hout (le_abs.2 (Or.inl (by
        change 15 ≤ τ at hx
        linarith)))
  · have hd : HasDerivAt (fun z ↦ cubicHeight σ (z, s.1)) (σ * (3 * τ ^ 2 - 3)) τ := by
      have := (((hasDerivAt_pow 3 τ).sub ((hasDerivAt_id τ).const_mul 3))).const_mul σ
      simpa [cubicHeight] using this
    rw [velocity_graphPath hd]
    intro h0
    have hσ : σ = 1 ∨ σ = -1 := h.imp And.left And.left
    have h0' : 3 * τ ^ 2 - 3 = 0 := by
      rcases hσ with rfl | rfl <;> linarith [show _ * (3 * τ ^ 2 - 3) = (0 : ℝ) from h0]
    change (![-9, -1 / 4, 8] : Fin 3 → ℝ) ((θ 1).toOrderHom x) ≤ σ * (τ ^ 3 - 3 * τ) at hx₁
    change σ * (τ ^ 3 - 3 * τ) ≤ (![-8, 1 / 4, 9] : Fin 3 → ℝ) ((θ 1).toOrderHom x) at hx₂
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) ((θ 1).toOrderHom x) with
      e' | e' | e' <;> rw [e'] at hx₁ hx₂ <;> norm_num [Matrix.cons_val_two] at hx₁ hx₂ <;>
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 (abs_cubic_of_deriv h0') with e | e <;>
      rcases hσ with rfl | rfl <;> rw [e] at hx₁ hx₂ <;> linarith

omit θ in
/-- A face avoiding a box misses one of its vertices. -/
theorem or_of_mem_avoiding {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J) {x : Fin 4} {y z : Fin 3}
    (h : labelledFace f ∈ CobordismLow.Local.avoiding (k := CobordismLow.Local.pairIndex)
      ({x} : Finset (Fin 4)) ({y, z} : Finset (Fin 3))) :
    (∀ p, (f.unop 0).toOrderHom p ≠ x) ∨ (∀ p, (f.unop 1).toOrderHom p ≠ y) ∨
      ∀ p, (f.unop 1).toOrderHom p ≠ z := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, r, hr⟩ := hc
  refine h ⟨CobordismLow.Local.mem_labels.2 fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e, ?_, ?_⟩
  · exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  · exact Finset.insert_subset (Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq⟩)
      (Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩))

omit θ in
/-- Missing a box on either side: off the middle vertex, only one outer time. -/
theorem eq_outer_of_ne {n : ℕ} {g : Fin (n + 1) → Fin 3} {e d : Fin 3} (hed : e ≠ d) (he : e ≠ 1)
    (hd : d ≠ 1) (h₁ : (∀ p, g p ≠ e) ∨ ∀ p, g p ≠ 1) (h₂ : (∀ p, g p ≠ d) ∨ ∀ p, g p ≠ e) :
    (∀ p, g p ≠ e) ∨ ∀ p, g p = e := by
  rcases h₁ with h₁ | h₁
  · exact Or.inl h₁
  · rcases h₂ with h₂ | h₂
    · refine Or.inr fun p ↦ ?_
      have := h₁ p
      have := h₂ p
      revert hed he hd ‹g p ≠ 1› ‹g p ≠ d›
      generalize g p = c
      fin_cases c <;> fin_cases e <;> fin_cases d <;> simp
    · exact Or.inl h₂

omit θ in
/-- The cubic is clear of the faces in the configuration of a birth. -/
theorem isClear_birth {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ CobordismLow.Local.pairRegion) :
    (cubicPath 1).IsClear (pairIntervals 0) f.unop := by
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h
  refine isClear_cubic (Or.inl ⟨rfl, ?_, ?_⟩)
  · rcases or_of_mem_avoiding f hC with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hD with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 0) (by decide) (by decide) (by decide) h.symm h')
  · rcases or_of_mem_avoiding f hA with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hB with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 2) (by decide) (by decide) (by decide) h h'.symm)

omit θ in
/-- The reflected cubic is clear of the faces in the mirrored configuration. -/
theorem isClear_mirror {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J) (h : labelledFace f ∈ mirrorRegion) :
    (cubicPath (-1)).IsClear (pairIntervals 0) f.unop := by
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h
  refine isClear_cubic (Or.inr ⟨rfl, ?_, ?_⟩)
  · rcases or_of_mem_avoiding f hA with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hB with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 2) (by decide) (by decide) (by decide) h h'.symm)
  · rcases or_of_mem_avoiding f hC with h | h
    · exact Or.inl h
    rcases or_of_mem_avoiding f hD with h' | h'
    · exact Or.inl h'
    exact Or.inr (eq_outer_of_ne (d := 0) (by decide) (by decide) (by decide) h.symm h')

end TangleGeneral.Values

end
