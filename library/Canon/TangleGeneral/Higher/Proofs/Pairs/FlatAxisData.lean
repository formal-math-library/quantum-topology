import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Meets.Cone
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthAxisData
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# The data along the axis of flat births

In an aligned basis of a flat birth below the top axis the vectors up to the axis are the axes of
the rows, so with the standard inner product they are orthogonal to those beyond it, and the rows
read them.  Hence in a chart by these coordinates the data along the axis are in the class of the
pairs of all matrices whose rows pair positively near the axes of the rows, in a cone which bounds
the second derivative of the profile; the unchanged horizontal coordinates are one of them.

## Main results

* `TangleGeneral.Higher.Member.dir_eq_zero_of_flatHeight`: the vectors up to the axis are flat.
* `TangleGeneral.Higher.Member.pairing_pos_of_flatHeight`: the pairing where the height is not
  positive.
* `TangleGeneral.Higher.Member.hasAxisDataAt_flat_of_positive`: the data along the axis.
-/

open Set Canon Canon.Bordism HigherBord CobordismLow CobordismGeneral Matrix
open CobordismGeneral.Generation (Coord axisJet rowDir)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The coordinates off the rows of an aligned flat basis** have, weighted, the squares of
those beyond the axis. -/
theorem sum_offRow_sq_of_flatHeight (hp : (p : ℕ) ≤ n) (ha : M.IsAligned p) (s : ExtSimplex l)
    (hflat : ∀ τ, birthHeight p μ (τ, s.1) = flatHeight p μ (M.dir s.1 τ, s.1))
    (τ : Fin (n + 2) → ℝ) :
    (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * M.dir s.1 τ r ^ 2) =
      ∑ a, if p < a then τ a ^ 2 else 0 := by
  classical
  have hrest : restSign p = 1 := by
    have : p ≠ Fin.last (n + 1) := fun e ↦ by simp [e] at hp
    simp [restSign, this]
  have hax : M.dir s.1 τ (Fin.last (k + n)) = τ p := ha.dir_axis s τ
  have h := hflat τ
  rw [birthHeight, flatHeight] at h
  dsimp only at h
  rw [hax, add_right_inj] at h
  have hleft : ∑ a, axisSign p a * τ a ^ 2 =
      (∑ a, if HasRow p a then (if a = p then 0 else -1) * τ a ^ 2 else 0) +
        ∑ a, if p < a then τ a ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases lt_trichotomy a p with h' | rfl | h'
    · have hh : HasRow p a := ⟨h'.le, by omega⟩
      simp [axisSign, h', h'.ne, h'.not_gt, hh]
    · simp [axisSign_self]
    · have hh : ¬ HasRow p a := fun e ↦ h'.not_ge e.1
      simp [axisSign, h', h'.ne', h'.not_gt, hh]
  have hright : ∀ r', flatWeight p r' * M.dir s.1 τ r' ^ 2 =
      (if IsRow p r' then (if rowCoord p r' = p then 0 else -1) * τ (rowCoord p r') ^ 2 else 0) +
        if IsRow p r' then 0 else 3 * ((n : ℝ) + 2) * M.dir s.1 τ r' ^ 2 := fun r' ↦ by
    by_cases hr' : IsRow p r'
    · have hd : M.dir s.1 τ r' = τ (rowCoord p r') := by
        have h₁ := hr'.2
        exact ha s τ _ (Fin.le_def.2 (by simp; omega)) r' hr'.1 (by simp; omega)
      simp only [flatWeight, if_pos hr', hd, rowCoord_eq_self_iff hr']
      ring
    · simp only [flatWeight, if_neg hr', hrest]
      ring
  rw [hleft, Finset.sum_congr rfl fun r' _ ↦ hright r', Finset.sum_add_distrib,
    sum_isRow (k := k) fun a ↦ (if a = p then 0 else -1) * τ a ^ 2, add_right_inj] at h
  exact h.symm

/-- In an aligned basis in which the flat height is that of a birth the vectors up to the axis
have no coordinates off the rows. -/
theorem dir_eq_zero_of_flatHeight (hp : (p : ℕ) ≤ n) (ha : M.IsAligned p) (s : ExtSimplex l)
    (hflat : ∀ τ, birthHeight p μ (τ, s.1) = flatHeight p μ (M.dir s.1 τ, s.1))
    {τ : Fin (n + 2) → ℝ} (hτ : ∀ a, p < a → τ a = 0) {r : Fin (k + (n + 1))}
    (hr : ¬ IsRow p r) : M.dir s.1 τ r = 0 := by
  have h := sum_offRow_sq_of_flatHeight hp ha s hflat τ
  rw [Finset.sum_eq_zero (f := fun a ↦ if p < a then τ a ^ 2 else 0) fun a _ ↦ by
    split_ifs with h' <;> simp [hτ a, *]] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ ?_).1 h r (Finset.mem_univ r)
  · rw [if_neg hr] at this
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  · split_ifs <;> positivity

/-- **In an aligned flat basis the rows of a matrix pair positively where the height is not
positive**, when they do near the axes of the rows in a cone bounding the second derivative. -/
theorem pairing_pos_of_flatHeight (hp : (p : ℕ) ≤ n) (ha : M.IsAligned p) (s : ExtSimplex l)
    (hflat : ∀ τ, birthHeight p μ (τ, s.1) = flatHeight p μ (M.dir s.1 τ, s.1))
    {g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {C c : ℝ}
    (hg : IsPositiveNearRows p g C) (hC : 1 ≤ C) (hc : -(2 * C) ≤ c) {τ : Fin (n + 2) → ℝ}
    (hτ : τ ≠ 0) (hH : τ p ^ 2 * c + ∑ b, 2 * axisSign p b * τ b ^ 2 ≤ 0) :
    0 < ∑ b : Fin ((p : ℕ) + 1),
      birthRows M g LinearMap.id s.1 τ (rowDir b) * τ (b.castLE p.isLt) := by
  set y := M.dir s.1 τ with hy
  have hq : rowCount p = (p : ℕ) + 1 := rowCount_of_le hp
  have hz : slopeCoords p y = fun b ↦ τ ((finCongr hq b).castLE p.isLt) := funext fun b ↦ by
    have hb := Nat.le_of_lt_succ (finCongr hq b).2
    exact ha s τ _ (Fin.le_def.2 hb) (slopeRow p b) (by simp [slopeRow])
      (by simp [slopeRow, hq]; omega)
  have hsum : (∑ b, if b ≤ p then τ b ^ 2 else 0) = slopeCoords p y ⬝ᵥ slopeCoords p y := by
    rw [hz, dotProduct, (finCongr hq).sum_comp fun b ↦ τ (b.castLE p.isLt) * τ (b.castLE p.isLt),
      ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (a : Fin ((p : ℕ) + 1)) _ ↦ a.castLE p.isLt)
      (fun a _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.le_def.2 (show (a : ℕ) ≤ p from Nat.le_of_lt_succ a.2)⟩)
      (fun a _ b _ e ↦ Fin.castLE_injective _ e) (fun b hb ↦ ⟨⟨b, Nat.lt_succ_of_le
        (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, rfl⟩) fun a _ ↦ (sq _).symm
  have hbound : (∑ b, if p < b then τ b ^ 2 else 0) ≤ C * ∑ b, if b ≤ p then τ b ^ 2 else 0 := by
    have hterm : ∀ b, 2 * (if p < b then τ b ^ 2 else 0) -
        2 * (C * if b ≤ p then τ b ^ 2 else 0) ≤
        2 * axisSign p b * τ b ^ 2 + if b = p then τ p ^ 2 * c else 0 := fun b ↦ by
      rcases lt_trichotomy b p with hb | rfl | hb
      · simp [axisSign, hb, hb.le, hb.ne, hb.not_gt]
        nlinarith [sq_nonneg (τ b)]
      · simp [axisSign_self]
        nlinarith [sq_nonneg (τ b)]
      · simp [axisSign, hb, hb.not_gt, hb.ne', hb.not_ge]
    have hsum' := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hterm b
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)] at hsum'
    linarith
  have hoff : offRowPart p y ⬝ᵥ offRowPart p y ≤ C * (slopeCoords p y ⬝ᵥ slopeCoords p y) := by
    rw [← hsum]
    refine le_trans ?_ hbound
    rw [← sum_offRow_sq_of_flatHeight hp ha s hflat τ]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [offRowPart_apply]
    split_ifs
    · simp
    · nlinarith [sq_nonneg (y r), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hy0 : y ≠ 0 := fun e ↦ hτ <| by
    rw [← M.along_dir s τ, ← hy, e, map_zero]
  refine (hg y hy0 hoff).trans_eq ?_
  rw [hz]
  refine Fintype.sum_equiv (finCongr hq) _ _ fun b ↦ ?_
  rw [show (rowDir (finCongr hq b) : Fin (n + 2)) = Fin.castSucc (⟨n + 1 + b - rowCount p, by
      have := b.isLt; omega⟩ : Fin (n + 1)) from Fin.ext (by simp [hq, rowDir]), birthRows,
    Fin.snoc_castSucc]
  rfl

section Point

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {s : ExtSimplex l} (hμ : ContDiff ℝ ∞ μ) (hp : (p : ℕ) ≤ n) (ha : M.IsAligned p)
  (hheight : M.height = birthHeight p μ)
  (hflat : ∀ τ, M.height (τ, s.1) = flatHeight p μ (M.dir s.1 τ, s.1))
  {f : Coord (n + 2) → ℝ} (hF : ∀ y, f y = birthHeight p μ (y, s.1)) {t₀ : ℝ}
  {m : Mark k (n + 1)} (hm : ReadsRows p m) (hm₂ : m.2.1.1 = 1) (hm₃ : m.2.2 = 0)
  (hlast : ∀ b, b ≤ p → m.1 b ⬝ᵥ lastUnit k (n + 1) = 0)
  (hthird : 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) t₀) {C : ℝ} (hC : 1 ≤ C)
  (hbd : -(2 * C) ≤ deriv (deriv fun t ↦ μ (t, s.1)) t₀) (hg : ∀ i, IsPositiveNearRows p (g i) C)

include hμ hp ha hheight hflat hF hm hm₂ hm₃ hlast hthird hC hbd hg

/-- **The data of flat births in one frame** below the top axis: with a mark reading the rows and
the velocities of an aligned basis the jet along the axis is in the class of the pairs of matrices
whose rows pair positively near the axes of the rows, in a cone bounding the second derivative of
the profile. -/
theorem isPairClass_axisJet_flat (E : Coord (n + 2) →L[ℝ] Canon.Bordism.Ambient (n + 2))
    (A : Coord (n + 2) →L[ℝ] Coord (n + 2))
    (hE : ∀ u, coordVector (k := k) (E u) = horizontalIncl k (n + 1) (M.dir s.1 u) +
      M.slope (Pi.single p t₀, s.1) u • lastUnit k (n + 1))
    {Mf : Fin (n + 2) → Coord (n + 2)} (hf : IsOrthoFrame m.2.1 fun i ↦ E (Mf i)) {c : ℝ}
    (hc : c ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) t₀)) :
    IsPairClass g p (ofJet (axisJet f p t₀ A Mf (slopeLabels m fun i ↦ E (Mf i)) c)) := by
  have hrow : ∀ τ (b : Fin (n + 2)), b ≤ p → ∀ r : Fin (k + (n + 1)),
      (r : ℕ) + p + 1 = k + (n + 1) + b → M.dir s.1 τ r = τ b := fun τ b hb r hr ↦ by
    have := Fin.le_def.1 hb
    exact ha s τ b hb r (by omega) hr
  refine isPairClass_axisJet_birth (M := M) hμ hF E A (fun u ↦ ?_) (fun b hb u ↦ ?_)
    (fun u u' hu hu' ↦ ?_) hthird (fun c hc _ i τ hτ hH _ ↦ ?_) hf hc
  · ext r
    simp [hm₃, hE u, horizontal, horizontalIncl, lastUnit]
  · have := Fin.le_def.1 hb
    rw [hE u, dotProduct_add, dotProduct_smul, hlast b hb, smul_zero,
      add_zero, hm b hb ⟨k + (n + 1) + b - (p + 1), by omega⟩ (by simp; omega)]
    exact hrow u b hb _ (by simp; omega)
  · rw [weightedDot, hm₂, one_mulVec, hE u, hE u']
    have hslope : M.slope (Pi.single p t₀, s.1) u = 0 := by
      have h : M.slope (Pi.single p t₀, s.1) u =
          fderiv ℝ (birthHeight p μ) (Pi.single p t₀, s.1) (u, 0) := by simp [slope, hheight]
      rw [h, fderiv_birthHeight_inl hμ, hu p le_rfl, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rcases eq_or_ne b p with rfl | hb
      · simp [axisSign_self]
      · simp [Pi.single_eq_of_ne hb]
    have hz' : horizontalIncl k (n + 1) (M.dir s.1 u) ⬝ᵥ lastUnit k (n + 1) = 0 := by
      simp [lastUnit, horizontalIncl]
    have hd : ∀ w w' : Fin (k + (n + 1)) → ℝ,
        horizontalIncl k (n + 1) w ⬝ᵥ horizontalIncl k (n + 1) w' = w ⬝ᵥ w' := fun w w' ↦ by
      show ∑ r : Fin (k + (n + 1) + 1), _ = _
      rw [Fin.sum_univ_castSucc]
      simp [horizontalIncl, dotProduct]
    rw [hslope, zero_smul, add_zero, dotProduct_add, dotProduct_smul, hz', smul_zero, add_zero, hd]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : IsRow p r
    · have hb : rowCoord p r ≤ p := Fin.le_def.2 (by simp; omega)
      have h₁ := hr.2
      rw [hrow u _ hb r (by simp; omega), hu _ hb, zero_mul]
    · rw [dir_eq_zero_of_flatHeight hp ha s
        (fun τ ↦ (congrFun hheight _).symm.trans (hflat τ)) hu' hr, mul_zero]
  · exact pairing_pos_of_flatHeight hp ha s
      (fun τ ↦ (congrFun hheight _).symm.trans (hflat τ)) (hg i) hC
      ((le_min (by linarith) hbd).trans hc.1) hτ hH

/-- **The data at a point of the axis of flat births** for their velocities. -/
theorem hasAxisDataAt_flat_of_positive {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
    (hV : ∀ u, V u = horizontalIncl k (n + 1) (M.dir s.1 u) +
      M.slope (Pi.single p t₀, s.1) u • lastUnit k (n + 1)) :
    HasAxisDataAt p (IsPairClass g p) m V f t₀ := fun _ hf _ hc ↦
  isPairClass_axisJet_flat hμ hp ha hheight hflat hF hm hm₂ hm₃ hlast hthird hC hbd hg
    (((prependTimesEquiv k (n + 2) : Canon.Bordism.Ambient (k + (n + 2)) →L[ℝ]
      Canon.Bordism.Ambient (n + 2))).comp ((ContinuousLinearMap.inr ℝ (ℕ → ℝ) _).comp V))
    (velocityTimes V) (fun u ↦ by simpa [coordVector] using hV u) hf hc

end Point

end TangleGeneral.Higher.Member
