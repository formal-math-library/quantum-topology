import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamHeights
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPoint

/-!
# The seam is placed on the faces of the corner

Where the height of the seam moves along no earlier axis, the earlier squares vanish.  Then over
the sides of a negative square the height is below the intervals of the last direction, over those
of a positive one above them, as the sides move in only when the later negative ones have, and on
the axis the configuration of a pair gives the rest.  The only critical point in the box is the
minimum of the profile.

## Main definitions

* `TangleGeneral.Higher.seamVertices`: the vertices of the three directions at a face.

## Main results

* `TangleGeneral.Higher.exists_seam_slope`: **the heights are placed.**
* `TangleGeneral.Higher.eq_single_of_seam_critical`: the critical points.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord
open CobordismLow.Local (pairIndex pairCorner)
open CobordismLow.Sites (pairProfile pairGrid hasDerivAt_pairProfile)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values (horizontalAxis topAxis graphPoint graphPoint_horizontalAxis
  graphPoint_topAxis graphPoint_of_lt heightSlope lt_or_exists_horizontalAxis seamTime
  seamTime_mem seamTime_eq_zero_or seamStage seamScale seamScale_mem seamGrid seamGrid_zero
  seamGrid_one seamGrid_two seamIntervals seamIntervals_side seamIntervals_last squareFar
  le_squareFar sum_sq_squareFar_le labelledFace pairMap pairMap_mem_pairCorner)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {j m c : ℕ} {ε : Fin m → ℝ}

/-- The vertices of the three directions at a face. -/
abbrev seamVertices {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) :
    (consIndex (.mk 1) 2).obj J.unop ⟶ (consIndex (.mk 1) 2).obj pairIndex :=
  (consIndex (.mk 1) 2).map f.unop

/-- A slope of the graph of a smooth height. -/
theorem heightSlope_eq_fderiv {n l : ℕ} {F : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (x : Fin n → ℝ) (σ : Fin (l + 1) → ℝ) (a : Fin n) :
    heightSlope F x σ a = fderiv ℝ (fun y ↦ F (y, σ)) x (Pi.single a 1) := by
  have h := HasFDerivAt.comp (g := F) x (hF.differentiable (by simp) (x, σ)).hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x σ)
  rw [show (fun y ↦ F (y, σ)) = F ∘ fun y ↦ (y, σ) from rfl, h.fderiv]
  rfl

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)

/-- A face of the corner has no first vertex along the axis. -/
theorem pairCorner_axis_ne_zero (hf : labelledFace f ∈ pairCorner)
    (x : Fin ((J.unop 0).len + 1)) : (f.unop 0).toOrderHom x ≠ 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (CobordismLow.DimensionTwo.DualPart.cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
    ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  exact (pairMap_mem_pairCorner hf).1 x

/-- Over a face of the corner the configuration of a pair is placed in the plane. -/
theorem isPairPlaced_pairCorner (hf : labelledFace f ∈ pairCorner) :
    IsPairPlaced (Generation.pairIntervals (m := 0) f.unop 1) (pairAxisProfile true fun _ ↦ 0) :=
  isPairPlaced_pairIntervals (j := 0) f.unop
    (Values.prefixFace_mem_cubeFaces 0 ((CobordismLow.Local.pairCorner_le_old.trans
      (CobordismLow.Local.pairOld_le.trans CobordismLow.Local.pairCell_le)) hf))

variable (h : IsTailSigns ε c) {s : ExtSimplex 1} {x : Fin (m + 2) → ℝ}
  (hbox : (graphPoint j x (seamHeight j h (x, s.1)), s) ∈
    boxFamily (seamIntervals j m c (seamVertices f)))

include hbox

/-- The coordinates of a side are within its bound. -/
theorem abs_side_le (b : Fin m) {u d : ℝ} (hu : seamTime (seamStage c (m - b)) (s.1 1) = u)
    (hd : squareFar m (m - b) = d) :
    |x b.castSucc.castSucc| ≤ (1 - u) * (2 * d) + u * 9 := by
  have hi : (horizontalAxis j b.castSucc.castSucc : ℕ) < j + m := by simp [horizontalAxis]
  have e : j + m - (horizontalAxis j b.castSucc.castSucc : ℕ) = m - b := by
    simp [horizontalAxis]; omega
  have h₁ := fun t ↦ seamIntervals_side (c := c) (seamVertices f) _ hi t s (by rw [e]) (by rw [e])
  have hx := hbox (horizontalAxis j b.castSucc.castSucc)
  simp only [graphPoint_horizontalAxis] at hx
  rw [← hu, ← hd]
  exact abs_le.2 ⟨(h₁ 0).1.trans hx.1.le, hx.2.le.trans (h₁ (Fin.last _)).2.1⟩

/-- The coordinate before the axis is within nine. -/
theorem abs_before_axis_le : |x (Fin.last m).castSucc| ≤ 9 := by
  have hx := hbox (horizontalAxis j (Fin.last m).castSucc)
  obtain ⟨⟨e₁, e₂⟩, -⟩ := seamIntervals_last (c := c) (seamVertices f)
    (horizontalAxis j (Fin.last m).castSucc) 0 (by simp [horizontalAxis]) s
  simp only [graphPoint_horizontalAxis] at hx
  rw [e₁, e₂] at hx
  have h₁ : ∀ y : Fin 2, -9 ≤ seamGrid.lo 0 y (s.1 1) ∧ seamGrid.hi 0 y (s.1 1) ≤ 9 := fun y ↦ by
    rw [(seamGrid_zero y _).1, (seamGrid_zero y _).2]
    fin_cases y <;> norm_num
  exact abs_le.2 ⟨(h₁ _).1.trans hx.1.le, hx.2.le.trans (h₁ _).2⟩

/-- The axis is in the configuration of a pair. -/
theorem axis_mem :
    x (Fin.last (m + 1)) ∈ Ioo ((Generation.pairIntervals (m := 0) f.unop 1 0).a 0 s)
      ((Generation.pairIntervals (m := 0) f.unop 1 0).b (Fin.last _) s) := by
  have hx := hbox (horizontalAxis j (Fin.last (m + 1)))
  obtain ⟨⟨e₁, e₂⟩, -⟩ := seamIntervals_last (c := c) (seamVertices f)
    (horizontalAxis j (Fin.last (m + 1))) 1 (by simp [horizontalAxis]; omega) s
  simp only [graphPoint_horizontalAxis] at hx
  rw [e₁, e₂] at hx
  exact ⟨lt_of_eq_of_lt (seamGrid_one _ _).1.symm hx.1,
    hx.2.trans_eq (seamGrid_one _ _).2⟩

/-- The height is in the scaled window of the pair. -/
theorem height_mem :
    seamHeight j h (x, s.1) ∈
      Ioo (seamScale (s.1 1) * (Generation.pairIntervals (m := 0) f.unop 1 1).a 0 s)
        (seamScale (s.1 1) * (Generation.pairIntervals (m := 0) f.unop 1 1).b (Fin.last _) s) := by
  have hx := hbox (topAxis j (m + 2))
  obtain ⟨⟨e₁, e₂⟩, -⟩ := seamIntervals_last (c := c) (seamVertices f) (topAxis j (m + 2)) 2
    (by simp [topAxis]; omega) s
  simp only [graphPoint_topAxis] at hx
  rw [e₁, e₂] at hx
  exact ⟨lt_of_eq_of_lt (seamGrid_two _ _).1.symm hx.1,
    hx.2.trans_eq (seamGrid_two _ _).2⟩

/-- With the squares zero the profile is in the window of the pair. -/
theorem profile_mem (hx : ∀ a : Fin (m + 1), x a.castSucc = 0) :
    pairAxisProfile true (fun _ ↦ 0) (x (Fin.last (m + 1)), s.1) ∈
      Ioo ((Generation.pairIntervals (m := 0) f.unop 1 1).a 0 s)
        ((Generation.pairIntervals (m := 0) f.unop 1 1).b (Fin.last _) s) := by
  have e : seamHeight j h (x, s.1) =
      seamScale (s.1 1) * pairAxisProfile true (fun _ ↦ 0) (x (Fin.last (m + 1)), s.1) := by
    simp [seamHeight, hx, pairAxisProfile, Generation.chirality]
  have hT : 0 < seamScale (s.1 1) := by linarith [(seamScale_mem (s.1 1)).1]
  obtain ⟨h₁, h₂⟩ := height_mem f h hbox
  rw [e] at h₁ h₂
  exact ⟨lt_of_mul_lt_mul_left h₁ hT.le, lt_of_mul_lt_mul_left h₂ hT.le⟩

variable (hf : labelledFace f ∈ pairCorner)

include hf

/-- The bounds of the profile and of the height. -/
theorem seam_bounds : |pairProfile 0 (x (Fin.last (m + 1)))| ≤ 61 ∧
    |seamHeight j h (x, s.1)| < 3 * seamScale (s.1 1) := by
  have P := isPairPlaced_pairCorner f hf
  have hX := axis_mem f h hbox
  have hb := P.bound s (x (Fin.last (m + 1)))
    ⟨((P.within_last 0 0 s).1.1).trans hX.1.le, hX.2.le.trans (P.within_last _ 0 s).1.2⟩
  simp only [pairAxisProfile, Generation.chirality, if_true, one_mul] at hb
  have hT := (seamScale_mem (s.1 1)).1
  obtain ⟨h₁, h₂⟩ := height_mem f h hbox
  have w₁ : (-3 : ℝ) ≤ (Generation.pairIntervals (m := 0) f.unop 1 1).a 0 s :=
    (P.within_last 0 0 s).2.1
  have w₂ : (Generation.pairIntervals (m := 0) f.unop 1 1).b (Fin.last _) s ≤ 3 :=
    (P.within_last 0 (Fin.last _) s).2.2
  have l₁ := mul_le_mul_of_nonneg_left w₁ (show 0 ≤ seamScale (s.1 1) by linarith)
  have l₂ := mul_le_mul_of_nonneg_left w₂ (show 0 ≤ seamScale (s.1 1) by linarith)
  exact ⟨abs_le.2 hb, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **Over the sides of a square with the earlier ones zero the height avoids the window.** -/
theorem seam_square_false (a : Fin (m + 1)) (h0 : ∀ b < a, x b.castSucc = 0) {u d : ℝ}
    (hu : seamTime (seamStage c (m - a)) (s.1 1) = u) (hd : squareFar m (m - a) = d)
    (hxa : if (a : ℕ) < m then (1 - u) * d + u * 8 ≤ |x a.castSucc| else 8 ≤ |x a.castSucc|) :
    False := by
  obtain ⟨hP, hh⟩ := seam_bounds f h hbox hf
  obtain ⟨hP₀, hP₁⟩ := abs_le.1 hP
  obtain ⟨hh₀, hh₁⟩ := abs_lt.1 hh
  obtain ⟨hT₀, hT₁⟩ := seamScale_mem (s.1 1)
  have hu' : u ∈ Icc (0 : ℝ) 1 := hu ▸ seamTime_mem _ _
  have hd' : 400 ≤ d := hd ▸ le_squareFar m _
  set W := seamWeight j h (s.1 1)
  have hsum : ∑ b, W b * x b.castSucc ^ 2 = W a * x a.castSucc ^ 2 +
      ∑ b ∈ Finset.univ.filter (a < ·), W b * x b.castSucc ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_right_inj]
    refine (Finset.sum_subset (fun b hb ↦ ?_) fun b hb hb' ↦ ?_).symm
    · simp at hb ⊢; exact hb.ne'
    · simp at hb hb'
      simp [h0 b (lt_of_le_of_ne hb' hb)]
  have h8 : 8 ≤ |x a.castSucc| := by
    split_ifs at hxa
    · nlinarith [hu'.1, hu'.2]
    · exact hxa
  have h64 : 64 ≤ x a.castSucc ^ 2 := by
    rw [← sq_abs]; nlinarith
  simp only [seamHeight] at hh₀ hh₁
  rw [hsum] at hh₀ hh₁
  rcases le_or_gt (m - c) (a : ℕ) with ha | ha
  · -- a negative square, and only negative ones after it
    have hW := seamWeight_le (j := j) h ha (s.1 1)
    have hrest : ∑ b ∈ Finset.univ.filter (a < ·), W b * x b.castSucc ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun b hb ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hb' : (a : ℕ) < b := (Finset.mem_filter.1 hb).2
      have := seamWeight_le (j := j) h (a := b) (ha.trans hb'.le) (s.1 1)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hP₁ (show 0 ≤ seamScale (s.1 1) by linarith),
      mul_le_mul_of_nonneg_left h64 (show 0 ≤ seamScale (s.1 1) by linarith),
      mul_le_mul_of_nonneg_right hW (sq_nonneg (x a.castSucc))]
  · -- a positive square, beside negative ones of weight at most one
    have hcm : c < m := by omega
    have ham : (a : ℕ) < m := by omega
    rw [if_pos ham] at hxa
    let R : Fin (m + 1) → ℝ := fun b ↦ if seamTime 2 (s.1 1) = 0 then
      (if (b : ℕ) < m then 2 * squareFar m (m - b) else 9) else 9
    have hrest : -∑ b ∈ Finset.univ.filter (a < ·), R b ^ 2 ≤
        ∑ b ∈ Finset.univ.filter (a < ·), W b * x b.castSucc ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rcases lt_or_ge (b : ℕ) (m - c) with hb | hb
      · have := mul_nonneg (zero_le_one.trans (one_le_seamWeight (j := j) h hb (s.1 1)))
          (sq_nonneg (x b.castSucc))
        exact (neg_nonpos.2 (sq_nonneg _)).trans this
      · have hWb := neg_one_le_seamWeight (j := j) h hcm hb (s.1 1)
        have hxR : x b.castSucc ^ 2 ≤ R b ^ 2 := by
          refine sq_le_sq' ?_ ?_ <;>
          · have key : |x b.castSucc| ≤ R b := by
              induction b using Fin.lastCases with
              | last =>
                refine (abs_before_axis_le f h hbox).trans (le_of_eq ?_)
                simp [R]
              | cast b =>
                refine (abs_side_le f h hbox b rfl rfl).trans ?_
                have hst : seamStage c (m - b) = 1 := if_pos (by simp at hb; omega)
                have h400 := le_squareFar m (m - b)
                obtain ⟨t₀, t₁⟩ := seamTime_mem 1 (s.1 1)
                rw [hst]
                simp only [R, Fin.val_castSucc, if_pos b.isLt]
                split_ifs with h2
                · nlinarith
                · rw [(seamTime_eq_zero_or 1 (s.1 1)).resolve_left h2]
                  linarith
            linarith [abs_le.1 key]
        nlinarith [mul_le_mul_of_nonneg_right hWb (sq_nonneg (x b.castSucc))]
    have hW := one_le_seamWeight (j := j) h ha (s.1 1)
    by_cases h2 : seamTime 2 (s.1 1) = 0
    · -- the sides are far
      have hu0 : u = 0 := by
        rw [← hu, show seamStage c (m - a) = 2 from if_neg (by omega), h2]
      obtain ⟨a', rfl⟩ : ∃ a' : Fin m, a'.castSucc = a := ⟨⟨a, ham⟩, rfl⟩
      have hR : ∑ b ∈ Finset.univ.filter (a'.castSucc < ·), R b ^ 2 ≤ d ^ 2 / 4 + 81 := by
        rw [Finset.sum_filter, Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last a')]
        simp only [R, if_pos h2, Fin.val_castSucc, Fin.is_lt, if_true, Fin.castSucc_lt_castSucc_iff,
          Fin.val_last, lt_irrefl, if_false]
        have := sum_sq_squareFar_le a'
        rw [Finset.sum_filter] at this
        simp only [Fin.val_castSucc] at hd
        rw [hd] at this
        linarith
      simp only [hu0, sub_zero, one_mul, zero_mul, add_zero] at hxa
      have hx2 : d ^ 2 ≤ x a'.castSucc.castSucc ^ 2 := by
        rw [← sq_abs (x _)]; exact pow_le_pow_left₀ (by linarith) hxa 2
      nlinarith [mul_le_mul_of_nonneg_right hW (sq_nonneg (x a'.castSucc.castSucc)),
        mul_le_mul_of_nonneg_left hP₀ (show 0 ≤ seamScale (s.1 1) by linarith)]
    · -- the later negative ones are at the walls
      have hone := (seamTime_eq_zero_or 1 (s.1 1)).resolve_left h2
      have hR : ∑ b ∈ Finset.univ.filter (a < ·), R b ^ 2 ≤ 81 * ((m : ℝ) + 1) := by
        simp only [R, if_neg h2, Finset.sum_const, nsmul_eq_mul]
        have hc : (((Finset.univ.filter (a < ·)).card : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin _).le
        nlinarith
      have e : W a = 3 * ((m : ℝ) + 2) := by
        simp only [W, seamWeight_of_lt h ha, hone, sub_self, zero_add, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h64 (show (0 : ℝ) ≤ 3 * ((m : ℝ) + 2) by positivity),
        mul_le_mul_of_nonneg_left hP₀ (show 0 ≤ seamScale (s.1 1) by linarith)]

omit hbox hf in
/-- Where the height does not move along the axis of a square the square vanishes. -/
theorem eq_zero_of_seam_slope {a : Fin (m + 1)}
    (hs : heightSlope (seamHeight j h) x s.1 a.castSucc = 0) : x a.castSucc = 0 := by
  rw [heightSlope_eq_fderiv (contDiff_seamHeight h), fderiv_seamHeight_single] at hs
  simpa [seamWeight_ne_zero] using hs

omit hbox hf in
/-- Where it does not move along the axis the profile is critical. -/
theorem deriv_eq_zero_of_seam_slope
    (hs : heightSlope (seamHeight j h) x s.1 (Fin.last (m + 1)) = 0) :
    deriv (fun X ↦ pairAxisProfile true (fun _ ↦ 0) (X, s.1)) (x (Fin.last (m + 1))) = 0 := by
  rw [heightSlope_eq_fderiv (contDiff_seamHeight h), fderiv_seamHeight_last] at hs
  have hT : seamScale (s.1 1) ≠ 0 := by linarith [(seamScale_mem (s.1 1)).1]
  rw [show (fun X ↦ pairAxisProfile true (fun _ ↦ 0) (X, s.1)) = pairProfile 0 from
    funext fun X ↦ by simp [pairAxisProfile, Generation.chirality]]
  exact (mul_eq_zero.1 hs).resolve_left hT

/-- **The heights are placed on the faces of the corner.** -/
theorem exists_seam_slope (i : Fin (j + 1 + (m + 2)))
    (t : Fin (((Values.solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop) i).len + 1))
    (hl : (seamIntervals j m c (seamVertices f) i).a t s ≤
      graphPoint j x (seamHeight j h (x, s.1)) i)
    (hr : graphPoint j x (seamHeight j h (x, s.1)) i ≤
      (seamIntervals j m c (seamVertices f) i).b t s) :
    ∃ a : Fin (m + 2), horizontalAxis j a < i ∧ heightSlope (seamHeight j h) x s.1 a ≠ 0 := by
  by_contra hne
  push Not at hne
  have P := isPairPlaced_pairCorner f hf
  have hzero : ∀ b : Fin (m + 1), horizontalAxis j b.castSucc < i → x b.castSucc = 0 :=
    fun b hb ↦ eq_zero_of_seam_slope h (hne _ hb)
  rcases lt_or_exists_horizontalAxis i with hi | ⟨a, rfl⟩ | rfl
  · rw [graphPoint_of_lt _ _ hi] at hl hr
    have := le_squareFar m (j + m - i)
    obtain ⟨h₀, h₁⟩ := seamTime_mem (seamStage c (j + m - i)) (s.1 1)
    obtain ⟨-, -, e | e⟩ :=
      seamIntervals_side (c := c) (seamVertices f) i (by omega) t s rfl rfl <;>
      nlinarith
  · rw [graphPoint_horizontalAxis] at hl hr
    induction a using Fin.lastCases with
    | last =>
      have hx : ∀ b : Fin (m + 1), x b.castSucc = 0 := fun b ↦
        hzero b (show j + (b : ℕ) < j + (m + 1) by omega)
      obtain ⟨y, -, e₁, e₂⟩ := (seamIntervals_last (c := c) (seamVertices f)
        (horizontalAxis j (Fin.last (m + 1))) 1 (by simp [horizontalAxis]; omega) s).2 t
      rw [e₁] at hl
      rw [e₂] at hr
      rcases P.first s _ (axis_mem f h hbox) (profile_mem f h hbox hx) y with e | e
      · exact e.not_ge ((seamGrid_one _ _).1.symm.trans_le hl)
      · exact e.not_ge (hr.trans_eq (seamGrid_one _ _).2)
    | cast a =>
      refine seam_square_false f h hbox hf a (fun b hb ↦ hzero b (show j + (b : ℕ) < j + a from
        Nat.add_lt_add_left hb j)) rfl rfl ?_
      by_cases ha : (a : ℕ) < m
      · rw [if_pos ha]
        have e : j + m - (horizontalAxis j a.castSucc : ℕ) = m - a := by
          simp [horizontalAxis]; omega
        obtain ⟨-, -, e' | e'⟩ := seamIntervals_side (c := c) (seamVertices f)
          (horizontalAxis j a.castSucc) (by simp [horizontalAxis]; omega) t s
          (by rw [e]) (by rw [e])
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      · rw [if_neg ha]
        obtain ⟨y, -, e₁, e₂⟩ := (seamIntervals_last (c := c) (seamVertices f)
          (horizontalAxis j a.castSucc) 0 (by simp [horizontalAxis]; omega) s).2 t
        rw [e₁] at hl
        rw [e₂] at hr
        have key : ∀ v : Fin 2, seamGrid.lo 0 v (s.1 1) ≤ x a.castSucc →
            x a.castSucc ≤ seamGrid.hi 0 v (s.1 1) → 8 ≤ |x a.castSucc| := fun v h₁ h₂ ↦ by
          rw [(seamGrid_zero v _).1] at h₁
          rw [(seamGrid_zero v _).2] at h₂
          rw [le_abs]
          fin_cases v <;> simp at h₁ h₂
          exacts [Or.inr (by linarith), Or.inl (by linarith)]
        exact key _ hl hr
  · have hall : ∀ a : Fin (m + 2), heightSlope (seamHeight j h) x s.1 a = 0 := fun a ↦
      hne a (show j + (a : ℕ) < j + (m + 2) by omega)
    have hx : ∀ b : Fin (m + 1), x b.castSucc = 0 := fun b ↦ eq_zero_of_seam_slope h (hall _)
    obtain ⟨y, -, e₁, e₂⟩ := (seamIntervals_last (c := c) (seamVertices f) (topAxis j (m + 2)) 2
      (by simp [topAxis]; omega) s).2 t
    rw [graphPoint_topAxis, e₁] at hl
    rw [graphPoint_topAxis, e₂] at hr
    have e : seamHeight j h (x, s.1) = seamScale (s.1 1) *
        pairAxisProfile true (fun _ ↦ 0) (x (Fin.last (m + 1)), s.1) := by
      simp [seamHeight, hx, pairAxisProfile, Generation.chirality]
    have hT : 0 < seamScale (s.1 1) := by linarith [(seamScale_mem (s.1 1)).1]
    rcases P.last s _ (axis_mem f h hbox) (profile_mem f h hbox hx)
      (deriv_eq_zero_of_seam_slope h (hall _)) y with e' | e'
    · exact (mul_lt_mul_of_pos_left e' hT).not_ge
        (((seamGrid_two _ _).1.symm.trans_le hl).trans_eq e)
    · exact (mul_lt_mul_of_pos_left e' hT).not_ge
        ((e.symm.trans_le hr).trans_eq (seamGrid_two _ _).2)

/-- **The critical points are the minima of the profile.** -/
theorem eq_single_of_seam_critical (hs : ∀ a, heightSlope (seamHeight j h) x s.1 a = 0) :
    x = Pi.single (Fin.last (m + 1)) 1 := by
  have hd := deriv_eq_zero_of_seam_slope h (hs (Fin.last (m + 1)))
  rw [show (fun X ↦ pairAxisProfile true (fun _ ↦ 0) (X, s.1)) = pairProfile 0 from
    funext fun X ↦ by simp [pairAxisProfile, Generation.chirality],
    (hasDerivAt_pairProfile 0 _).deriv] at hd
  have hX : -(5 / 8) < x (Fin.last (m + 1)) := by
    refine lt_of_le_of_lt ?_ (axis_mem f h hbox).1
    have key : ∀ v : Fin 4, v ≠ 0 → -(5 / 8) ≤ (pairGrid Unit).lo 0 v () := fun v hv ↦ by
      refine le_trans (le_of_eq ?_) ((pairGrid Unit).monotone_lo 0 () (Fin.one_le_of_ne_zero hv))
      show -(5 / 8 : ℝ) = (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) 1
      norm_num
    exact key _ (pairCorner_axis_ne_zero f hf 0)
  funext b
  induction b using Fin.lastCases with
  | last =>
    rw [Pi.single_eq_same]
    have : x (Fin.last (m + 1)) ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e <;> linarith
  | cast b =>
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last b), eq_zero_of_seam_slope h (hs _)]

end TangleGeneral.Higher
