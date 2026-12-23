import Canon.TangleGeneral.Higher.Proofs.Classes.MovedMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Inertia
import Canon.TangleGeneral.Higher.Proofs.Pairs.Degenerate
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamPlaced
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Theory

/-!
# The seam with moving marks lies in the step above the negative squares

In the first stage of the edge the mark moves straight from a starting one, such as that of the
exchange, to one which reads the negative squares, of either sign.  On the kernel of its covectors the second derivative of the height of
the seam is positive, as the covector of the square before the axis reads the axis at most by a
half as much.  So the only critical point is Morse of index one above the number of negative
squares, all along the edge.

## Main definitions

* `TangleGeneral.Higher.Mark.segment`: the straight path between two marks.
* `TangleGeneral.Higher.ReadsSquares c v`: the marks which read the negative squares.
* `TangleGeneral.Higher.IsSeamPath h w v`: the pairs of marks the seam may move between.

## Main results

* `TangleGeneral.Higher.seamForm_pos`: the second derivative on the kernel of the covectors.
* `TangleGeneral.Higher.moveMark_seam_mem`: **the seam with the moving mark is in the step.**
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle CobordismGeneral
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Continuous (moveMark)
open TangleGeneral.Values (horizontalAxis topAxis graphPoint graphPoint_horizontalAxis
  graphPoint_topAxis graphPoint_of_lt lt_or_exists_horizontalAxis heightSlope seamTime
  seamTime_mem seamTime_eq_zero_or seamScale seamScale_mem seamIntervals labelledFace planeTurned
  planeUnturned graphDir graphMember graphMember_path graphMember_slope exchangeMark exchangeRow
  negativeCount negativeAxis negativeCount_eq negativeAxis_val memberStep isPlaced_graphMember)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-! ### Marks -/

/-- **The straight path between two marks.** -/
def Mark.segment {k n : ℕ} (w v : Mark k n) : C(I, Mark k n) where
  toFun θ := ((1 - (θ : ℝ)) • w.1 + (θ : ℝ) • v.1,
    ⟨(1 - (θ : ℝ)) • w.2.1.1 + (θ : ℝ) • v.2.1.1,
      convex_posDef _ w.2.1.2 v.2.1.2 (sub_nonneg.2 θ.2.2) θ.2.1 (by ring)⟩,
    (1 - (θ : ℝ)) • w.2.2 + (θ : ℝ) • v.2.2)
  continuous_toFun := by fun_prop

/-- It starts at the first. -/
theorem Mark.segment_zero {k n : ℕ} (w v : Mark k n) : Mark.segment w v 0 = w :=
  Prod.ext (by simp [segment]) (Prod.ext (Subtype.ext (by simp [segment])) (by simp [segment]))

/-- It ends at the second. -/
theorem Mark.segment_one {k n : ℕ} (w v : Mark k n) : Mark.segment w v 1 = v :=
  Prod.ext (by simp [segment]) (Prod.ext (Subtype.ext (by simp [segment])) (by simp [segment]))

/-- The time of the marks: that of the first stage. -/
def seamMarkTime : C(ExtSimplex 1, I) :=
  ⟨fun s ↦ ⟨seamTime 0 (s.1 1), seamTime_mem _ _⟩,
    (((TangleGeneral.Values.contDiff_seamTime 0).continuous.comp
      ((continuous_apply 1).comp continuous_subtype_val))).subtype_mk _⟩

variable {j m c : ℕ} {ε : Fin m → ℝ}

/-- A mark reads the negative squares when the first covectors are positive on the axes of these
and read none of the other horizontal axes. -/
def ReadsSquares (c : ℕ) (v : Mark (j + 1) (m + 1)) : Prop :=
  ∀ a : Fin (m + 2), (a : ℕ) ≤ c → ∃ κ : ℝ, 0 < κ ∧ ∀ b : Fin (m + 2),
    v.1 a (horizontalAxis j b) = if (b : ℕ) = m - c + a then κ else 0

variable (h : IsTailSigns ε c)

/-- The coordinates of the negative squares as axes. -/
def squareAxis (a : Fin (c + 1)) : Fin (m + 1) :=
  ⟨m - c + a, by have := h.le; omega⟩

include h

/-- The covectors of the exchange on the horizontal axes, below the plane. -/
theorem exchangeRow_apply_of_lt {a b : Fin (m + 2)} (ha : (a : ℕ) < c) :
    exchangeRow ε a b = if (b : ℕ) = m - c + a then 1 else 0 := by
  have hc : negativeCount ε = c := by
    rw [negativeCount_eq h.neg_iff]
    have := h.le
    omega
  rw [Values.exchangeRow_of_lt ε (hc.symm ▸ ha)]
  have hv := negativeAxis_val h.neg_iff ⟨(a : ℕ), hc.symm ▸ ha⟩
  have hb := h.le
  induction b using Fin.addCases with
  | left b =>
    simp only [Fin.append_left, Pi.single_apply, Fin.val_castAdd, Fin.ext_iff, hv]
  | right b =>
    simp only [Fin.append_right, Pi.zero_apply, Fin.val_natAdd]
    rw [if_neg (by omega)]

/-- The covector of the exchange at the plane. -/
theorem exchangeRow_apply_of_eq {a b : Fin (m + 2)} (ha : (a : ℕ) = c) :
    exchangeRow ε a b =
      if (b : ℕ) = m then 2 else if (b : ℕ) = m + 1 then -1 else 0 := by
  have hc : negativeCount ε = c := by
    rw [negativeCount_eq h.neg_iff]
    have := h.le
    omega
  rw [Values.exchangeRow_of_eq ε (ha.trans hc.symm)]
  induction b using Fin.addCases with
  | left b =>
    rw [Fin.append_left, if_neg (by simp only [Fin.val_castAdd]; omega),
      if_neg (by simp only [Fin.val_castAdd]; omega)]
    rfl
  | right b =>
    rw [Fin.append_right]
    fin_cases b <;> simp

variable {v : Mark (j + 1) (m + 1)} (hv : ReadsSquares c v)

include hv

/-- **The covectors along the path**: positive on the negative squares, and that of the square
before the axis reads the axis at most by a half as much, and not at all when it has arrived. -/
theorem segment_readsSquares (θ : I) (a : Fin (c + 1)) :
    ∃ l r : ℝ, 0 < l ∧ |r| ≤ l / 2 ∧ (((a : ℕ) < c ∨ (θ : ℝ) = 1) → r = 0) ∧
      ∀ w : Fin (m + 2) → ℝ,
        ∑ b, (Mark.segment (exchangeMark j ε) v θ).1 (a.castLE (by have := h.le; omega))
            (horizontalAxis j b) * w b =
          l * w (squareAxis h a).castSucc + r * w (Fin.last (m + 1)) := by
  have hcm := h.le
  set a' : Fin (m + 2) := a.castLE (by omega)
  obtain ⟨κ, hκ, hb⟩ := hv a' (Nat.lt_succ_iff.1 a.isLt)
  obtain ⟨θ₀, θ₁⟩ := θ.2
  have hseg : ∀ b, (Mark.segment (exchangeMark j ε) v θ).1 a' (horizontalAxis j b) =
      (1 - (θ : ℝ)) * exchangeRow ε a' b + θ * if (b : ℕ) = m - c + a' then κ else 0 := fun b ↦ by
    simp [Mark.segment, exchangeMark, hb]
  have hi : ∀ b : Fin (m + 2), (b : ℕ) = m - c + a' ↔ b = (squareAxis h a).castSucc := fun b ↦ by
    simp [squareAxis, Fin.ext_iff, a']
  have hl₀ : ∀ A : ℝ, 0 < A → 0 < A * (1 - θ) + θ * κ := fun A hA ↦ by
    rcases θ₀.lt_or_eq with e | e
    · nlinarith [mul_pos e hκ]
    · rw [← e]; linarith
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 a.isLt) with ha | ha
  · refine ⟨2 * (1 - θ) + θ * κ, -(1 - θ), hl₀ 2 two_pos, ?_, ?_, fun w ↦ ?_⟩
    · rw [abs_neg, abs_of_nonneg (by linarith)]
      nlinarith
    · rintro (e | e)
      · omega
      · rw [e]; ring
    · have hm : ∀ b : Fin (m + 2), (b : ℕ) = m ↔ b = (squareAxis h a).castSucc := fun b ↦ by
        rw [← hi]
        simp only [a', Fin.val_castLE]
        omega
      have hl : ∀ b : Fin (m + 2), (b : ℕ) = m + 1 ↔ b = Fin.last (m + 1) := fun b ↦ by
        simp [Fin.ext_iff]
      have hne : (squareAxis h a).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
      simp only [hseg, exchangeRow_apply_of_eq h (a := a') ha, hi, hm, hl]
      rw [Fintype.sum_eq_add _ _ hne fun b hb ↦ by simp [hb.1, hb.2]]
      simp only [if_true, if_neg hne, if_neg hne.symm]
      ring
  · have := hl₀ 1 one_pos
    refine ⟨(1 - θ) + θ * κ, 0, by linarith, by simp; linarith, fun _ ↦ rfl, fun w ↦ ?_⟩
    simp only [hseg, exchangeRow_apply_of_lt h (a := a') ha, hi]
    simp [Finset.sum_ite_eq', add_mul, Finset.sum_add_distrib, mul_assoc]

omit hv in
/-- **The marks the seam may move between**: along the straight path the covectors vanish only
where those of the negative squares do, up to a multiple of the axis which is small and only
before the end beside the axis. -/
def IsSeamPath (w v : Mark (j + 1) (m + 1)) : Prop :=
  ∀ (θ : I) (a : Fin (c + 1)), ∃ l r : ℝ, 0 < l ∧ |r| ≤ l / 2 ∧
    (((a : ℕ) < c ∨ (θ : ℝ) = 1) → r = 0) ∧
    ∀ u : Fin (m + 2) → ℝ,
      ∑ b, (Mark.segment w v θ).1 (a.castLE (by have := h.le; omega)) (horizontalAxis j b) * u b =
        0 → l * u (squareAxis h a).castSucc + r * u (Fin.last (m + 1)) = 0

/-- **The mark of the exchange moves to one which reads the negative squares.** -/
theorem isSeamPath_exchangeMark : IsSeamPath h (exchangeMark j ε) v := fun θ a ↦
  have ⟨l, r, hl, hr, hr0, he⟩ := segment_readsSquares h hv θ a
  ⟨l, r, hl, hr, hr0, fun u hu ↦ (he u).symm.trans hu⟩

omit h hv in
/-- The horizontal part of a vector of the plane on a covector. -/
theorem dotProduct_horizontalIncl_graphDir (w : Fin (j + 1 + (m + 2)) → ℝ) (u : Fin (m + 2) → ℝ) :
    w ⬝ᵥ horizontalIncl (j + 1) (m + 1) (graphDir j (m + 1) u) =
      ∑ b, w (horizontalAxis j b) * planeTurned (m + 1) u b := by
  have e : horizontalIncl (j + 1) (m + 1) (graphDir j (m + 1) u) =
      graphPoint j (planeTurned (m + 1) u) 0 := by
    funext i
    refine Fin.lastCases (n := j + 1 + (m + 1)) ?_ (fun i ↦ ?_) i
    · rw [show Fin.last (j + 1 + (m + 1)) = topAxis j (m + 2) from
        Fin.ext (by simp [topAxis]; omega), graphPoint_topAxis]
      rw [show topAxis j (m + 2) = Fin.last (j + 1 + (m + 1)) from
        Fin.ext (by simp [topAxis]; omega)]
      simp [horizontalIncl]
    · refine (congrFun (horizontal_horizontalIncl (k := j + 1) (n := m + 1) _) i).trans ?_
      by_cases hi : j ≤ (i : ℕ)
      · rw [show i.castSucc = horizontalAxis j (⟨i - j, by omega⟩ : Fin (m + 2)) from
          Fin.ext (by simp [horizontalAxis]; omega), graphPoint_horizontalAxis]
        simp [graphDir, hi]
      · rw [graphPoint_of_lt _ _ (show ((i.castSucc : Fin _) : ℕ) < j by simp; omega)]
        simp [graphDir, hi]
  rw [e, Values.graphPoint_zero_eq_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]

/-! ### The second derivative at the minimum -/

omit hv in
/-- The negative directions: the axes of the negative squares. -/
def squareDirections : (Fin (c + 1) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) where
  toFun y b := if hb : m - c ≤ (b : ℕ) ∧ (b : ℕ) ≤ m then
    y ⟨b - (m - c), by have := h.le; omega⟩ else 0
  map_add' y z := funext fun b ↦ by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' t y := funext fun b ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit hv in
/-- **The second derivative is negative on them.** -/
theorem seamForm_neg (t : ℝ) {y : Fin (c + 1) → ℝ} (hy : y ≠ 0) :
    3 * seamScale t * squareDirections h y (Fin.last (m + 1)) ^ 2 +
      2 * ∑ b, seamWeight j h t b * squareDirections h y b.castSucc ^ 2 < 0 := by
  have hcm := h.le
  have hT := (seamScale_mem t).1
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  have hlast : squareDirections h y (Fin.last (m + 1)) = 0 := dif_neg (by simp)
  have hneg : ∀ b, seamWeight j h t b * squareDirections h y b.castSucc ^ 2 ≤ 0 := fun b ↦ by
    rcases lt_or_ge (b : ℕ) (m - c) with hb | hb
    · rw [show squareDirections h y b.castSucc = 0 from
        dif_neg fun e ↦ (lt_irrefl _) (hb.trans_le e.1)]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [seamWeight_le (j := j) h hb t])
        (sq_nonneg _)
  have hlt : ∑ b, seamWeight j h t b * squareDirections h y b.castSucc ^ 2 < 0 := by
    refine Finset.sum_neg' (fun b _ ↦ hneg b) ⟨squareAxis h i, Finset.mem_univ _, ?_⟩
    rw [show squareDirections h y (squareAxis h i).castSucc = y i from
      (dif_pos (show m - c ≤ m - c + (i : ℕ) ∧ m - c + (i : ℕ) ≤ m by omega)).trans
        (congrArg y (Fin.ext (show m - c + (i : ℕ) - (m - c) = i by omega)))]
    exact mul_neg_of_neg_of_pos
      (by linarith [seamWeight_le (j := j) h (a := squareAxis h i) (Nat.le_add_right _ _) t])
      (by positivity)
  rw [hlast]
  linarith

omit hv in
/-- **It is positive where covectors which read the negative squares vanish.** -/
theorem seamForm_pos (t : ℝ) {w : Fin (m + 2) → ℝ} (hw0 : w ≠ 0)
    (hker : ∀ a : Fin (c + 1), ∃ l r : ℝ, 0 < l ∧ |r| ≤ l / 2 ∧
      (((a : ℕ) < c ∨ seamTime 0 t = 1) → r = 0) ∧
      l * w (squareAxis h a).castSucc + r * w (Fin.last (m + 1)) = 0) :
    0 < 3 * seamScale t * w (Fin.last (m + 1)) ^ 2 +
      2 * ∑ b, seamWeight j h t b * w b.castSucc ^ 2 := by
  set X := w (Fin.last (m + 1))
  have hT := (seamScale_mem t).1
  have hcm := h.le
  -- only the square before the axis may remain, beside the axis, with a small weight
  have hlow : -(1 / 4) * (X ^ 2 / 4) ≤
      seamWeight j h t (Fin.last m) * w (Fin.last m).castSucc ^ 2 := by
    obtain ⟨l, r, hl, hr, hr0, he⟩ := hker (Fin.last c)
    rw [show squareAxis h (Fin.last c) = Fin.last m from
      Fin.ext (by simp [squareAxis]; omega)] at he
    rcases seamTime_eq_zero_or 0 t with h1 | h1
    · have hW : seamWeight j h t (Fin.last m) = -(1 / 4) := by
        simp [seamWeight, h1]
      rw [hW]
      obtain ⟨r₀, r₁⟩ := abs_le.1 hr
      have e : (l * w (Fin.last m).castSucc) ^ 2 ≤ (l / 2) ^ 2 * X ^ 2 := by
        rw [show l * w (Fin.last m).castSucc = -(r * X) by linarith, neg_sq, mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' r₀ r₁) (sq_nonneg _)
      nlinarith [mul_pos hl hl]
    · rw [hr0 (Or.inr h1)] at he
      have : w (Fin.last m).castSucc = 0 := by simpa [hl.ne'] using he
      rw [this]
      nlinarith [sq_nonneg X]
  have hrest : ∀ b : Fin m,
      0 ≤ seamWeight j h t b.castSucc * w b.castSucc.castSucc ^ 2 ∧
      (seamWeight j h t b.castSucc * w b.castSucc.castSucc ^ 2 = 0 →
        w b.castSucc.castSucc = 0) := fun b ↦ by
    rcases lt_or_ge (b : ℕ) (m - c) with hb | hb
    · have := one_le_seamWeight (j := j) h (a := b.castSucc) hb t
      exact ⟨by positivity, fun e ↦ by simpa using (mul_eq_zero.1 e).resolve_left (by linarith)⟩
    · obtain ⟨l, r, hl, -, hr0, he⟩ := hker ⟨b - (m - c), by omega⟩
      rw [hr0 (Or.inl (show (b : ℕ) - (m - c) < c by omega)), zero_mul, add_zero,
        show squareAxis h ⟨b - (m - c), _⟩ = b.castSucc from
          Fin.ext (by simp [squareAxis]; omega)] at he
      simp [(mul_eq_zero.1 he).resolve_left hl.ne']
  rw [Fin.sum_univ_castSucc]
  have hpos : 0 ≤ ∑ b : Fin m, seamWeight j h t b.castSucc * w b.castSucc.castSucc ^ 2 :=
    Finset.sum_nonneg fun b _ ↦ (hrest b).1
  by_cases hX : X = 0
  · refine lt_of_le_of_ne ?_ fun e ↦ hw0 ?_
    · nlinarith
    · have hsum : ∑ b : Fin m,
          seamWeight j h t b.castSucc * w b.castSucc.castSucc ^ 2 = 0 := by nlinarith
      obtain ⟨l, r, hl, -, -, he⟩ := hker (Fin.last c)
      funext b
      induction b using Fin.lastCases with
      | last => exact hX
      | cast b =>
        induction b using Fin.lastCases with
        | last =>
          rw [hX, mul_zero, add_zero, show squareAxis h (Fin.last c) = Fin.last m from
            Fin.ext (by simp [squareAxis]; omega)] at he
          simpa [hl.ne'] using he
        | cast b =>
          exact (hrest b).2 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ (hrest b).1).1 hsum b
            (Finset.mem_univ b))
  · nlinarith [mul_le_mul_of_nonneg_right hT (sq_nonneg X), sq_pos_of_ne_zero hX]

/-! ### The step -/

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
  (hf : labelledFace f ∈ pairCorner)

include hf

omit hv in
/-- The seam is placed. -/
theorem isPlaced_seamMember :
    (graphMember (l := 1) j (seamHeight j h) (contDiff_seamHeight h)).sheet.IsPlaced
      (seamIntervals j m c (seamVertices f)) :=
  isPlaced_graphMember _ _ fun _ _ hbox ↦ exists_seam_slope f h hbox hf

omit hv in
/-- **The seam with the moving mark lies in the step two above the negative squares.** -/
theorem moveMark_seam_mem {w : Mark (j + 1) (m + 1)} (hp : IsSeamPath h w v) :
    (memberStep j m (c + 2)).Mem
      (K := op ((Values.solidLevel j m).obj ((consIndex (.mk 1) 2).obj J.unop)))
      (l := op ⦋1⦌)
      (moveMark (Mark.segment w v) seamMarkTime
        ((graphMember (l := 1) j (seamHeight j h) (contDiff_seamHeight h)).sheet.tangle
          (isPlaced_seamMember h f hf))) := by
  refine Member.tangle_moveMark_mem_of_data (L := op ⦋1⦌) (isPlaced_seamMember h f hf) _ _
    (isScaleInvariant_isInFiltration (c + 2)) fun s S x F ch hS hbox hF hch hcrit ↦ ?_
  set M := graphMember (l := 1) j (seamHeight j h) (contDiff_seamHeight h) with hM
  set θ := seamMarkTime s
  set μ := Mark.segment w v θ
  obtain ⟨τ₀, L, hx, hslope, hvec, hH⟩ :=
    M.exists_criticalData_member s hS (w := μ) hF hch hcrit (readLabels μ F)
  refine (CriticalData.isInFiltration_succ _).2 (Or.inl ⟨c + 1, le_rfl, ?_⟩)
  -- the point is the minimum of the profile
  have hx₀ : planeTurned (m + 1) τ₀ = Pi.single (Fin.last (m + 1)) 1 := by
    refine eq_single_of_seam_critical (j := j) f h (s := s) ?_ hf fun a ↦ ?_
    · rw [← graphMember_path]
      exact hx ▸ hbox
    · have e := (graphMember_slope (seamHeight j h) (contDiff_seamHeight h) (τ₀, s.1)
        (planeUnturned (m + 1) (Pi.single a 1))).symm.trans
          (DFunLike.congr_fun hslope _)
      simpa [Pi.single_apply] using e
  -- the second derivative
  have hq : ∀ u, (criticalData ch (readLabels μ F)).hessian u u =
      3 * seamScale (s.1 1) * planeTurned (m + 1) (L u) (Fin.last (m + 1)) ^ 2 +
        2 * ∑ b, seamWeight j h (s.1 1) b * planeTurned (m + 1) (L u) b.castSucc ^ 2 := fun u ↦ by
    rw [hH]
    show fderiv ℝ (fderiv ℝ ((fun y ↦ seamHeight j h (y, s.1)) ∘ planeTurned (m + 1))) τ₀ _ _ = _
    rw [FramedFunctions.fderiv_fderiv_comp (ξ := fun y ↦ seamHeight j h (y, s.1))
      ((((contDiff_seamHeight h).comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffAt)
      (planeTurned (m + 1)).contDiff.contDiffAt]
    rw [show fderiv ℝ ⇑(planeTurned (m + 1)) = fun _ ↦ planeTurned (m + 1) from
      funext fun _ ↦ ContinuousLinearMap.fderiv _]
    simp only [fderiv_fun_const, hx₀, fderiv_fderiv_seamHeight, Pi.single_eq_same]
    simp [pow_two, mul_assoc]
  -- the covectors
  have hlab : ∀ (a : Fin (c + 1)) u,
      labelValues (criticalData ch (readLabels μ F)) (show c + 1 ≤ m + 2 by have := h.le; omega)
        u a = ∑ b, μ.1 (a.castLE (by have := h.le; omega)) (horizontalAxis j b) *
          planeTurned (m + 1) (L u) b := fun a u ↦ by
    rw [labelValues_apply, ← dotProduct_horizontalIncl_graphDir,
      show graphDir j (m + 1) (L u) = M.dir s.1 (L u) from rfl, ← hvec, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine isMorse_of_labels (CobordismGeneral.Generation.isRegular_criticalData
    hch.contDiffAt_snd _) (by have := h.le; omega)
    (f := L.symm.toLinearMap ∘ₗ (planeUnturned (m + 1)).toLinearMap ∘ₗ squareDirections h)
    (fun y hy ↦ ?_) fun u hu hu0 ↦ ?_
  · rw [hq]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Values.planeTurned_planeUnturned]
    exact seamForm_neg h (s.1 1) hy
  · rw [hq]
    refine seamForm_pos h (s.1 1) (fun e ↦ hu0 (L.injective ?_)) fun a ↦ ?_
    · simpa using congrArg (planeUnturned (m + 1)) e
    · obtain ⟨l, r, hl, hr, hr0, he⟩ := hp θ a
      exact ⟨l, r, hl, hr, hr0, he _ ((hlab a u).symm.trans (congrFun hu a))⟩

end TangleGeneral.Higher
