import Canon.TangleGeneral.Values.Proofs.Forced.Units
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Zigzag

/-!
# The slide of the corner of the zigzags

About its minimum the cubic is a cap over the second and third cut, and so is the reflected cubic
over the first two cuts.  A family of cubics joins the two caps while the intervals slide, clear
of the faces of the corner.

## Main definitions

* `TangleGeneral.Values.capHeight`: the cubics through the two caps.
* `TangleGeneral.Values.slideIntervals`: the sliding intervals.

## Main results

* `TangleGeneral.Values.isClear_capPath`: **the sliding caps are clear of the corner.**
* `TangleGeneral.Values.slide_vertex`: their ends.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open CobordismGeneral.Values (shiftVertices)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The cubics through the cap of the zigzag at `v = 0` and of its reflection at `v = 1`. -/
def capHeight (v x : ℝ) : ℝ :=
  (1 - 2 * v) * x ^ 3 + 3 * x ^ 2 - 2

/-- The caps at the outer cuts: high. -/
theorem capHeight_outer {v x : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) :
    (-23 / 10 ≤ x ∧ x ≤ -13 / 10 ∨ v = 1 ∧ x ≤ -13 / 10 → 1 / 4 < capHeight v x) ∧
      (13 / 10 ≤ x ∧ x ≤ 23 / 10 ∨ v = 0 ∧ 13 / 10 ≤ x → 1 / 4 < capHeight v x) := by
  have key : ∀ {β y : ℝ}, -1 ≤ β → 13 / 10 ≤ y → y ≤ 23 / 10 ∨ β = 1 →
      1 / 4 < β * y ^ 3 + 3 * y ^ 2 - 2 := fun {β y} hβ h₁ h₂ ↦ by
    have hy : (169 : ℝ) / 100 ≤ y ^ 2 := by nlinarith
    have h3 : 0 ≤ y ^ 3 := pow_nonneg (by linarith) 3
    rcases h₂ with h₂ | rfl
    · nlinarith [mul_le_mul_of_nonneg_right hβ h3,
        mul_le_mul_of_nonneg_left (show 7 / 10 ≤ 3 - y by linarith) (sq_nonneg y)]
    · linarith
  constructor <;> intro h
  · have := key (β := -(1 - 2 * v)) (y := -x) (by linarith [hv.1])
      (by rcases h with h | h <;> linarith [h.2])
      (h.imp (fun h ↦ by linarith [h.1]) fun h ↦ by rw [h.1]; norm_num)
    unfold capHeight
    rw [show (1 - 2 * v) * x ^ 3 = -(1 - 2 * v) * (-x) ^ 3 by ring, ← neg_sq x]
    linarith
  · exact key (β := 1 - 2 * v) (by linarith [hv.2]) (by rcases h with h | h <;> linarith [h.1, h.2])
      (h.imp (fun h ↦ h.2) fun h ↦ by rw [h.1]; norm_num)

/-- The caps at the middle cut: low. -/
theorem capHeight_middle {v x : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) (h₁ : -7 / 10 + 2 / 5 * v ≤ x)
    (h₂ : x ≤ 3 / 10 + 2 / 5 * v) : capHeight v x < -1 / 4 := by
  have hx : x ^ 2 ≤ 49 / 100 := by nlinarith
  unfold capHeight
  rcases le_or_gt ((1 - 2 * v) * x ^ 3) 0 with h | h
  · nlinarith
  · have hs : |x| ≤ 1 / 2 := by
      rcases le_total x 0 with h0 | h0
      · have h3 : x ^ 3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) h0]
        have : 1 - 2 * v < 0 := by nlinarith
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h3 : 0 ≤ x ^ 3 := pow_nonneg h0 3
        have : 0 < 1 - 2 * v := by nlinarith
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hb : |(1 - 2 * v) * x ^ 3| ≤ 1 * (1 / 2) ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩)
        (pow_le_pow_left₀ (abs_nonneg x) hs 3) (pow_nonneg (abs_nonneg x) 3) zero_le_one
    have hs' : x ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs x, abs_nonneg x]
    linarith [(abs_le.1 hb).2]

/-- Where a cap turns it is at `-2` or at least `2`. -/
theorem capHeight_of_deriv {v x : ℝ} (hv : 0 ≤ v ∧ v ≤ 1)
    (h : (1 - 2 * v) * (3 * x ^ 2) + 6 * x = 0) : capHeight v x = -2 ∨ 2 ≤ capHeight v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl (by simp [capHeight])
  refine Or.inr ?_
  have h' : (1 - 2 * v) * x = -2 := by
    have : x * (3 * ((1 - 2 * v) * x + 2)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hx]
  have h4 : 4 ≤ x ^ 2 := by
    have hβ : (1 - 2 * v) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hβ (sq_nonneg x)]
  have : capHeight v x = x ^ 2 - 2 := by
    unfold capHeight
    linear_combination x ^ 2 * h'
  linarith

/-- The weight of the middle stretch of the slide. -/
def slideWeight (x : Fin 2 → ℝ) : ℝ :=
  Real.smoothTransition (3 * x 1 - 1)

/-- The paths through the two caps. -/
abbrev capPath : PlanePath 1 :=
  graphPath (fun q ↦ capHeight (slideWeight q.2) (q.1 - (1 - 2 * slideWeight q.2))) (by
    have h : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) ↦ slideWeight q.2 :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)).sub contDiff_const)
    unfold capHeight
    fun_prop)

/-- The four positions of the cuts during the slide. -/
def slideStations : Fin 4 → IntSimplex 3 1
  | 0 => pairIntervals 1 0
  | 1 => fixedIntervals (![-20, -13 / 10, 3 / 10, 23 / 10] : Fin 4 → ℝ)
      (![-15, -3 / 10, 13 / 10, 33 / 10] : Fin 4 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) 1
  | 2 => fixedIntervals (![-20, -33 / 10, -13 / 10, 3 / 10] : Fin 4 → ℝ)
      (![-15, -23 / 10, -3 / 10, 13 / 10] : Fin 4 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) 1
  | 3 => fixedIntervals (![-20, -20, -13 / 10, 3 / 10] : Fin 4 → ℝ)
      (![-15, -15, -3 / 10, 13 / 10] : Fin 4 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) 1

/-- The sliding intervals. -/
def slideIntervals : ∀ r : Fin 2, IntSimplex (CobordismLow.Local.pairIndex r).len 1
  | 0 => IntSimplex.conv ![-2, 1] (IntSimplex.conv ![-1, 2]
      (IntSimplex.conv ![0, 3] (slideStations 0) (slideStations 1)) (slideStations 2))
      (slideStations 3)
  | 1 => pairIntervals 1 1

/-- The weights of the three stretches. -/
theorem slide_weights (s : ExtSimplex 1) :
    ExtSimplex.affine ![0, 3] s = 3 * s.1 1 ∧
      Real.smoothTransition (ExtSimplex.affine ![-1, 2] s) = slideWeight s.1 ∧
      (slideWeight s.1 ≠ 0 → Real.smoothTransition (ExtSimplex.affine ![0, 3] s) = 1) ∧
      (slideWeight s.1 ≠ 1 → Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) = 0) := by
  have hs : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2
  have e : ∀ a b : ℝ, ExtSimplex.affine ![a, b] s = a + (b - a) * s.1 1 := fun a b ↦ by
    simp [ExtSimplex.affine, Fin.sum_univ_two]
    linear_combination a * hs
  refine ⟨by rw [e]; ring, congrArg _ (by rw [e]; ring), fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Real.smoothTransition.one_of_one_le (not_lt.1 fun h' ↦ h ?_)
    exact Real.smoothTransition.zero_of_nonpos (by rw [e] at h'; linarith)
  · refine Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h' ↦ h ?_)
    exact Real.smoothTransition.one_of_one_le (by rw [e] at h'; linarith)

/-- The vertices of a face in the corner. -/
theorem vertices_of_mem_pairCorner {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    {f : op CobordismLow.Local.pairIndex ⟶ J}
    (h : labelledFace f ∈ CobordismLow.Local.pairCorner) :
    (∀ x, (f.unop 0).toOrderHom x ≠ (0 : Fin 4)) ∧ (∀ y, (f.unop 1).toOrderHom y ≠ (2 : Fin 3)) ∧
      ∀ x, (f.unop 0).toOrderHom x = (2 : Fin 4) → ∀ y, (f.unop 1).toOrderHom y ≠ (0 : Fin 3) := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := h
  refine ⟨fun x e ↦ ?_, fun y e ↦ ?_, fun x ex y ey ↦ h₂ ⟨?_, ?_, ?_⟩⟩
  · exact (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))
      (h₀ (Finset.mem_image.2 ⟨x, Finset.mem_univ _, e⟩))
  · exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
      (h₁ (Finset.mem_image.2 ⟨y, Finset.mem_univ _, e⟩))
  · exact CobordismLow.Local.mem_labels.2 fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e
  · exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, ex⟩)
  · exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨y, Finset.mem_univ _, ey⟩)

/-- The slide is clear of the corner. -/
theorem isClear_capPath {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ CobordismLow.Local.pairCorner) :
    capPath.IsClear slideIntervals f.unop := by
  obtain ⟨h₀, h₁, h₂⟩ := vertices_of_mem_pairCorner h
  refine ⟨fun τ s _ ht x hx ↦ ?_, fun τ s _ x hx₁ hx₂ ↦ ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    obtain ⟨t₁, t₂⟩ := ht
    obtain ⟨-, hv', hu, hz⟩ := slide_weights s
    simp only [slideIntervals, slideStations, IntSimplex.conv, pairIntervals, fixedIntervals,
      graphPath_point, hv'] at hx hc t₁ t₂
    have hv : 0 ≤ slideWeight s.1 ∧ slideWeight s.1 ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    set v := slideWeight s.1 with hvd
    set u := Real.smoothTransition (ExtSimplex.affine ![0, 3] s) with hud
    set z := Real.smoothTransition (ExtSimplex.affine ![-2, 1] s) with hzd
    have hu₁ : u ≤ 1 := Real.smoothTransition.le_one _
    have hz₀ : 0 ≤ z := Real.smoothTransition.nonneg _
    obtain ⟨-, hlast, -⟩ := time_bounds ((f.unop 1).toOrderHom (Fin.last _))
    obtain ⟨-, -, hfirst, -⟩ := time_bounds ((f.unop 1).toOrderHom 0)
    rcases (by decide : ∀ c : Fin 4, c ≠ 0 → c = 1 ∨ c = 2 ∨ c = 3) _ (h₀ x) with e | e | e <;>
      rw [e] at hx hc <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at hx hc
    · have key := (capHeight_outer (x := τ - (1 - 2 * v)) hv).1
      rcases eq_or_ne v 1 with hv1 | hv1
      · have := key (Or.inr ⟨hv1, by rw [hv1] at hc ⊢; nlinarith⟩)
        linarith [hlast (h₁ _)]
      · rw [hz hv1] at hx hc
        have := key (Or.inl ⟨by linarith, by linarith⟩)
        linarith [hlast (h₁ _)]
    · have := capHeight_middle hv (x := τ - (1 - 2 * v)) (by
        rcases eq_or_ne v 1 with hv1 | hv1
        · rw [hv1] at hx ⊢; linarith
        · rw [hz hv1] at hx; linarith) (by
        rcases eq_or_ne v 1 with hv1 | hv1
        · rw [hv1] at hc ⊢; linarith
        · rw [hz hv1] at hc; linarith)
      linarith [hfirst (h₂ x e 0)]
    · have key := (capHeight_outer (x := τ - (1 - 2 * v)) hv).2
      rcases eq_or_ne v 0 with hv0 | hv0
      · have hz' := hz (by rw [hv0]; norm_num)
        rw [hv0, hz'] at hx
        have := key (Or.inr ⟨hv0, by rw [hv0]; nlinarith⟩)
        linarith [hlast (h₁ _)]
      · rw [hu hv0] at hx hc
        rcases eq_or_ne v 1 with hv1 | hv1
        · rw [hv1] at hx hc
          have := key (Or.inl ⟨by rw [hv1]; linarith, by rw [hv1]; linarith⟩)
          linarith [hlast (h₁ _)]
        · rw [hz hv1] at hx hc
          have := key (Or.inl ⟨by linarith, by linarith⟩)
          linarith [hlast (h₁ _)]
  · set v := slideWeight s.1 with hvd
    have hd : HasDerivAt
        (fun w ↦ capHeight (slideWeight s.1) (w - (1 - 2 * slideWeight s.1)))
        ((1 - 2 * v) * (3 * (τ - (1 - 2 * v)) ^ 2) + 6 * (τ - (1 - 2 * v))) τ := by
      have h1 := (hasDerivAt_id τ).sub_const (1 - 2 * v)
      have := (((h1.pow 3).const_mul (1 - 2 * v)).add ((h1.pow 2).const_mul 3)).sub_const 2
      exact this.congr_deriv (by simp; ring)
    rw [velocity_graphPath hd]
    intro h0
    change _ ≤ capHeight v (τ - (1 - 2 * v)) at hx₁
    change capHeight v (τ - (1 - 2 * v)) ≤ _ at hx₂
    have := capHeight_of_deriv (v := v) ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩ h0
    simp only [slideIntervals, pairIntervals, fixedIntervals] at hx₁ hx₂
    rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) _ (h₁ x) with e | e <;>
      rw [e] at hx₁ hx₂ <;> norm_num at hx₁ hx₂ <;> rcases this with h' | h' <;> linarith

/-- The intervals of the mirrored corner. -/
def shiftedIntervals (r : Fin 2) : IntSimplex (CobordismLow.Local.pairIndex r).len 0 :=
  (pairIntervals 0 r).reindex (shiftVertices r).toOrderHom

/-- The path and the intervals at the two ends of the slide. -/
theorem slide_vertex :
    ((∀ r x, (slideIntervals r).a x (ExtSimplex.vertex 0) =
        (pairIntervals 0 r).a x (ExtSimplex.vertex 0) ∧
      (slideIntervals r).b x (ExtSimplex.vertex 0) =
        (pairIntervals 0 r).b x (ExtSimplex.vertex 0)) ∧
      ∀ τ, capPath.point (τ, (ExtSimplex.vertex 0).1) =
        (cubicPath 1).point (τ, (ExtSimplex.vertex 0).1)) ∧
    (∀ r x, (slideIntervals r).a x (ExtSimplex.vertex 1) =
        (shiftedIntervals r).a x (ExtSimplex.vertex 0) ∧
      (slideIntervals r).b x (ExtSimplex.vertex 1) =
        (shiftedIntervals r).b x (ExtSimplex.vertex 0)) ∧
      ∀ τ, capPath.point (τ, (ExtSimplex.vertex 1).1) =
        (cubicPath (-1)).point (τ, (ExtSimplex.vertex 0).1) := by
  refine ⟨⟨fun r x ↦ ?_, fun τ ↦ ?_⟩, fun r x ↦ ?_, fun τ ↦ ?_⟩
  · fin_cases r <;> constructor <;>
      simp [slideIntervals, slideStations, IntSimplex.conv, pairIntervals, fixedIntervals,
        ExtSimplex.affine, ExtSimplex.vertex, Real.smoothTransition.zero_of_nonpos]
  · simp [slideWeight, capHeight, cubicHeight, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos]
    ring
  · fin_cases r <;> fin_cases x <;> constructor <;>
      simp [slideIntervals, slideStations, shiftedIntervals, IntSimplex.conv, pairIntervals,
        fixedIntervals, ExtSimplex.affine, ExtSimplex.vertex, Real.smoothTransition.one_of_one_le,
        shiftVertices] <;> rfl
  · norm_num [slideWeight, capHeight, cubicHeight, ExtSimplex.vertex,
      Real.smoothTransition.one_of_one_le]
    ring

/-- The intervals of the mirrored corner at a face are those at the shifted face. -/
theorem selectedIntervals_shiftedIntervals {K : Fin 2 → SimplexCategory} (j : ℕ)
    (θ : K ⟶ CobordismLow.Local.pairIndex) (i : Fin (j + 2)) :
    selectedIntervals (pairIntervals 0) j (θ ≫ shiftVertices) i =
      selectedIntervals shiftedIntervals j θ i := by
  refine (IntSimplex.spatial_id _).symm.trans
    ((spatial_selectedIntervals_congr (f := id) (f' := id) (fun r ↦ ?_) j i).trans
      (IntSimplex.spatial_id _))
  rfl

/-- The birth corner is clear. -/
theorem isClear_birthCorner {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ CobordismLow.Local.pairCorner) :
    (cubicPath 1).IsClear (pairIntervals 0) f.unop :=
  isClear_birth f (CobordismLow.Local.pairOld_le.trans CobordismLow.Local.pairCell_le
    (CobordismLow.Local.pairCorner_le_old h))

end TangleGeneral.Values

end
