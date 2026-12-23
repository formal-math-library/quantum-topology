import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.Zigzag

/-!
# Straightening the cap of a zigzag to a hemisphere

Over the corner the cubic cap slides to the parabola about zero, and then the bowl of the parabola
blends into the round sphere of radius one half while the windows move to those which split it.
Above the middle of the windows the middle of the bowl is negative and below it moves downwards,
so the blend stays in the lower half.

## Main definitions

* `TangleGeneral.Values.parabolaBowl`, `blendBowl`, `blendWindows`: the two stages.
* `TangleGeneral.Values.hemisphereBowl`, `hemisphereWindows`, `hemisphereCorner`: the lower
  hemisphere over the corner.

## Main results

* `TangleGeneral.Values.π₀_mk_hemisphereCorner`: **the hemisphere's corner is the birth's.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open CobordismLow.Local (pairCorner pairIndex)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The end values and monotone maps of a face in the two directions of the plane. -/
theorem planeIndex_map_val {K K' : Fin 2 → SimplexCategory} (θ : K' ⟶ K) :
    ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
      ((((planeIndex j).map θ i).toOrderHom 0 : ℕ) = ((θ r).toOrderHom 0 : ℕ) ∧
        (((planeIndex j).map θ i).toOrderHom (Fin.last _) : ℕ) =
          ((θ r).toOrderHom (Fin.last _) : ℕ)) ∧
        ∀ y, ∃ x, (((planeIndex j).map θ i).toOrderHom y : ℕ) = ((θ r).toOrderHom x : ℕ) := by
  intro j
  induction j with
  | zero =>
    intro i r h
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨⟨rfl, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩
  | succ j ih =>
    intro i r h
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega)

/-- The plane windows of a grid are those given. -/
theorem gridIntervals_plane {l : ℕ} {K : Fin 2 → SimplexCategory}
    (D : ∀ r, IntSimplex (K r).len l) :
    ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
      ∀ (n : Fin (((planeIndex j).obj K i).len + 1)) (n' : Fin ((K r).len + 1)), (n : ℕ) = n' →
        (gridIntervals D j i).a n = (D r).a n' ∧ (gridIntervals D j i).b n = (D r).b n' := by
  intro j
  induction j with
  | zero =>
    intro i r h n n' e
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    obtain rfl : n = n' := Fin.ext e
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro i r h n n' e
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) n n' e

/-- The windows of a grid before the plane are the first two standard ones. -/
theorem gridIntervals_before {l : ℕ} {K : Fin 2 → SimplexCategory}
    (D : ∀ r, IntSimplex (K r).len l) :
    ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ n s,
      (gridIntervals D j i).a n s = 4 * ((n : ℕ) : ℝ) - 3 ∧
        (gridIntervals D j i).b n s = 4 * ((n : ℕ) : ℝ) - 1 := by
  intro j
  induction j with
  | zero => exact fun _ h _ _ ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h n s
    induction i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i (by simpa using h) n s

variable {c m : ℕ}

/-- The end values and monotone maps of a face in the plane, in the dimensions of a half. -/
theorem halfIndex_map_val {K K' : Fin 2 → SimplexCategory} (θ : K' ⟶ K)
    (i : Fin (c + 1 + (m + 1))) (r : Fin 2) (h : (i : ℕ) = c + m + r) :
    ((((halfIndex c m).map θ i).toOrderHom 0 : ℕ) = ((θ r).toOrderHom 0 : ℕ) ∧
      (((halfIndex c m).map θ i).toOrderHom (Fin.last _) : ℕ) =
        ((θ r).toOrderHom (Fin.last _) : ℕ)) ∧
      ∀ y, ∃ x, (((halfIndex c m).map θ i).toOrderHom y : ℕ) = ((θ r).toOrderHom x : ℕ) := by
  cases m with
  | zero => exact planeIndex_map_val θ c i r h
  | succ m => exact planeIndex_map_val θ (c + 1 + m) i r (by omega)

/-- The windows of a grid in the plane are those given. -/
theorem gridWindows_plane {l : ℕ} {K : Fin 2 → SimplexCategory}
    (D : ∀ r, IntSimplex (K r).len l) (i : Fin (c + 1 + (m + 1))) (r : Fin 2)
    (h : (i : ℕ) = c + m + r) (n : Fin (((halfIndex c m).obj K i).len + 1))
    (n' : Fin ((K r).len + 1)) (e : (n : ℕ) = n') :
    (gridWindows c m D i).a n = (D r).a n' ∧ (gridWindows c m D i).b n = (D r).b n' := by
  cases m with
  | zero => exact gridIntervals_plane D c i r h n n' e
  | succ m => exact gridIntervals_plane D (c + 1 + m) i r (by omega) n n' e

/-- The windows of a grid before the plane are the first two standard ones. -/
theorem gridWindows_before {l : ℕ} {K : Fin 2 → SimplexCategory}
    (D : ∀ r, IntSimplex (K r).len l) (i : Fin (c + 1 + (m + 1))) (h : (i : ℕ) < c + m) (n) (s) :
    (gridWindows c m D i).a n s = 4 * ((n : ℕ) : ℝ) - 3 ∧
      (gridWindows c m D i).b n s = 4 * ((n : ℕ) : ℝ) - 1 := by
  cases m with
  | zero => exact gridIntervals_before D c i h n s
  | succ m => exact gridIntervals_before D (c + 1 + m) i (by omega) n s

/-- An affine function at a vertex. -/
theorem affine_vertex {l : ℕ} (c : Fin (l + 1) → ℝ) (v : Fin (l + 1)) :
    ExtSimplex.affine c (ExtSimplex.vertex v) = c v := by
  simp [ExtSimplex.affine, ExtSimplex.vertex, Pi.single_apply]

variable {l : ℕ}

/-- The smooth weight with given values at the vertices. -/
def blendWeight (w : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, x i * w i)

/-- It is smooth. -/
theorem contDiff_blendWeight (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (blendWeight w) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- It lies between zero and one. -/
theorem blendWeight_mem (w x : Fin (l + 1) → ℝ) : 0 ≤ blendWeight w x ∧ blendWeight w x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- At a vertex it is the transition of the value there. -/
theorem blendWeight_vertex (w : Fin (l + 1) → ℝ) (v : Fin (l + 1)) :
    blendWeight w (ExtSimplex.vertex v).1 = Real.smoothTransition (w v) :=
  congrArg Real.smoothTransition (affine_vertex w v)

variable {c m : ℕ}

/-! ### To the parabola -/

/-- The windows about the parabola. -/
def parabolaIntervals (l : ℕ) : ∀ r : Fin 2, IntSimplex (pairIndex r).len l := fun r ↦
  match r with
  | 0 => fixedIntervals (![-21, -23 / 10, -7 / 10, 14] : Fin 4 → ℝ)
      (![-16, -13 / 10, 3 / 10, 19] : Fin 4 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num)
      (Fin.monotone_iff_le_succ.2 fun i ↦ by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> norm_num) l
  | 1 => pairIntervals l 1

/-- The windows while the cap slides to zero. -/
def slideToZero (w : Fin (l + 1) → ℝ) (r : Fin 2) : IntSimplex (pairIndex r).len l :=
  IntSimplex.conv w (pairIntervals l r) (parabolaIntervals l r)

/-- The heights while the cap slides to zero and turns into the parabola. -/
def parabolaHeight (w : Fin (l + 1) → ℝ) (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  capHeight (blendWeight w q.2 / 2) (q.1 - (1 - blendWeight w q.2))

/-- They are smooth. -/
theorem contDiff_parabolaHeight (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (parabolaHeight w) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦ blendWeight w q.2 :=
    (contDiff_blendWeight w).comp contDiff_snd
  unfold parabolaHeight capHeight
  fun_prop

/-- The bowl of the sliding cap. -/
abbrev parabolaBowl (w : Fin (l + 1) → ℝ) : Bowl l :=
  graphBowl (parabolaHeight w) (contDiff_parabolaHeight w)

/-- Near zero a sliding cap lies below the middle of the windows. -/
theorem capHeight_slide_middle {u x : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hx : -7 / 10 ≤ x ∧ x ≤ 3 / 10) : capHeight (u / 2) x < -1 / 4 := by
  obtain ⟨hl, hr⟩ := hx
  unfold capHeight
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hr),
    mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.2 hr)) (sub_nonneg.2 hu.2)]

/-- Far to the right it lies above. -/
theorem capHeight_slide_far {u x : ℝ} (hu : u ≤ 1) (hx : 14 ≤ x) :
    1 / 4 < capHeight (u / 2) x := by
  unfold capHeight
  nlinarith [mul_nonneg (sub_nonneg.2 hu) (pow_nonneg (by linarith : (0 : ℝ) ≤ x) 3)]

/-- The sliding cap as a path is clear of the corner. -/
theorem isClear_parabolaPath (w : Fin (l + 1) → ℝ) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (h : labelledFace f ∈ pairCorner) :
    (graphPath (parabolaHeight w) (contDiff_parabolaHeight w)).IsClear (slideToZero w) f.unop := by
  obtain ⟨h₀, h₁, h₂⟩ := vertices_of_mem_pairCorner h
  refine ⟨fun τ s _ ht x hx ↦ ?_, fun τ s _ x hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨t₁, t₂⟩ := ht
    simp only [slideToZero, IntSimplex.conv, pairIntervals, parabolaIntervals, fixedIntervals,
      graphPath_point] at hx hc t₁ t₂
    rw [show Real.smoothTransition (ExtSimplex.affine w s) = blendWeight w s.1 from rfl]
      at hx hc t₁ t₂
    simp only [parabolaHeight] at hx hc t₁ t₂
    set u := blendWeight w s.1 with hu
    obtain ⟨-, hlast, -⟩ := time_bounds ((f.unop 1).toOrderHom (Fin.last _))
    obtain ⟨-, -, hfirst, -⟩ := time_bounds ((f.unop 1).toOrderHom 0)
    have hlast' := hlast (h₁ _)
    rcases (by decide : ∀ c : Fin 4, c ≠ 0 → c = 1 ∨ c = 2 ∨ c = 3) _ (h₀ x) with e | e | e <;>
      rw [e] at hx hc <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at hx hc
    · have := (capHeight_outer (v := u / 2) (x := τ - (1 - u)) ⟨by linarith, by linarith⟩).1
        (Or.inl ⟨by nlinarith, by nlinarith⟩)
      nlinarith
    · have hfirst' := hfirst (h₂ x e 0)
      have hmid := capHeight_slide_middle (u := u) (x := τ - (1 - u)) ⟨hw₀, hw₁⟩
        ⟨by nlinarith, by nlinarith⟩
      nlinarith
    · have hout := capHeight_slide_far (u := u) (x := τ - (1 - u)) hw₁ (by nlinarith)
      nlinarith
  · obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    set v := blendWeight w s.1 / 2 with hv
    set k := 1 - blendWeight w s.1 with hk
    have hd : HasDerivAt (fun z ↦ parabolaHeight w (z, s.1))
        ((1 - 2 * v) * (3 * (τ - k) ^ 2) + 6 * (τ - k)) τ := by
      have h1 := (hasDerivAt_id τ).sub_const k
      have := (((h1.pow 3).const_mul (1 - 2 * v)).add ((h1.pow 2).const_mul 3)).sub_const 2
      exact this.congr_deriv (by simp; ring)
    rw [velocity_graphPath hd]
    intro h0
    have := capHeight_of_deriv (v := v) ⟨by linarith, by linarith⟩ h0
    simp only [slideToZero, IntSimplex.conv, parabolaIntervals, pairIntervals, fixedIntervals,
      graphPath_point] at hx₁ hx₂
    change _ ≤ capHeight v (τ - k) at hx₁
    change capHeight v (τ - k) ≤ _ at hx₂
    rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) _ (h₁ x) with e | e <;>
      rw [e] at hx₁ hx₂ <;> norm_num at hx₁ hx₂ <;> rcases this with h' | h' <;> nlinarith

/-- Over the windows of the sliding cap the time is not too high. -/
theorem lt_parabolaHeight (w : Fin (l + 1) → ℝ) (τ : ℝ) (s : ExtSimplex l)
    (ha : (slideToZero w 0).a 0 s < τ) (hb : τ < (slideToZero w 0).b (Fin.last _) s) :
    (slideToZero w 1).b (Fin.last _) s < parabolaHeight w (τ, s.1) + 56250 := by
  obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
  change (1 - blendWeight w s.1) * (-20 : ℝ) + blendWeight w s.1 * (-21) < τ at ha
  change τ < (1 - blendWeight w s.1) * (20 : ℝ) + blendWeight w s.1 * 19 at hb
  change (1 - blendWeight w s.1) * (9 : ℝ) + blendWeight w s.1 * 9 <
    parabolaHeight w (τ, s.1) + 56250
  simp only [parabolaHeight, capHeight]
  have h4 : (21 : ℝ) + (τ - (1 - blendWeight w s.1)) ≥ 0 := by nlinarith
  have h5 : (0 : ℝ) ≤ 21 - (τ - (1 - blendWeight w s.1)) := by nlinarith
  generalize τ - (1 - blendWeight w s.1) = x at h4 h5
  have hx : x ^ 2 ≤ 441 := by nlinarith
  have h3 : abs (x ^ 3) ≤ 9261 := by
    rw [abs_pow]
    have hb : abs x ≤ 21 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (pow_le_pow_left₀ (abs_nonneg x) hb 3).trans_eq (by norm_num)
  have h6 : abs ((1 - 2 * (blendWeight w s.1 / 2)) * x ^ 3) ≤ 9261 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith, by linarith⟩)).trans h3
  nlinarith [abs_le.1 h6, sq_nonneg x]

/-- The sliding cap is clear of the corner. -/
theorem isClearAt_parabolaBowl (w : Fin (l + 1) → ℝ) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (h : labelledFace f ∈ pairCorner) :
    (parabolaBowl w).IsClearAt (gridWindows c m (slideToZero w)) f.unop :=
  isClearAt_graphBowl (isClear_parabolaPath w f h) (lt_parabolaHeight w)

/-! ### To the round sphere -/

/-- The middles of the windows which split the round sphere, two in each direction before the
plane. -/
def hemisphereMark (j i n : ℕ) : ℝ :=
  if i < j then 2 * n - 1 else if i = j then max (-1) (min ((n : ℝ) - 2) 1) else n - 1

/-- They increase. -/
theorem hemisphereMark_mono (j i : ℕ) {n n' : ℕ} (h : n ≤ n') :
    hemisphereMark j i n ≤ hemisphereMark j i n' := by
  unfold hemisphereMark
  split_ifs <;> gcongr

/-- **The windows of the corner of the lower hemisphere.** -/
def hemisphereWindows (c m l : ℕ) : CubeWindows c m pairIndex l := fun i ↦
  { a := fun n _ ↦ hemisphereMark (c + m) i n - 1 / 4
    b := fun n _ ↦ hemisphereMark (c + m) i n + 1 / 4
    smooth_a := fun _ ↦ ExtSimplex.isSmooth_const _
    smooth_b := fun _ ↦ ExtSimplex.isSmooth_const _
    lt := fun _ _ ↦ by linarith
    a_mono := fun _ _ h _ ↦ sub_le_sub_right (hemisphereMark_mono _ _ h) _
    b_mono := fun _ _ h _ ↦ add_le_add_left (hemisphereMark_mono _ _ h) _ }

/-- The windows while the parabola turns round. -/
def blendWindows (c m : ℕ) (w : Fin (l + 1) → ℝ) : CubeWindows c m pairIndex l := fun i ↦
  IntSimplex.conv w (gridWindows c m (parabolaIntervals l) i) (hemisphereWindows c m l i)

/-- **The parabola blended into the round sphere.** -/
def blendBowl (w : Fin (l + 1) → ℝ) : Bowl l where
  profile q := (1 - blendWeight w q.2) * (3 * q.1.1 ^ 2 - 2 - q.1.2) +
    blendWeight w q.2 * (4 * q.1.1 ^ 2 + 4 * q.1.2 ^ 2 - 1)
  gain x := (1 - blendWeight w x) * 100000 + blendWeight w x * 4
  contDiff_profile := by
    have h : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin (l + 1) → ℝ) ↦ blendWeight w q.2 :=
      (contDiff_blendWeight w).comp contDiff_snd
    fun_prop
  contDiff_gain := by
    have h := contDiff_blendWeight w
    fun_prop
  gain_pos s := by linarith [(blendWeight_mem w s.1).2]

/-- The slopes of the blend. -/
theorem slope_blendBowl (w : Fin (l + 1) → ℝ) (p : ℝ × ℝ) (x : Fin (l + 1) → ℝ) :
    (blendBowl w).slope (1, 0) p x = p.1 * ((1 - blendWeight w x) * 6 + blendWeight w x * 8) ∧
      (blendBowl w).slope (0, 1) p x = 8 * blendWeight w x * p.2 - (1 - blendWeight w x) := by
  have hW : HasFDerivAt (blendWeight w) (fderiv ℝ (blendWeight w) x) x :=
    ((contDiff_blendWeight w).differentiable (by simp) x).hasFDerivAt
  have hW' := HasFDerivAt.comp (g := blendWeight w) (p, x) hW
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (p := (p, x)))
  let a : (ℝ × ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
  let b : (ℝ × ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
  have ha := a.hasFDerivAt (x := (p, x))
  have hb := b.hasFDerivAt (x := (p, x))
  have h : HasFDerivAt (blendBowl w).profile _ (p, x) :=
    ((hW'.const_sub 1).mul ((((ha.pow 2).const_mul 3).sub_const 2).sub hb)).add
      (hW'.mul ((((ha.pow 2).const_mul 4).add ((hb.pow 2).const_mul 4)).sub_const 1))
  rw [Bowl.slope, Bowl.slope, h.fderiv]
  constructor <;> simp [a, b] <;> ring

/-- The plane windows of a stage of the blend. -/
theorem blendWindows_plane (w : Fin (l + 1) → ℝ) (i : Fin (c + 1 + (m + 1))) (r : Fin 2)
    (h : (i : ℕ) = c + m + r) (n : Fin (((halfIndex c m).obj pairIndex i).len + 1))
    (n' : Fin ((pairIndex r).len + 1)) (e : (n : ℕ) = n')
    (s : ExtSimplex l) :
    (blendWindows c m w i).a n s = (1 - blendWeight w s.1) * (parabolaIntervals l r).a n' s +
        blendWeight w s.1 * (hemisphereMark (c + m) i n' - 1 / 4) ∧
      (blendWindows c m w i).b n s = (1 - blendWeight w s.1) * (parabolaIntervals l r).b n' s +
        blendWeight w s.1 * (hemisphereMark (c + m) i n' + 1 / 4) := by
  obtain ⟨ea, eb⟩ := gridWindows_plane (parabolaIntervals l) i r h n n' e
  simp only [blendWindows, IntSimplex.conv, hemisphereWindows, ea, eb, e]
  exact ⟨rfl, rfl⟩

/-- The windows before the plane stay off the bowl. -/
theorem blendWindows_before (w : Fin (l + 1) → ℝ) (i : Fin (c + 1 + (m + 1)))
    (h : (i : ℕ) < c + m) (n) (s : ExtSimplex l) :
    (blendWindows c m w i).b n s ≤ -(3 / 4) ∨ 3 / 4 ≤ (blendWindows c m w i).a n s := by
  obtain ⟨ea, eb⟩ := gridWindows_before (parabolaIntervals l) i h n s
  obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
  simp only [blendWindows, IntSimplex.conv, hemisphereWindows, ea, eb, hemisphereMark, if_pos h]
  rw [show Real.smoothTransition (ExtSimplex.affine w s) = blendWeight w s.1 from rfl]
  rcases Nat.eq_zero_or_pos (n : ℕ) with hn | hn
  · left
    rw [hn]
    push_cast
    nlinarith
  · right
    have : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn
    nlinarith

/-- The windows of a stage of the blend along the first direction of the plane. -/
theorem blendWindows_space (w : Fin (l + 1) → ℝ)
    (n : Fin (((halfIndex c m).obj pairIndex (spaceAxis c m)).len + 1)) (n' : Fin 4)
    (e : (n : ℕ) = n') (s : ExtSimplex l) :
    (blendWindows c m w (spaceAxis c m)).a n s =
        (1 - blendWeight w s.1) * (![-21, -23 / 10, -7 / 10, 14] : Fin 4 → ℝ) n' +
          blendWeight w s.1 * (![-5 / 4, -5 / 4, -1 / 4, 3 / 4] : Fin 4 → ℝ) n' ∧
      (blendWindows c m w (spaceAxis c m)).b n s =
        (1 - blendWeight w s.1) * (![-16, -13 / 10, 3 / 10, 19] : Fin 4 → ℝ) n' +
          blendWeight w s.1 * (![-3 / 4, -3 / 4, 1 / 4, 5 / 4] : Fin 4 → ℝ) n' := by
  obtain ⟨ea, eb⟩ := blendWindows_plane (c := c) (m := m) w (spaceAxis c m) 0
    (by simp [sphereAxis]) n n' e s
  have hm : hemisphereMark (c + m) (spaceAxis c m : ℕ) n' =
      max (-1) (min (((n' : ℕ) : ℝ) - 2) 1) := by
    rw [hemisphereMark, if_neg (by simp [sphereAxis]), if_pos (by simp [sphereAxis])]
  rw [hm] at ea eb
  refine ⟨ea.trans ?_, eb.trans ?_⟩ <;> fin_cases n' <;>
    norm_num [parabolaIntervals, fixedIntervals]

/-- The windows of a stage of the blend along the second. -/
theorem blendWindows_time (w : Fin (l + 1) → ℝ)
    (n : Fin (((halfIndex c m).obj pairIndex (timeAxis c m)).len + 1)) (n' : Fin 3)
    (e : (n : ℕ) = n') (s : ExtSimplex l) :
    (blendWindows c m w (timeAxis c m)).a n s =
        (1 - blendWeight w s.1) * (![-9, -1 / 4, 8] : Fin 3 → ℝ) n' +
          blendWeight w s.1 * (![-5 / 4, -1 / 4, 3 / 4] : Fin 3 → ℝ) n' ∧
      (blendWindows c m w (timeAxis c m)).b n s =
        (1 - blendWeight w s.1) * (![-8, 1 / 4, 9] : Fin 3 → ℝ) n' +
          blendWeight w s.1 * (![-3 / 4, 1 / 4, 5 / 4] : Fin 3 → ℝ) n' := by
  obtain ⟨ea, eb⟩ := blendWindows_plane (c := c) (m := m) w (timeAxis c m) 1
    (by simp [sphereAxis]; omega) n n' e s
  have hm : hemisphereMark (c + m) (timeAxis c m : ℕ) n' = ((n' : ℕ) : ℝ) - 1 := by
    rw [hemisphereMark, if_neg (by simp [sphereAxis]), if_neg (by simp [sphereAxis])]
  rw [hm] at ea eb
  refine ⟨ea.trans ?_, eb.trans ?_⟩ <;> fin_cases n' <;>
    norm_num [parabolaIntervals, pairIntervals, fixedIntervals]

/-- Far from the middle the blend is positive. -/
theorem blend_pos {u τ t : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (hτ : 13 / 10 - 11 / 20 * u ≤ abs τ)
    (ht : t ≤ 1 / 4) : 0 < (1 - u) * (3 * τ ^ 2 - 2 - t) + u * (4 * τ ^ 2 + 4 * t ^ 2 - 1) := by
  have h2 : 8 / 5 - 11 / 10 * u ≤ τ ^ 2 := by
    nlinarith [sq_abs τ, sq_nonneg (abs τ - 1)]
  linarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 3 + u),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.2 h₁), mul_nonneg h₀ (sq_nonneg t),
    mul_nonneg h₀ (sub_nonneg.2 h₁)]

/-- Near the middle it is negative. -/
theorem blend_neg {u τ t : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (hτ : abs τ ≤ 7 / 10 - 9 / 20 * u)
    (ht : -1 / 4 ≤ t ∧ t ≤ 1 / 4) :
    (1 - u) * (3 * τ ^ 2 - 2 - t) + u * (4 * τ ^ 2 + 4 * t ^ 2 - 1) < 0 := by
  have h2 : τ ^ 2 ≤ 49 / 100 - 171 / 400 * u := by
    nlinarith [sq_abs τ, abs_nonneg τ, mul_nonneg h₀ (sub_nonneg.2 h₁)]
  have h3 : t ^ 2 ≤ 1 / 16 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 3 + u),
    mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.2 h₁), mul_le_mul_of_nonneg_left h3 h₀,
    mul_nonneg h₀ h₀]

/-- Over the corner the second coordinate stays below the upper windows, and where it leaves out
the lower one, above it. -/
theorem blend_span (w : Fin (l + 1) → ℝ) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (h : labelledFace f ∈ pairCorner) {p : ℝ × ℝ} {s : ExtSimplex l}
    (hp : Bowl.InSpan ((blendWindows c m w).face f.unop) p s) :
    p.2 < 1 / 4 ∧ ((∀ y, (f.unop 1).toOrderHom y ≠ (0 : Fin 3)) → -1 / 4 < p.2) := by
  obtain ⟨-, h₁, -⟩ := vertices_of_mem_pairCorner h
  obtain ⟨⟨at₀, at₁⟩, -⟩ :=
    halfIndex_map_val (c := c) (m := m) f.unop (timeAxis c m) 1 (by simp [sphereAxis]; omega)
  obtain ⟨-, a₂, b₂⟩ := hp
  obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
  have g₁ := (blendWindows_time w _ _ at₀ s).1.symm.trans_lt a₂
  have g₂ := b₂.trans_eq (blendWindows_time w _ _ at₁ s).2
  refine ⟨?_, fun hy ↦ ?_⟩
  · rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) _ (h₁ (Fin.last _)) with e | e <;>
      rw [e] at g₂ <;> norm_num at g₂ <;> linarith
  · rw [(by decide : ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1) _ (hy 0) (h₁ 0)] at g₁
    norm_num at g₁
    linarith

/-- Where the middle of a blend is over a time window of the corner, the blend is not zero. -/
theorem blend_middle_ne {u τ t : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hτ : τ = 0)
    (ht : t ≤ (1 - u) * -8 + u * (-3 / 4) ∨ -1 / 4 ≤ t ∧ t ≤ 1 / 4) :
    (1 - u) * (3 * τ ^ 2 - 2 - t) + u * (4 * τ ^ 2 + 4 * t ^ 2 - 1) ≠ 0 := by
  subst hτ
  obtain ⟨h₀, h₁⟩ := hu
  rcases ht with ht | ⟨hl, hr⟩
  · refine ne_of_gt ?_
    have h4 : 9 / 16 ≤ t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 h₀, mul_le_mul_of_nonneg_left ht (sub_nonneg.2 h₁),
      sq_nonneg (u - 24 / 29)]
  · refine ne_of_lt ?_
    have h4 : t ^ 2 ≤ 1 / 16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h4 h₀, mul_le_mul_of_nonneg_left hl (sub_nonneg.2 h₁)]

/-- The horizontal points of a blend point down. -/
theorem blend_southern {u τ t : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hτ : τ = 0) (ht : t < 1 / 4)
    (e : (1 - u) * (3 * τ ^ 2 - 2 - t) + u * (4 * τ ^ 2 + 4 * t ^ 2 - 1) = 0) :
    8 * u * t - (1 - u) < 0 := by
  subst hτ
  norm_num at e
  obtain ⟨h₀, h₁⟩ := hu
  rcases le_or_gt t 0 with h | h
  · rcases h₁.eq_or_lt with rfl | hlt
    · rcases h.eq_or_lt with hz | hz
      · rw [hz] at e
        norm_num at e
      · linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos h₀ h]
  · have h4 : t ^ 2 ≤ 1 / 16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h4 h₀, mul_nonneg (sub_nonneg.2 h₁) h.le]

/-- **The blend is clear of the corner.** -/
theorem isClearAt_blendBowl (w : Fin (l + 1) → ℝ) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (h : labelledFace f ∈ pairCorner) :
    (blendBowl w).IsClearAt (blendWindows c m w) f.unop := by
  obtain ⟨h₀, h₁, h₂⟩ := vertices_of_mem_pairCorner h
  obtain ⟨-, asx⟩ :=
    halfIndex_map_val (c := c) (m := m) f.unop (spaceAxis c m) 0 (by simp [sphereAxis])
  obtain ⟨-, atx⟩ :=
    halfIndex_map_val (c := c) (m := m) f.unop (timeAxis c m) 1 (by simp [sphereAxis]; omega)
  have hb := fun p s ↦ blend_span (c := c) (m := m) w f h (p := p) (s := s)
  refine ⟨fun i hi n s ↦ ?_, fun k n s ↦ blendWindows_before w _ (by simp [sphereAxis]) _ s,
    fun p s hp ↦ ?_, fun p s hp x hx₁ hx₂ ↦ ?_, fun p s hp x hx₁ hx₂ e₀ ↦ ?_,
    fun p s hp e₀ e₁ ↦ ?_⟩
  · rintro ⟨g₁, g₂⟩
    rcases blendWindows_before (c := c) (m := m) w i (by omega)
      (((halfIndex c m).map f.unop i).toOrderHom n) s with g | g
    · change (0 : ℝ) ≤ (blendWindows c m w i).b _ s at g₂
      linarith
    · change (blendWindows c m w i).a _ s ≤ 0 at g₁
      linarith
  · have hb₂ := (hb p s hp).1
    obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    simp only [blendBowl]
    linarith [mul_le_mul_of_nonneg_left hb₂.le (sub_nonneg.2 hw₁),
      mul_nonneg (sub_nonneg.2 hw₁) (sq_nonneg p.1), mul_nonneg hw₀ (sq_nonneg p.1),
      mul_nonneg hw₀ (sq_nonneg p.2)]
  · obtain ⟨b₂, hlow⟩ := hb p s hp
    obtain ⟨x', ex⟩ := asx x
    have g₁ := (blendWindows_space w _ _ ex s).1.symm.trans_le hx₁
    have g₂ := hx₂.trans_eq (blendWindows_space w _ _ ex s).2
    obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    rcases (by decide : ∀ c : Fin 4, c ≠ 0 → c = 1 ∨ c = 2 ∨ c = 3) _ (h₀ x') with e | e | e <;>
      rw [e] at g₁ g₂ <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at g₁ g₂
    · exact (blend_pos hw₀ hw₁ (le_abs.2 (Or.inr (by linarith))) b₂.le).ne'
    · exact (blend_neg hw₀ hw₁ (abs_le.2 ⟨by linarith, by linarith⟩)
        ⟨(hlow (h₂ x' e)).le, b₂.le⟩).ne
    · exact (blend_pos hw₀ hw₁ (le_abs.2 (Or.inl (by linarith))) b₂.le).ne'
  · rw [(slope_blendBowl w p s.1).1]
    obtain ⟨y, ey⟩ := atx x
    have g₁ := (blendWindows_time w _ _ ey s).1.symm.trans_le hx₁
    have g₂ := hx₂.trans_eq (blendWindows_time w _ _ ey s).2
    obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    have hk : 0 < (1 - blendWeight w s.1) * 6 + blendWeight w s.1 * 8 := by linarith
    intro h0
    have hτ := (mul_eq_zero.1 h0).resolve_right hk.ne'
    refine blend_middle_ne ⟨hw₀, hw₁⟩ hτ ?_ e₀
    rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) _ (h₁ y) with e | e <;>
      rw [e] at g₁ g₂ <;> norm_num at g₁ g₂
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · have b₂ := (hb p s hp).1
    obtain ⟨hw₀, hw₁⟩ := blendWeight_mem w s.1
    rw [(slope_blendBowl w p s.1).1] at e₁
    rw [(slope_blendBowl w p s.1).2]
    have hk : 0 < (1 - blendWeight w s.1) * 6 + blendWeight w s.1 * 8 := by linarith
    exact blend_southern ⟨hw₀, hw₁⟩ ((mul_eq_zero.1 e₁).resolve_right hk.ne') b₂ e₀

/-! ### The hemisphere over the corner -/

variable (c m)

/-- The bowl of the round sphere of radius one half. -/
abbrev hemisphereBowl : Bowl 0 :=
  blendBowl fun _ ↦ 1

/-- The corner of the lower hemisphere. -/
def hemisphereCorner : (shape pairCorner).toDiagram ⟶ halfPlane c m :=
  Bowl.member hemisphereBowl (blendWindows c m fun _ ↦ 1) (shape pairCorner).ι
    fun x ↦ isClearAt_blendBowl _ x.1 x.2

variable {c m}

/-- The weight of a constant at a vertex. -/
theorem smoothTransition_affine_vertex {l : ℕ} (w : Fin (l + 1) → ℝ) (v : Fin (l + 1)) :
    Real.smoothTransition (ExtSimplex.affine w (ExtSimplex.vertex v)) =
      Real.smoothTransition (w v) :=
  congrArg _ (affine_vertex w v)

/-- The corner of the birth lies in the component of that of the parabola about zero. -/
theorem π₀_mk_parabolaCorner :
    SSet.π₀.mk (regionCorner (mapSpace.ofHom (halfBirth c m))) =
      SSet.π₀.mk (mapSpace.ofHom (Bowl.member (blendBowl fun _ ↦ 0) (blendWindows c m fun _ ↦ 0)
        (shape pairCorner).ι fun x ↦ isClearAt_blendBowl _ x.1 x.2)) := by
  rw [regionCorner_halfBirth]
  refine Bowl.π₀_mk_member (B₁ := parabolaBowl ![0, 1])
    (J := gridWindows c m (slideToZero ![0, 1])) ?_ ?_ ?_ ?_ ?_ ?_ (shape pairCorner).ι
    (fun x ↦ isClearAt_parabolaBowl _ x.1 x.2)
    (fun x ↦ isClearAt_cubicBowl (Or.inl rfl) (isClear_birthCorner x.1 x.2))
    (fun x ↦ isClearAt_blendBowl _ x.1 x.2)
  · refine gridWindows_vertex (fun r x ↦ ?_)
    simp only [slideToZero, IntSimplex.conv, smoothTransition_affine_vertex, Matrix.cons_val_zero]
    fin_cases r <;> simp [pairIntervals, fixedIntervals]
  · intro i x
    simp only [blendWindows, IntSimplex.conv, smoothTransition_affine_vertex]
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    refine gridWindows_vertex (fun r x ↦ ?_) i x
    simp only [slideToZero, IntSimplex.conv, smoothTransition_affine_vertex, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fin_cases r <;> simp [pairIntervals, parabolaIntervals, fixedIntervals]
  · intro p
    simp [graphBowl, parabolaHeight, capHeight, cubicHeight, blendWeight_vertex]
    ring
  · intro p
    simp [graphBowl, blendBowl, parabolaHeight, capHeight, blendWeight_vertex]
  · rfl
  · simp [graphBowl, blendBowl, blendWeight_vertex]

/-- **The corner of the hemisphere lies in the component of that of the birth.** -/
theorem π₀_mk_hemisphereCorner :
    SSet.π₀.mk (mapSpace.ofHom (hemisphereCorner c m)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (halfBirth c m))) := by
  refine Eq.symm (π₀_mk_parabolaCorner.trans (Bowl.π₀_mk_member (B₁ := blendBowl ![0, 1])
    (J := blendWindows c m ![0, 1]) ?_ ?_ ?_ ?_ ?_ ?_ (shape pairCorner).ι
    (fun x ↦ isClearAt_blendBowl _ x.1 x.2) _ fun x ↦ isClearAt_blendBowl _ x.1 x.2))
  · intro i x
    simp only [blendWindows, IntSimplex.conv, smoothTransition_affine_vertex,
      Matrix.cons_val_zero]
    exact ⟨congrArg (fun z ↦ _ * z + _) (gridWindows_vertex (D := parabolaIntervals 1)
        (D₀ := parabolaIntervals 0) (v := 0) (w := 0)
        (fun r x ↦ by fin_cases r <;> exact ⟨rfl, rfl⟩) i x).1,
      congrArg (fun z ↦ _ * z + _) (gridWindows_vertex (D := parabolaIntervals 1)
        (D₀ := parabolaIntervals 0) (v := 0) (w := 0)
        (fun r x ↦ by fin_cases r <;> exact ⟨rfl, rfl⟩) i x).2⟩
  · intro i x
    simp only [blendWindows, IntSimplex.conv, smoothTransition_affine_vertex,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨congrArg (fun z ↦ _ * z + _) (gridWindows_vertex (D := parabolaIntervals 1)
        (D₀ := parabolaIntervals 0) (v := 1) (w := 0)
        (fun r x ↦ by fin_cases r <;> exact ⟨rfl, rfl⟩) i x).1,
      congrArg (fun z ↦ _ * z + _) (gridWindows_vertex (D := parabolaIntervals 1)
        (D₀ := parabolaIntervals 0) (v := 1) (w := 0)
        (fun r x ↦ by fin_cases r <;> exact ⟨rfl, rfl⟩) i x).2⟩
  all_goals try intro p
  all_goals simp [blendBowl, blendWeight_vertex, -Real.smoothTransition.zero,
    -Real.smoothTransition.one]

end TangleGeneral.Values

end
