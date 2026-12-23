import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Quarters
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsEuler

/-!
# The Euler characteristic of the standard surface

Off the equator the surface of the rounded standard handlebody of genus `g` consists of two sheets
over the disc without `g` closed discs, and the equator has `g + 1` circles, each with a band of
Euler characteristic zero about it. So the surface has Euler characteristic `2 - 2g`.

## Main results

* `Canon.StandardSurface.hasEulerChar_surface`
-/

noncomputable section

open Set Metric
open scoped unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction TQFT

variable {g : ℕ}

/-- The radius of a boundary circle. -/
def radius (g : ℕ) : Option (Fin g) → ℝ
  | none => 3 * g + 2
  | some _ => 1

/-- The radii are positive. -/
theorem radius_pos (k : Option (Fin g)) : 0 < radius g k := by
  cases k <;> simp only [radius] <;> positivity

/-- The distance of a point of the plane from the centre of a boundary circle. -/
def centreDist (g : ℕ) (k : Option (Fin g)) (z : ℂ) : ℝ := ‖z - (centre g k : ℂ)‖

/-- A factor at a point of the plane. -/
def planeFactor (g : ℕ) (k : Option (Fin g)) (z : ℂ) : ℝ :=
  factor g k !₂[z.re, z.im, 0]

/-- A factor at a point of the plane is, up to sign, the square of the distance from the centre
less that of the radius. -/
theorem planeFactor_eq (k : Option (Fin g)) (z : ℂ) :
    planeFactor g k z = (if k = none then -1 else 1) * (centreDist g k z ^ 2 - radius g k ^ 2) := by
  cases k <;>
    simp [planeFactor, factor, centreDist, centre, radius, Complex.sq_norm,
        Complex.normSq_apply] <;>
    ring

/-- Factors at a point of space are those at its horizontal coordinates. -/
theorem factor_eq_planeFactor (k : Option (Fin g)) (q : Space) :
    factor g k q = planeFactor g k ⟨q 0, q 1⟩ := by
  cases k <;> simp [planeFactor, factor]

/-- Where a factor at a point of the plane is at most one half, the point is off its centre. -/
theorem centreDist_pos {k : Option (Fin g)} {z : ℂ} (h0 : 0 ≤ planeFactor g k z)
    (h : planeFactor g k z ≤ 1 / 2) : 0 < centreDist g k z := by
  rcases (norm_nonneg (z - (centre g k : ℂ))).eq_or_lt with he | he
  · have := planeFactor_eq k z
    rw [centreDist, ← he] at this
    cases k <;> simp [radius] at this <;> nlinarith [Nat.cast_nonneg (α := ℝ) g]
  · exact he

/-- The point on the ray from a centre at the share `s` of the way to its circle. -/
def towards (g : ℕ) (k : Option (Fin g)) (s : ℝ) (z : ℂ) : ℂ :=
  (centre g k : ℂ) + ((1 - s) + s * (radius g k / centreDist g k z)) • (z - (centre g k : ℂ))

/-- Its distance from the centre. -/
theorem centreDist_towards {k : Option (Fin g)} {z : ℂ} (hz : 0 < centreDist g k z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    centreDist g k (towards g k s z) = (1 - s) * centreDist g k z + s * radius g k := by
  have h : 0 ≤ (1 - s) + s * (radius g k / centreDist g k z) :=
    add_nonneg (by linarith [hs.2]) (mul_nonneg hs.1 (div_nonneg (radius_pos k).le hz.le))
  rw [centreDist, towards, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h,
    ← centreDist, add_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']

/-- Towards its circle a factor at most one half decreases to zero. -/
theorem planeFactor_towards {k : Option (Fin g)} {z : ℂ} (h0 : 0 ≤ planeFactor g k z)
    (h : planeFactor g k z ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    planeFactor g k (towards g k s z) ∈ Icc 0 (planeFactor g k z) := by
  have hd := centreDist_pos h0 h
  have hr := radius_pos k
  rw [planeFactor_eq] at h0
  rw [planeFactor_eq, planeFactor_eq, centreDist_towards hd hs]
  rcases eq_or_ne k none with rfl | hk
  · simp only [if_true, neg_one_mul, mem_Icc] at h0 ⊢
    have hle : centreDist g none z ≤ radius g none := by nlinarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hle hs.1,
      mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hs.2)]
  · simp only [if_neg hk, one_mul, mem_Icc] at h0 ⊢
    have hle : radius g k ≤ centreDist g k z := by nlinarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hle hs.1,
      mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hs.2)]

/-- The other factors stay at least one half near a circle. -/
theorem half_le_planeFactor {k l : Option (Fin g)} {z : ℂ} (hk : planeFactor g k z < 1 / 2)
    (hkl : k ≠ l) : 1 / 2 ≤ planeFactor g l z :=
  half_le_factor hk hkl

/-- The open planar region: the disc without `g` closed discs. -/
def openRegion (g : ℕ) : Set ℂ := {z | ∀ k, 0 < planeFactor g k z}

/-- The disc without the first `j` of the closed discs, left of the abscissa `3j + 3/2`. -/
def leftPart (g j : ℕ) : Set ℂ :=
  (ball 0 (3 * g + 2) ∩ {z | z.re < 3 * j + 3 / 2}) \
    ⋃ i < j, closedBall ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) 1

/-- The disc without the first `j` closed discs, left of the next, has Euler characteristic
`1 - j`. -/
theorem hasEulerChar_leftPart {j : ℕ} (hj : j ≤ g) : HasEulerChar ↥(leftPart g j) (1 - j) := by
  induction j with
  | zero =>
    have hC : Convex ℝ (ball (0 : ℂ) (3 * g + 2) ∩ {z : ℂ | z.re < 3 / 2}) :=
      (convex_ball _ _).inter (convex_halfSpace_re_lt _)
    have := hC.contractibleSpace ⟨0, by simp; positivity, by norm_num⟩
    simpa using (hasEulerChar_of_contractible (X := ↥(ball (0 : ℂ) (3 * g + 2) ∩
      {z : ℂ | z.re < 3 / 2}))).of_homeomorph (Homeomorph.setCongr (by simp [leftPart]))
  | succ j ih =>
    have hjg : (j : ℝ) + 1 ≤ g := by exact_mod_cast hj
    set c : ℂ := ((3 * ((j : ℕ) + 1) : ℝ) : ℂ) with hc
    set V : Set ℂ := (ball 0 (3 * g + 2) ∩ {z | 3 * (j : ℝ) + 5 / 4 < z.re} ∩
      {z | z.re < 3 * ((j + 1 : ℕ) : ℝ) + 3 / 2}) \ closedBall c 1 with hV
    have hre : ∀ z : ℂ, ∀ i : ℕ, z ∈ closedBall ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) 1 →
        |z.re - 3 * ((i : ℕ) + 1)| ≤ 1 := fun z i hz =>
      le_trans (by simpa using Complex.abs_re_le_norm (z - ((3 * ((i : ℕ) + 1) : ℝ) : ℂ)))
        (mem_closedBall_iff_norm.1 hz)
    have hUs : leftPart g j ⊆ leftPart g (j + 1) := fun z hz => by
      refine ⟨⟨hz.1.1, ?_⟩, ?_⟩
      · have : z.re < 3 * (j : ℝ) + 3 / 2 := hz.1.2
        show z.re < 3 * ((j + 1 : ℕ) : ℝ) + 3 / 2
        push_cast; linarith
      · simp only [mem_iUnion, not_exists]
        intro i hi hzi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact hz.2 (mem_iUnion₂.2 ⟨i, h, hzi⟩)
        · have := (abs_le.1 (hre z _ hzi)).1
          have : z.re < 3 * (i : ℝ) + 3 / 2 := hz.1.2
          linarith
    have hVs : V ⊆ leftPart g (j + 1) := fun z hz => by
      refine ⟨⟨hz.1.1.1, hz.1.2⟩, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro i hi hzi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        have := (abs_le.1 (hre z _ hzi)).2
        have : 3 * (j : ℝ) + 5 / 4 < z.re := hz.1.1.2
        linarith
      · exact hz.2 hzi
    have hball : closedBall c (3 / 2) ⊆ ball 0 (3 * g + 2) ∩ {z | 3 * (j : ℝ) + 5 / 4 < z.re} ∩
        {z | z.re < 3 * ((j + 1 : ℕ) : ℝ) + 3 / 2 + 1 / 4} := fun z hz => by
      have h1 := mem_closedBall_iff_norm.1 hz
      have h2 : |z.re - 3 * ((j : ℕ) + 1)| ≤ 3 / 2 :=
        le_trans (by simpa [hc] using Complex.abs_re_le_norm (z - c)) h1
      rw [abs_le] at h2
      have hcn : ‖c‖ = 3 * ((j : ℝ) + 1) := by
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, ?_⟩
      · calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
          _ < _ := by linarith
      · show 3 * (j : ℝ) + 5 / 4 < z.re
        linarith
      · show z.re < _
        push_cast; linarith
    have hVχ : HasEulerChar ↥V 0 := by
      have hmem : ∀ z, z ∈ sphere c (5 / 4) → z ∈ V := fun z hz => by
        have h1 := mem_sphere_iff_norm.1 hz
        have h2 : |z.re - 3 * ((j : ℕ) + 1)| ≤ 5 / 4 :=
          le_trans (by simpa [hc] using Complex.abs_re_le_norm (z - c)) h1.le
        rw [abs_le] at h2
        have hb := hball (show z ∈ closedBall c (3 / 2) from
          mem_closedBall_iff_norm.2 (by linarith))
        refine ⟨⟨hb.1, ?_⟩, fun h => by linarith [mem_closedBall_iff_norm.1 h]⟩
        show z.re < _
        push_cast; linarith
      refine hasEulerChar_radial (r := 5 / 4) (by norm_num) (fun h => h.2 (by simp))
        hmem fun z hz s => ?_
      have hz1 : 1 < ‖z - c‖ := lt_of_not_ge fun h => hz.2 (mem_closedBall_iff_norm.2 h)
      set w : ℂ := c + ((5 / 4 : ℝ) / ‖z - c‖) • (z - c) with hw
      have hwV : w ∈ V := hmem _ (mem_sphere_iff_norm.2 (by
        rw [hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ (by linarith : ‖z - c‖ ≠ 0)]))
      refine ⟨?_, fun h => ?_⟩
      · rw [show c + ((1 - (s : ℝ)) + s * (5 / 4 / ‖z - c‖)) • (z - c) =
          (1 - (s : ℝ)) • z + (s : ℝ) • w by rw [hw]; module]
        exact (((convex_ball _ _).inter (convex_halfSpace_re_gt _)).inter
          (convex_halfSpace_re_lt _)) hz.1 hwV.1 (by linarith [s.2.2]) s.2.1 (by ring)
      · have h := mem_closedBall_iff_norm.1 h
        have hnn : 0 ≤ (1 - (s : ℝ)) + s * (5 / 4 / ‖z - c‖) :=
          add_nonneg (by linarith [s.2.2]) (mul_nonneg s.2.1 (by positivity))
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, add_mul,
          mul_assoc, div_mul_cancel₀ _ (by linarith : ‖z - c‖ ≠ 0)] at h
        rcases s.2.1.eq_or_lt with h0 | h0
        · rw [← h0] at h; linarith
        · nlinarith [mul_le_mul_of_nonneg_left hz1.le (sub_nonneg.2 s.2.2)]
    have hI : HasEulerChar ↥(leftPart g j ∩ V) 1 := by
      have heq : leftPart g j ∩ V = ball (0 : ℂ) (3 * g + 2) ∩
          ({z | 3 * (j : ℝ) + 5 / 4 < z.re} ∩ {z | z.re < 3 * (j : ℝ) + 3 / 2}) := by
        refine Set.ext fun z => ⟨fun h => ⟨h.1.1.1, h.2.1.1.2, h.1.1.2⟩, fun h => ?_⟩
        have h1 : 3 * (j : ℝ) + 5 / 4 < z.re := h.2.1
        have h2 : z.re < 3 * (j : ℝ) + 3 / 2 := h.2.2
        refine ⟨⟨⟨h.1, h2⟩, ?_⟩, ⟨⟨h.1, h1⟩, ?_⟩, fun hzc => ?_⟩
        · simp only [mem_iUnion, not_exists]
          intro i hi hzi
          have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
          have := (abs_le.1 (hre z _ hzi)).2
          linarith
        · show z.re < 3 * ((j + 1 : ℕ) : ℝ) + 3 / 2
          push_cast; linarith
        · have := (abs_le.1 (hre z j hzc)).1
          linarith
      have := ((convex_ball (0 : ℂ) (3 * g + 2)).inter
        ((convex_halfSpace_re_gt (3 * (j : ℝ) + 5 / 4)).inter
          (convex_halfSpace_re_lt (3 * (j : ℝ) + 3 / 2)))).contractibleSpace
        ⟨((3 * (j : ℝ) + 11 / 8 : ℝ) : ℂ), by
          refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
          · show _ < Complex.re _; rw [Complex.ofReal_re]; linarith
          · show Complex.re _ < _; rw [Complex.ofReal_re]; linarith⟩
      exact hasEulerChar_of_contractible.of_homeomorph (Homeomorph.setCongr heq.symm)
    have hcl : ∀ n : ℕ, IsClosed (⋃ i < n, closedBall ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) 1) :=
      fun n => (Set.finite_Iio n).isClosed_biUnion fun i _ => isClosed_closedBall
    have h := HasEulerChar.of_cover (X := ↥(leftPart g (j + 1)))
      (U := Subtype.val ⁻¹' leftPart g j) (V := Subtype.val ⁻¹' V)
      (((isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)).sdiff
        (hcl j)).preimage continuous_subtype_val)
      ((((isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)).inter
        (isOpen_lt Complex.continuous_re continuous_const)).sdiff
          isClosed_closedBall).preimage continuous_subtype_val)
      (eq_univ_of_forall fun ⟨z, hz⟩ => by
        rcases lt_or_ge z.re (3 * (j : ℝ) + 3 / 2) with h | h
        · refine Or.inl ⟨⟨hz.1.1, h⟩, ?_⟩
          simp only [mem_iUnion, not_exists]
          exact fun i hi hzi => hz.2 (mem_iUnion₂.2 ⟨i, hi.trans (Nat.lt_succ_self j), hzi⟩)
        · exact Or.inr ⟨⟨⟨hz.1.1, show 3 * (j : ℝ) + 5 / 4 < z.re by linarith⟩, hz.1.2⟩,
            fun hzc => hz.2 (mem_iUnion₂.2 ⟨j, Nat.lt_succ_self j, hzc⟩)⟩)
      ((ih (by omega)).of_homeomorph (subsetHomeomorph hUs))
      (hVχ.of_homeomorph (subsetHomeomorph hVs))
      (hI.of_homeomorph (subsetHomeomorph (inter_subset_left.trans hUs)))
    convert h using 1
    push_cast; ring

/-- The disc without `g` closed discs has Euler characteristic `1 - g`. -/
theorem hasEulerChar_openRegion : HasEulerChar ↥(openRegion g) (1 - g) := by
  have hb : ∀ i : Fin g, ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) = (centre g (some i) : ℂ) := fun i => rfl
  have hmem : ∀ z : ℂ, z ∈ openRegion g ↔
      ‖z‖ < 3 * g + 2 ∧ ∀ i : Fin g, 1 < ‖z - ((3 * ((i : ℕ) + 1) : ℝ) : ℂ)‖ := fun z => by
    simp only [openRegion, mem_ofPred_eq, Option.forall, planeFactor_eq, hb]
    simp only [centreDist, centre, radius, if_true, reduceCtorEq, if_false, Complex.ofReal_zero,
      sub_zero, neg_one_mul, one_mul, neg_sub, sub_pos, one_pow]
    rw [sq_lt_sq₀ (norm_nonneg _) (by positivity)]
    exact and_congr_right' (forall_congr' fun i => one_lt_sq_iff₀ (norm_nonneg _))
  have hU : leftPart g g ⊆ openRegion g := fun z hz => (hmem z).2
    ⟨mem_ball_zero_iff.1 hz.1.1, fun i => lt_of_not_ge fun h =>
      hz.2 (mem_iUnion₂.2 ⟨i, i.2, mem_closedBall_iff_norm.2 h⟩)⟩
  set V : Set ℂ := ball 0 (3 * g + 2) ∩ {z | 3 * (g : ℝ) + 5 / 4 < z.re}
  have hV : V ⊆ openRegion g := fun z hz => (hmem z).2
    ⟨mem_ball_zero_iff.1 hz.1, fun i => by
      have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      have h2 : 3 * (g : ℝ) + 5 / 4 < z.re := hz.2
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.ofReal_re, lt_abs]
      left; linarith⟩
  have hpt : ∀ x : ℝ, 3 * (g : ℝ) + 5 / 4 < x → x < 3 * g + 2 → (x : ℂ) ∈ V := fun x h1 h2 =>
    ⟨mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) g])]
      exact h2), by show _ < Complex.re _; rw [Complex.ofReal_re]; exact h1⟩
  have := ((convex_ball (0 : ℂ) (3 * g + 2)).inter
    (convex_halfSpace_re_gt (3 * (g : ℝ) + 5 / 4))).contractibleSpace
    ⟨_, hpt (3 * g + 3 / 2) (by linarith) (by linarith)⟩
  have hI : HasEulerChar ↥(leftPart g g ∩ V) 1 := by
    have heq : leftPart g g ∩ V = V ∩ {z | z.re < 3 * (g : ℝ) + 3 / 2} := by
      refine Set.ext fun z => ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.2⟩, ?_⟩, h.1⟩⟩
      simp only [mem_iUnion, not_exists]
      intro i hi hzi
      have := ((hmem z).1 (hV h.1)).2 ⟨i, hi⟩
      linarith [mem_closedBall_iff_norm.1 hzi]
    have hx := hpt (3 * (g : ℝ) + 11 / 8) (by linarith) (by linarith)
    have := (((convex_ball (0 : ℂ) (3 * g + 2)).inter
      (convex_halfSpace_re_gt (3 * (g : ℝ) + 5 / 4))).inter
        (convex_halfSpace_re_lt (3 * (g : ℝ) + 3 / 2))).contractibleSpace
      ⟨_, hx, by show Complex.re _ < _; rw [Complex.ofReal_re]; linarith⟩
    exact hasEulerChar_of_contractible.of_homeomorph (Homeomorph.setCongr heq.symm)
  have h := HasEulerChar.of_cover (X := ↥(openRegion g)) (U := Subtype.val ⁻¹' leftPart g g)
    (V := Subtype.val ⁻¹' V)
    (((isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)).sdiff
      ((Set.finite_Iio g).isClosed_biUnion fun i _ => isClosed_closedBall)).preimage
        continuous_subtype_val)
    ((isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)).preimage
      continuous_subtype_val)
    (eq_univ_of_forall fun ⟨z, hz⟩ => by
      obtain ⟨h1, h2⟩ := (hmem z).1 hz
      rcases lt_or_ge z.re (3 * (g : ℝ) + 3 / 2) with h | h
      · refine Or.inl ⟨⟨mem_ball_zero_iff.2 h1, h⟩, ?_⟩
        simp only [mem_iUnion, not_exists]
        exact fun i hi hzi => by linarith [h2 ⟨i, hi⟩, mem_closedBall_iff_norm.1 hzi]
      · exact Or.inr ⟨mem_ball_zero_iff.2 h1, show 3 * (g : ℝ) + 5 / 4 < z.re by linarith⟩)
    ((hasEulerChar_leftPart le_rfl).of_homeomorph (subsetHomeomorph hU))
    ((hasEulerChar_of_contractible (X := ↥V)).of_homeomorph (subsetHomeomorph hV))
    (hI.of_homeomorph (subsetHomeomorph (inter_subset_left.trans hU)))
  convert h using 1
  ring

/-- Finitely many pairwise disjoint open sets of Euler characteristic zero have union of Euler
characteristic zero. -/
theorem hasEulerChar_biUnion_zero {X : Type} [TopologicalSpace X] {ι : Type*} (W : ι → Set X)
    (hW : ∀ i, IsOpen (W i)) (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (h : ∀ i, HasEulerChar ↥(W i) 0) (s : Finset ι) : HasEulerChar ↥(⋃ i ∈ s, W i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), W i) := ⟨fun x => by simpa using x.2⟩
    exact hasEulerChar_of_isEmpty
  | insert a t ha ih =>
    have h1 : W a ⊆ ⋃ i ∈ insert a t, W i := subset_biUnion_of_mem (Finset.mem_insert_self a t)
    have h2 : (⋃ i ∈ t, W i) ⊆ ⋃ i ∈ insert a t, W i :=
      biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi
    simpa using HasEulerChar.of_disjoint (X := ↥(⋃ i ∈ insert a t, W i))
      (U := Subtype.val ⁻¹' W a) (V := Subtype.val ⁻¹' ⋃ i ∈ t, W i)
      ((hW a).preimage continuous_subtype_val)
      ((isOpen_biUnion fun i _ => hW i).preimage continuous_subtype_val)
      (eq_univ_of_forall fun ⟨x, hx⟩ => by
        rw [Finset.set_biUnion_insert] at hx
        exact hx)
      (Disjoint.preimage _ (Set.disjoint_iUnion₂_right.2 fun i hi =>
        hd fun e => ha (e ▸ hi)))
      ((h a).of_homeomorph (subsetHomeomorph h1)) (ih.of_homeomorph (subsetHomeomorph h2))

/-- The horizontal coordinates of a point of the surface as a complex number. -/
def planeC (p : Surface g) : ℂ := ⟨incl p 0, incl p 1⟩

/-- The horizontal coordinates are continuous. -/
theorem continuous_planeC : Continuous (planeC (g := g)) :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_plane

/-- The point of the surface over a complex number, above or below. -/
def liftC (g : ℕ) (b : Bool) (z : ℂ) : Surface g := lift g b (z.re, z.im)

/-- The region of the plane under the surface, as complex numbers. -/
theorem inRegion_iff {z : ℂ} : InRegion g (z.re, z.im) ↔ ∀ k, 0 ≤ planeFactor g k z := Iff.rfl

/-- The horizontal coordinates of a lifted point. -/
theorem planeC_liftC (b : Bool) {z : ℂ} (hz : ∀ k, 0 ≤ planeFactor g k z) :
    planeC (liftC g b z) = z :=
  Complex.ext (by simp [planeC, liftC, incl_lift b (inRegion_iff.2 hz)])
    (by simp [planeC, liftC, incl_lift b (inRegion_iff.2 hz)])

/-- Lifting is continuous on the planar region. -/
theorem continuous_liftC {X : Type*} [TopologicalSpace X] (b : Bool) {f : X → ℂ}
    (hf : Continuous f) (h : ∀ x k, 0 ≤ planeFactor g k (f x)) :
    Continuous fun x => liftC g b (f x) :=
  continuous_lift b ((Complex.continuous_re.comp hf).prodMk (Complex.continuous_im.comp hf))
    fun x => inRegion_iff.2 (h x)

/-- The factors at a point of the surface are those at its horizontal coordinates. -/
theorem factor_incl_eq (p : Surface g) (k : Option (Fin g)) :
    factor g k (incl p) = planeFactor g k (planeC p) :=
  factor_eq_planeFactor k _

/-- The open sheet on one side. -/
def sheet (g : ℕ) (b : Bool) : Set (Surface g) := {p | 0 < sign b * incl p 2}

/-- Sheets are open. -/
theorem isOpen_sheet (b : Bool) : IsOpen (sheet g b) := by
  have := (isEmbedding_incl (f := regular g)).continuous
  exact isOpen_lt continuous_const (by fun_prop)

/-- A point over the open planar region lifts into the sheet. -/
theorem liftC_mem_sheet (b : Bool) {z : ℂ} (hz : z ∈ openRegion g) : liftC g b z ∈ sheet g b := by
  show 0 < sign b * incl (liftC g b z) 2
  rw [liftC, incl_lift b (inRegion_iff.2 fun k => (hz k).le)]
  simpa [← mul_assoc] using profile_pos_iff.2 fun k => hz k

/-- A point over a part of the open planar region lifts into the part of the sheet over it. -/
theorem liftC_mem (b : Bool) {P : Set ℂ} (hP : P ⊆ openRegion g) {z : ℂ} (hz : z ∈ P) :
    liftC g b z ∈ sheet g b ∩ planeC ⁻¹' P := by
  refine ⟨liftC_mem_sheet b (hP hz), ?_⟩
  rw [mem_preimage, planeC_liftC b fun k => (hP hz k).le]
  exact hz

/-- The part of a sheet over a part of the open planar region is homeomorphic to it. -/
def sheetHomeomorph (b : Bool) {P : Set ℂ} (hP : P ⊆ openRegion g) :
    ↥(sheet g b ∩ planeC ⁻¹' P) ≃ₜ P where
  toFun p := ⟨planeC p.1, p.2.2⟩
  invFun z := ⟨liftC g b z, liftC_mem b hP z.2⟩
  left_inv p := Subtype.ext (lift_plane p.2.1.le)
  right_inv z := Subtype.ext (planeC_liftC b fun k => (hP z.2 k).le)
  continuous_toFun := (continuous_planeC.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_liftC b continuous_subtype_val fun z k => (hP z.2 k).le).subtype_mk _

/-- The band about one circle of the equator. -/
def band (g : ℕ) (k : Option (Fin g)) : Set (Surface g) := {p | factor g k (incl p) < 1 / 2}

/-- Bands are open. -/
theorem isOpen_band (k : Option (Fin g)) : IsOpen (band g k) :=
  isOpen_lt ((contDiff_factor g k).continuous.comp (isEmbedding_incl (f := regular g)).continuous)
    continuous_const

/-- Bands about different circles are disjoint. -/
theorem disjoint_band {k l : Option (Fin g)} (h : k ≠ l) : Disjoint (band g k) (band g l) :=
  Set.disjoint_left.2 fun _ hk hl => absurd (half_le_factor hk h) (not_le.2 hl)

/-- On a sheet the factors are positive. -/
theorem planeC_mem_openRegion {b : Bool} {p : Surface g} (hp : p ∈ sheet g b) :
    planeC p ∈ openRegion g := fun k => by
  rw [← factor_incl_eq]
  refine lt_of_le_of_ne (factor_incl_nonneg p k) fun e => ?_
  have := (height_eq_zero_iff p).2 ⟨k, e.symm⟩
  simp [sheet, this] at hp

/-- The part of a band on one sheet has Euler characteristic zero. -/
theorem hasEulerChar_sheet_band (b : Bool) (k : Option (Fin g)) :
    HasEulerChar ↥(sheet g b ∩ band g k) 0 := by
  set P : Set ℂ := {z | 0 < planeFactor g k z ∧ planeFactor g k z < 1 / 2}
  have hP : P ⊆ openRegion g := fun z hz l => by
    rcases eq_or_ne k l with rfl | h
    · exact hz.1
    · linarith [half_le_planeFactor hz.2 h]
  have heq : sheet g b ∩ planeC ⁻¹' P = sheet g b ∩ band g k := by
    ext p
    simp only [mem_inter_iff, mem_preimage, and_congr_right_iff, P, band, mem_ofPred_eq,
      factor_incl_eq]
    exact fun hp => ⟨fun h => h.2, fun h => ⟨planeC_mem_openRegion hp k, h⟩⟩
  refine HasEulerChar.of_homeomorph ?_
    ((sheetHomeomorph b hP).symm.trans (Homeomorph.setCongr heq))
  -- the annulus shrinks radially to the middle circle
  set r : ℝ := √(radius g k ^ 2 + (if k = none then -1 else 1) / 4)
  have hr2 : r ^ 2 = radius g k ^ 2 + (if k = none then -1 else 1) / 4 := Real.sq_sqrt (by
    cases k <;> simp [radius] <;> nlinarith [Nat.cast_nonneg (α := ℝ) g])
  have hr : 0 < r := Real.sqrt_pos.2 (by
    cases k <;> simp [radius] <;> nlinarith [Nat.cast_nonneg (α := ℝ) g])
  have hiff : ∀ z, z ∈ P ↔ 0 < (if k = none then -1 else 1) * (centreDist g k z ^ 2 -
      radius g k ^ 2) ∧ (if k = none then -1 else 1) * (centreDist g k z ^ 2 -
      radius g k ^ 2) < 1 / 2 := fun z => by simp only [P, mem_ofPred_eq, planeFactor_eq]
  refine hasEulerChar_radial (a := (centre g k : ℂ)) hr ?_ ?_ fun z hz s => ?_
  · intro h
    have := centreDist_pos h.1.le h.2.le
    simp [centreDist] at this
  · intro z hz
    rw [hiff, centreDist, mem_sphere_iff_norm.1 hz, hr2]
    split_ifs <;> norm_num
  · have hd := centreDist_pos hz.1.le hz.2.le
    have hnn : 0 ≤ (1 - (s : ℝ)) + s * (r / centreDist g k z) :=
      add_nonneg (by linarith [s.2.2]) (mul_nonneg s.2.1 (div_nonneg hr.le hd.le))
    rw [hiff] at hz ⊢
    have e : centreDist g k ((centre g k : ℂ) + ((1 - (s : ℝ)) + s * (r / ‖z - (centre g k : ℂ)‖)) •
        (z - (centre g k : ℂ))) = (1 - (s : ℝ)) * centreDist g k z + s * r := by
      rw [centreDist, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← centreDist,
        abs_of_nonneg hnn, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
    rw [e]
    have h0 := s.2.1
    have h1 := sub_nonneg.2 s.2.2
    rcases le_total (centreDist g k z) r with hle | hle
    · split_ifs at hz hr2 ⊢ <;> constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left hle h0, mul_le_mul_of_nonneg_left hle h1,
          pow_le_pow_left₀ hd.le hle 2]
    · split_ifs at hz hr2 ⊢ <;> constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left hle h0, mul_le_mul_of_nonneg_left hle h1,
          pow_le_pow_left₀ hr.le hle 2]

/-- A band about a circle of the equator has Euler characteristic zero. -/
theorem hasEulerChar_band (k : Option (Fin g)) : HasEulerChar ↥(band g k) 0 := by
  classical
  have hle : ∀ p : band g k, planeFactor g k (planeC p.1) < 1 / 2 := fun p => by
    rw [← factor_incl_eq]; exact p.2
  have hge : ∀ p : Surface g, ∀ l, 0 ≤ planeFactor g l (planeC p) := fun p l => by
    rw [← factor_incl_eq]; exact factor_incl_nonneg p l
  let w : I × band g k → ℂ := fun q => towards g k q.1 (planeC q.2.1)
  have hd : ∀ p : band g k, 0 < centreDist g k (planeC p.1) := fun p =>
    centreDist_pos (hge p k) (hle p).le
  have hw1 : ∀ q, planeFactor g k (w q) ∈ Icc 0 (planeFactor g k (planeC q.2.1)) := fun q =>
    planeFactor_towards (hge _ k) (hle q.2).le q.1.2
  have hwr : ∀ q l, 0 ≤ planeFactor g l (w q) := fun q l => by
    rcases eq_or_ne k l with rfl | h
    · exact (hw1 q).1
    · linarith [half_le_planeFactor (lt_of_le_of_lt (hw1 q).2 (hle q.2)) h]
  have hwc : Continuous w := by
    have hc : Continuous fun q : I × band g k => planeC q.2.1 :=
      continuous_planeC.comp (continuous_subtype_val.comp continuous_snd)
    unfold w towards centreDist
    exact continuous_const.add (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
          (hc.sub continuous_const).norm fun q => (hd q.2).ne'))).smul (hc.sub continuous_const))
  -- on the equator the point does not move, so the two sheets fit
  let H : I × band g k → Surface g := fun q =>
    if 0 ≤ incl q.2.1 2 then liftC g true (w q) else liftC g false (w q)
  have hzero : ∀ q : I × band g k, incl q.2.1 2 = 0 → w q = planeC q.2.1 := fun q h => by
    obtain ⟨l, hl⟩ := (height_eq_zero_iff q.2.1).1 h
    obtain rfl : k = l := by
      by_contra hne
      have := half_le_planeFactor (hle q.2) hne
      rw [← factor_incl_eq, hl] at this
      linarith
    rw [factor_incl_eq, planeFactor_eq] at hl
    have : centreDist g k (planeC q.2.1) = radius g k := by
      refine (sq_eq_sq₀ (norm_nonneg _) (radius_pos k).le).1 ?_
      unfold centreDist at hl
      split_ifs at hl <;> linarith
    simp [w, towards, this, (radius_pos k).ne']
  have hH : Continuous H := by
    refine Continuous.if_le (continuous_liftC true hwc hwr) (continuous_liftC false hwc hwr)
      continuous_const ?_ fun q hq => ?_
    · have := (isEmbedding_incl (f := regular g)).continuous
      fun_prop
    · rw [hzero q hq.symm]
      exact (lift_plane (b := true) (p := q.2.1) (by simp [← hq])).trans
        (lift_plane (b := false) (p := q.2.1) (by simp [← hq])).symm
  have hHp : ∀ q, planeC (H q) = w q := fun q => by
    simp only [H]
    split_ifs <;> exact planeC_liftC _ (hwr q)
  have hHV : ∀ q, H q ∈ band g k := fun q => by
    show factor g k (incl (H q)) < 1 / 2
    rw [factor_incl_eq, hHp]
    exact lt_of_le_of_lt (hw1 q).2 (hle q.2)
  obtain ⟨e⟩ := exists_homotopyEquiv_of_shrink (A := {p : Surface g | factor g k (incl p) = 0})
    (U := band g k) (fun p (hp : factor g k (incl p) = 0) =>
      show factor g k (incl p) < 1 / 2 by rw [hp]; norm_num)
    ⟨fun q => ⟨H q, hHV q⟩, hH.subtype_mk _⟩
    (fun p => Subtype.ext (by
      show H (0, p) = p.1
      have hw0 : w (0, p) = planeC p.1 := by simp [w, towards]
      simp only [H, hw0]
      split_ifs with h
      · exact lift_plane (b := true) (by simpa [sign] using h)
      · exact lift_plane (b := false) (by simpa [sign] using (not_le.1 h).le)))
    (fun p => by
      show factor g k (incl (H (1, p))) = 0
      rw [factor_incl_eq, hHp]
      show planeFactor g k (towards g k 1 (planeC p.1)) = 0
      rw [planeFactor_eq, centreDist_towards (hd p) ⟨zero_le_one, le_rfl⟩]
      simp)
    (fun p hp => Subtype.ext (by
      show H (1, p) = p.1
      have h2 := (height_eq_zero_iff p.1).2 ⟨k, hp⟩
      simp only [H, if_pos h2.ge, hzero (1, p) h2]
      exact lift_plane (b := true) (by simp [h2])))
  refine HasEulerChar.of_homotopyEquiv ?_ e
  -- the equator over the circle
  have hfac : ∀ z : ℂ, z ∈ sphere (centre g k : ℂ) (radius g k) →
      ∀ l, 0 ≤ planeFactor g l z := fun z hz l => by
    have h0 : planeFactor g k z = 0 := by
      rw [planeFactor_eq, centreDist, mem_sphere_iff_norm.1 hz, sub_self, mul_zero]
    rcases eq_or_ne k l with rfl | h
    · exact h0.ge
    · linarith [half_le_planeFactor (k := k) (z := z) (by rw [h0]; norm_num) h]
  have hto : ∀ z : sphere (centre g k : ℂ) (radius g k),
      liftC g true z.1 ∈ {p : Surface g | factor g k (incl p) = 0} := fun z => by
    show factor g k (incl (liftC g true z.1)) = 0
    rw [factor_incl_eq, planeC_liftC true (hfac _ z.2), planeFactor_eq, centreDist,
      mem_sphere_iff_norm.1 z.2, sub_self, mul_zero]
  have hinv : ∀ p : {p : Surface g | factor g k (incl p) = 0},
      planeC p.1 ∈ sphere (centre g k : ℂ) (radius g k) := fun p => by
    have h : factor g k (incl p.1) = 0 := p.2
    rw [factor_incl_eq, planeFactor_eq] at h
    unfold centreDist at h
    refine mem_sphere_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) (radius_pos k).le).1 ?_)
    split_ifs at h <;> linarith
  exact (hasEulerChar_sphere (radius_pos k)).of_homeomorph
    { toFun := fun z => ⟨liftC g true z.1, hto z⟩
      invFun := fun p => ⟨planeC p.1, hinv p⟩
      left_inv := fun z => Subtype.ext (planeC_liftC true (hfac _ z.2))
      right_inv := fun p => Subtype.ext (lift_plane (b := true)
        (by simp [(height_eq_zero_iff p.1).2 ⟨k, p.2⟩]))
      continuous_toFun := (continuous_liftC true continuous_subtype_val
        fun z => hfac _ z.2).subtype_mk _
      continuous_invFun := (continuous_planeC.comp continuous_subtype_val).subtype_mk _ }

/-- The surface of genus `g` has Euler characteristic `2 - 2g`. -/
theorem hasEulerChar_surface (g : ℕ) : HasEulerChar (Surface g) (2 - 2 * (g : ℤ)) := by
  have hsd : Disjoint (sheet g true) (sheet g false) := Set.disjoint_left.2 fun p h h' => by
    simp [sheet, sign] at h h'; linarith
  have hsheet : ∀ b, HasEulerChar ↥(sheet g b) (1 - g) := fun b => by
    refine hasEulerChar_openRegion.of_homeomorph
      ((sheetHomeomorph b subset_rfl).symm.trans (Homeomorph.setCongr ?_))
    exact inter_eq_left.2 fun p hp => planeC_mem_openRegion hp
  set U := sheet g true ∪ sheet g false with hUdef
  set V := ⋃ k ∈ (Finset.univ : Finset (Option (Fin g))), band g k with hVdef
  have hU : HasEulerChar ↥U ((1 - g : ℤ) + (1 - g)) :=
    HasEulerChar.of_disjoint (X := ↥U) (U := Subtype.val ⁻¹' sheet g true)
      (V := Subtype.val ⁻¹' sheet g false) ((isOpen_sheet _).preimage continuous_subtype_val)
      ((isOpen_sheet _).preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2) (hsd.preimage _)
      ((hsheet true).of_homeomorph (subsetHomeomorph subset_union_left))
      ((hsheet false).of_homeomorph (subsetHomeomorph subset_union_right))
  have hV : HasEulerChar ↥V 0 :=
    hasEulerChar_biUnion_zero (band g) isOpen_band (fun _ _ h => disjoint_band h)
      hasEulerChar_band _
  have hI : HasEulerChar ↥(U ∩ V) 0 := by
    have heq : U ∩ V = ⋃ i ∈ (Finset.univ : Finset (Bool × Option (Fin g))),
        sheet g i.1 ∩ band g i.2 := by
      ext p
      simp [hUdef, hVdef]
      grind
    refine HasEulerChar.of_homeomorph ?_ (Homeomorph.setCongr heq.symm)
    refine hasEulerChar_biUnion_zero _ (fun i => (isOpen_sheet _).inter (isOpen_band _))
      (fun i j hij => ?_) (fun i => hasEulerChar_sheet_band _ _) _
    obtain ⟨b, k⟩ := i
    obtain ⟨b', k'⟩ := j
    rcases eq_or_ne k k' with rfl | h
    · have hb : b ≠ b' := fun e => hij (by rw [e])
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      cases b <;> cases b' <;> first | exact absurd rfl hb | exact hsd | exact hsd.symm
    · exact (disjoint_band h).mono inter_subset_right inter_subset_right
  have h := HasEulerChar.of_cover ((isOpen_sheet true).union (isOpen_sheet false))
    (isOpen_biUnion fun k _ => isOpen_band k)
    (eq_univ_of_forall fun p => by
      rcases lt_trichotomy (incl p 2) 0 with h | h | h
      · exact Or.inl (Or.inr (by simp [sheet, sign, h]))
      · obtain ⟨k, hk⟩ := (height_eq_zero_iff p).1 h
        exact Or.inr (mem_biUnion (Finset.mem_univ k)
          (show factor g k (incl p) < 1 / 2 by rw [hk]; norm_num))
      · exact Or.inl (Or.inl (by simp [sheet, sign, h])))
    hU hV hI
  convert h using 1
  ring

end Canon.StandardSurface

end
