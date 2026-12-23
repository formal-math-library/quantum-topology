/-
The closed disc with a marked point on its boundary and a marked point at its centre, as a folded
ideal triangle.
-/
import Canon.Surface.IdealTriangulation.Witnesses.Disc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The disc with a marked point on its boundary and one at its centre is a folded triangle

Mark the point `(-1, 0)` of the boundary circle of the closed unit disc `Manifold.ClosedBall 2`
and its centre.  The complement of the two marked points is one ideal triangle two of whose sides
are glued to each other: the sides `1` and `2` both lie along the radius from the marked point of
the circle to the centre, and the side `0` is the boundary circle, an edge whose two ends are at
the same marked point.

A point of the closed triangle with barycentric coordinates `(x₀, x₁, x₂)` goes to the point of
the plane with polar coordinates `r = x₀ + x₁` and `θ = π (2 x₁ / (x₀ + x₁) - 1)`: the vertex `2`
goes to the centre, the side `0` winds once around the circle, counterclockwise from the angle
`-π` to the angle `π`, and the vertices `0` and `1` go to the marked point `(-1, 0)`.

## Main definitions and statements

* `Surface.FoldedDisc.marks`, `Surface.FoldedDisc.opens`: the two marked points and their
  complement, as an open subset of the disc.
* `Surface.FoldedDisc.triangulation`: the ideal triangulation of `opens` by one folded triangle,
  with sides `Surface.FoldedDisc.side`.
* `Surface.FoldedDisc.planeFace`, `contMDiffOn_planeFace`,
  `exists_basis_mfderivWithin_planeFace`: the face read in the plane is smooth up to its sides,
  and its differential sends the standard basis of the plane to a positive basis for the
  standard orientation of the disc (the Jacobian determinant is `2 π`).  These are the clauses of
  `Surface.IdealTriangulation.IsSmooth` for the orientation
  `(Manifold.ClosedBall.orientation 2).restrictOpens opens`.
-/

open scoped Manifold ContDiff Topology
open Manifold Module Set

noncomputable section

namespace Surface.FoldedDisc

open Real

/-- The angle of the image of a point of the triangle: it grows from `-π` on the side `2` to `π`
on the side `1`. -/
def ang (x : Fin 3 → ℝ) : ℝ :=
  π * (2 * (x 1 / (x 0 + x 1)) - 1)

/-- The first coordinate of the image of a point of the triangle. -/
def foldX (x : Fin 3 → ℝ) : ℝ :=
  (x 0 + x 1) * cos (ang x)

/-- The second coordinate of the image of a point of the triangle. -/
def foldY (x : Fin 3 → ℝ) : ℝ :=
  (x 0 + x 1) * sin (ang x)

/-- The barycentric coordinates of a point of the closed triangle have sum `1`. -/
theorem sum_three {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 := by
  have h := hx.2
  rwa [Fin.sum_univ_three] at h

/-- The image of a point of the triangle lies at the distance `x 0 + x 1` from the centre. -/
theorem foldX_sq_add_foldY_sq (x : Fin 3 → ℝ) : foldX x ^ 2 + foldY x ^ 2 = (x 0 + x 1) ^ 2 := by
  unfold foldX foldY
  nlinarith [cos_sq_add_sin_sq (ang x)]

/-- The image of a point of the closed triangle lies in the closed unit disc. -/
theorem sq_add_sq_le {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    foldX x ^ 2 + foldY x ^ 2 ≤ 1 := by
  rw [foldX_sq_add_foldY_sq]
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := sum_three hx
  nlinarith

/-- The angle of a point of the closed triangle lies between `-π` and `π`. -/
theorem ang_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : ang x ∈ Icc (-π) π := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have hs0 : 0 ≤ x 1 / (x 0 + x 1) := div_nonneg h1 (add_nonneg h0 h1)
  have hs1 : x 1 / (x 0 + x 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (add_nonneg h0 h1)
  have hπ := pi_pos
  unfold ang
  constructor <;> nlinarith

/-- The product of a continuous function `r` and a function `g` bounded by `1`, continuous
wherever `r` does not vanish, is continuous. -/
theorem continuous_mul_of_bounded {X : Type*} [TopologicalSpace X] {r g : X → ℝ}
    (hr : Continuous r) (hg : ∀ x, r x ≠ 0 → ContinuousAt g x) (hb : ∀ x, |g x| ≤ 1) :
    Continuous fun x => r x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : r x = 0
  · have h0 : (fun x => r x * g x) x = 0 := by
      change r x * g x = 0
      rw [h, zero_mul]
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (a := fun y => |r y|) (fun y => ?_) ?_
    · rw [norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb y)
    · have h1 : Filter.Tendsto (fun y => |r y|) (𝓝 x) (𝓝 |r x|) :=
        (continuous_abs.comp hr).continuousAt
      rwa [h, abs_zero] at h1
  · exact hr.continuousAt.mul (hg x h)

/-- The angle is continuous at the points of the closed triangle other than the vertex `2`. -/
theorem continuousAt_ang {x : stdSimplex ℝ (Fin 3)} (h : x.1 0 + x.1 1 ≠ 0) :
    ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => ang y.1) x := by
  have hc : ∀ i : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  unfold ang
  exact continuousAt_const.mul ((continuousAt_const.mul
    ((hc 1).continuousAt.div ((hc 0).add (hc 1)).continuousAt h)).sub continuousAt_const)

/-! ### The fibres of the map -/

/-- At the vertex `0` the angle is `-π`. -/
theorem ang_of_one_eq_zero {x : Fin 3 → ℝ} (h : x 1 = 0) : ang x = -π := by
  unfold ang
  rw [h, zero_div]
  ring

/-- On the side `1`, away from the vertex `2`, the angle is `π`. -/
theorem ang_of_zero_eq_zero {x : Fin 3 → ℝ} (h : x 0 = 0) (h1 : x 1 ≠ 0) : ang x = π := by
  unfold ang
  rw [h, zero_add, div_self h1]
  ring

/-- The points of the side `1` and of the side `2` that are glued have the same image. -/
theorem fold_eq_of_glued {x y : Fin 3 → ℝ} (hx0 : x 0 = 0) (hy1 : y 1 = 0) (hy0 : y 0 = x 1)
    (h1 : x 1 ≠ 0) : foldX x = foldX y ∧ foldY x = foldY y := by
  unfold foldX foldY
  rw [ang_of_zero_eq_zero hx0 h1, ang_of_one_eq_zero hy1, hx0, hy1, hy0]
  simp

/-- Two points of the ideal triangle have the same image in the disc exactly when they are
equal, or lie on the sides `1` and `2` at the same distance from the vertex `2`. -/
theorem fold_eq_iff {x y : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (hy : y ∈ idealTriangle) :
    foldX x = foldX y ∧ foldY x = foldY y ↔
      x = y ∨ (x 0 = 0 ∧ y 1 = 0 ∧ y 2 = x 2 ∧ y 0 = x 1) ∨
        (x 1 = 0 ∧ y 0 = 0 ∧ y 1 = x 0 ∧ y 2 = x 2) := by
  have hsx := sum_three hx.1
  have hsy := sum_three hy.1
  have hx0 := hx.1.1 0
  have hx1 := hx.1.1 1
  have hx2 := hx.1.1 2
  have hy0 := hy.1.1 0
  have hy1 := hy.1.1 1
  have hy2 := hy.1.1 2
  have hrx : 0 < x 0 + x 1 := by
    have := hx.2 2
    have h2 : x 2 < 1 := lt_of_le_of_ne (by linarith) this
    linarith
  have hry : 0 < y 0 + y 1 := by
    have := hy.2 2
    have h2 : y 2 < 1 := lt_of_le_of_ne (by linarith) this
    linarith
  constructor
  · rintro ⟨hX, hY⟩
    have hr : x 0 + x 1 = y 0 + y 1 := by
      have h := foldX_sq_add_foldY_sq x
      rw [hX, hY, foldX_sq_add_foldY_sq] at h
      nlinarith
    have hcos : cos (ang x) = cos (ang y) := by
      unfold foldX at hX
      rw [hr] at hX
      exact mul_left_cancel₀ hry.ne' hX
    have hsin : sin (ang x) = sin (ang y) := by
      unfold foldY at hY
      rw [hr] at hY
      exact mul_left_cancel₀ hry.ne' hY
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    have hax := ang_mem hx.1
    have hay := ang_mem hy.1
    have hπ := pi_pos
    have hk1 : (k : ℝ) ≤ 1 := by nlinarith [hax.2, hay.1]
    have hk2 : (-1 : ℝ) ≤ k := by nlinarith [hax.1, hay.2]
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    have hk2' : -1 ≤ k := by exact_mod_cast hk2
    have hsx' : ∀ {z : Fin 3 → ℝ}, 0 < z 0 + z 1 → ang z = π → z 0 = 0 := by
      intro z hz h
      unfold ang at h
      have h1 : z 1 / (z 0 + z 1) = 1 := by nlinarith
      rw [div_eq_one_iff_eq hz.ne'] at h1
      linarith
    have hsy' : ∀ {z : Fin 3 → ℝ}, 0 < z 0 + z 1 → ang z = -π → z 1 = 0 := by
      intro z hz h
      unfold ang at h
      have h1 : z 1 / (z 0 + z 1) = 0 := by nlinarith
      rcases div_eq_zero_iff.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 hz.ne'
    interval_cases k
    · -- the angle of `x` is `-π` and that of `y` is `π`
      have h1 : ang x = -π := by
        have := hk
        push_cast at this
        linarith [hax.1, hay.2]
      have h2 : ang y = π := by
        have := hk
        push_cast at this
        linarith [hax.1, hay.2]
      have e1 := hsy' hrx h1
      have e2 := hsx' hry h2
      exact Or.inr (Or.inr ⟨e1, e2, by linarith, by linarith⟩)
    · -- the angles are equal
      have h1 : ang x = ang y := by
        have := hk
        push_cast at this
        linarith
      unfold ang at h1
      have h2 : x 1 / (x 0 + x 1) = y 1 / (y 0 + y 1) := by
        have := mul_left_cancel₀ hπ.ne' h1
        linarith
      rw [hr, div_left_inj' hry.ne'] at h2
      refine Or.inl (funext fun i => ?_)
      fin_cases i
      · change x 0 = y 0
        linarith
      · exact h2
      · change x 2 = y 2
        linarith
    · -- the angle of `x` is `π` and that of `y` is `-π`
      have h1 : ang x = π := by
        have := hk
        push_cast at this
        linarith [hax.2, hay.1]
      have h2 : ang y = -π := by
        have := hk
        push_cast at this
        linarith [hax.2, hay.1]
      have e1 := hsx' hrx h1
      have e2 := hsy' hry h2
      exact Or.inr (Or.inl ⟨e1, e2, by linarith, by linarith⟩)
  · rintro (rfl | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩)
    · exact ⟨rfl, rfl⟩
    · exact fold_eq_of_glued e1 e2 e4 (by linarith)
    · have h := fold_eq_of_glued (x := y) (y := x) e2 e1 e3.symm (by linarith)
      exact ⟨h.1.symm, h.2.symm⟩

/-- The image of a point of the closed triangle is the centre exactly at the vertex `2`, and the
point `(-1, 0)` exactly at the vertices `0` and `1`. -/
theorem fold_eq_mark_iff {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (foldX x = 0 ∧ foldY x = 0) ∨ (foldX x = -1 ∧ foldY x = 0) ↔ ∃ i, x i = 1 := by
  have hs := sum_three hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  constructor
  · rintro (⟨hX, hY⟩ | ⟨hX, hY⟩)
    · have h := foldX_sq_add_foldY_sq x
      rw [hX, hY] at h
      have hr : x 0 + x 1 = 0 := by nlinarith
      exact ⟨2, by linarith⟩
    · have h := foldX_sq_add_foldY_sq x
      rw [hX, hY] at h
      have hr : x 0 + x 1 = 1 := by nlinarith
      have hc : cos (ang x) = -1 := by
        unfold foldX at hX
        rw [hr, one_mul] at hX
        exact hX
      have hc' : cos (2 * π * (x 1 / (x 0 + x 1))) = 1 := by
        have e : ang x = 2 * π * (x 1 / (x 0 + x 1)) - π := by
          unfold ang
          ring
        rw [e, cos_sub_pi] at hc
        linarith
      obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hc'
      rw [hr, div_one] at hn
      have hπ := pi_pos
      have hn' : (n : ℝ) = x 1 := by
        have : (n : ℝ) * (2 * π) = x 1 * (2 * π) := by linarith
        exact mul_right_cancel₀ (by positivity) this
      have hn0 : (0 : ℝ) ≤ n := by rw [hn']; exact h1
      have hn1 : (n : ℝ) ≤ 1 := by rw [hn']; linarith
      have hn0' : 0 ≤ n := by exact_mod_cast hn0
      have hn1' : n ≤ 1 := by exact_mod_cast hn1
      interval_cases n
      · exact ⟨0, by push_cast at hn'; linarith⟩
      · exact ⟨1, by push_cast at hn'; linarith⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · have e1 : x 1 = 0 := by
        have : x 0 = 1 := hi
        linarith
      have e0 : x 0 = 1 := hi
      right
      unfold foldX foldY
      rw [ang_of_one_eq_zero e1, e0, e1]
      simp
    · have e1 : x 1 = 1 := hi
      have e0 : x 0 = 0 := by linarith
      right
      unfold foldX foldY
      rw [ang_of_zero_eq_zero e0 (by rw [e1]; exact one_ne_zero), e0, e1]
      simp
    · have e2 : x 2 = 1 := hi
      have e0 : x 0 = 0 := by linarith
      have e1 : x 1 = 0 := by linarith
      left
      unfold foldX foldY
      rw [e0, e1]
      simp

/-- Every point of the closed unit disc other than the centre is the image of a point of the
closed triangle. -/
theorem exists_fold_eq {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ∃ x ∈ stdSimplex ℝ (Fin 3), foldX x = a ∧ foldY x = b := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    exact h0 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  set ρ : ℝ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz0
  have hρsq : ρ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hcos : cos (Complex.arg z) = a / ρ := Complex.cos_arg hz0
  have hsin : sin (Complex.arg z) = b / ρ := Complex.sin_arg z
  have hθ := Complex.arg_mem_Ioc z
  have hπ := pi_pos
  set s : ℝ := (Complex.arg z + π) / (2 * π) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hθ.1]) (by positivity)
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [hθ.2]) (by positivity)
  have hsθ : π * (2 * s - 1) = Complex.arg z := by
    rw [hs]
    field_simp
    ring
  refine ⟨![(1 - s) * ρ, s * ρ, 1 - ρ], ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i
    · exact mul_nonneg (by linarith) hρ0.le
    · exact mul_nonneg hs0 hρ0.le
    · change 0 ≤ 1 - ρ
      linarith
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have e : ang ![(1 - s) * ρ, s * ρ, 1 - ρ] = Complex.arg z := by
      unfold ang
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hsθ]
      have : s * ρ / ((1 - s) * ρ + s * ρ) = s := by
        field_simp
        ring
      rw [this]
    unfold foldX
    rw [e, hcos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · have e : ang ![(1 - s) * ρ, s * ρ, 1 - ρ] = Complex.arg z := by
      unfold ang
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hsθ]
      have : s * ρ / ((1 - s) * ρ + s * ρ) = s := by
        field_simp
        ring
      rw [this]
    unfold foldY
    rw [e, hsin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-! ### The map onto the disc -/

/-- The map from the closed triangle onto the closed unit disc: the point with barycentric
coordinates `x` goes to the point `(foldX x, foldY x)`. -/
def toDisc (x : stdSimplex ℝ (Fin 3)) : ClosedBall 2 :=
  ClosedBall.mk !₂[foldX x.1, foldY x.1]
    (MarkedDisc.norm_le_one_of_sq_add_sq_le (sq_add_sq_le x.2))

/-- The first coordinate of the image of a point of the closed triangle. -/
theorem toDisc_val_zero (x : stdSimplex ℝ (Fin 3)) : (toDisc x).val 0 = foldX x.1 := rfl

/-- The second coordinate of the image of a point of the closed triangle. -/
theorem toDisc_val_one (x : stdSimplex ℝ (Fin 3)) : (toDisc x).val 1 = foldY x.1 := rfl

/-- The map from the closed triangle to the closed disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc := by
  have hc : ∀ i : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h : Continuous fun x : stdSimplex ℝ (Fin 3) =>
      (![foldX x.1, foldY x.1] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_mul_of_bounded ((hc 0).add (hc 1))
        (fun x hx => continuous_cos.continuousAt.comp (continuousAt_ang hx))
        fun x => abs_cos_le_one _
    · exact continuous_mul_of_bounded ((hc 0).add (hc 1))
        (fun x hx => continuous_sin.continuousAt.comp (continuousAt_ang hx))
        fun x => abs_sin_le_one _
  exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp h) _

/-! ### The marked points and the triangulation -/

/-- The two marked points of the closed disc: its centre and the point `(-1, 0)` of the unit
circle. -/
def marks : Set (ClosedBall 2) :=
  {y | (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0)}

/-- The set of marked points is closed. -/
theorem isClosed_marks : IsClosed marks := by
  have hc : ∀ i : Fin 2, Continuous fun y : ClosedBall 2 => y.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp ClosedBall.continuous_val
  exact ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)).union
    ((isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const))

/-- The complement of the two marked points in the closed disc. -/
def opens : TopologicalSpace.Opens (ClosedBall 2) :=
  ⟨marksᶜ, isClosed_marks.isOpen_compl⟩

/-- The complement of `opens` consists of the two marked points. -/
theorem compl_opens : ((opens : Set (ClosedBall 2))ᶜ) = marks :=
  compl_compl _

/-- A point of the closed triangle goes to a marked point exactly when it is a vertex. -/
theorem toDisc_mem_marks_iff (x : stdSimplex ℝ (Fin 3)) :
    toDisc x ∈ marks ↔ ∃ i, x.1 i = 1 :=
  fold_eq_mark_iff x.2

/-- Every point of the disc other than the marked points is the image of a point of the closed
triangle. -/
theorem exists_toDisc_eq {y : ClosedBall 2} (hy : y ∉ marks) : ∃ x, toDisc x = y := by
  have hn : y.val 0 ^ 2 + y.val 1 ^ 2 ≤ 1 := by
    rw [← MarkedDisc.norm_sq_eq]
    have h1 := y.norm_val_le
    have h0 := norm_nonneg y.val
    nlinarith
  obtain ⟨x, hx, h0, h1⟩ := exists_fold_eq hn fun h => hy (Or.inl h)
  exact ⟨⟨x, hx⟩, MarkedDisc.disc_ext h0 h1⟩

/-- The labelling of the sides of the folded triangle: the side `0` is the edge `0`, the boundary
circle, and the sides `1` and `2` are both the edge `1`, the radius. -/
def side : Unit → Fin 3 → Fin 2 :=
  fun _ => ![0, 1, 1]

/-- Both edges of the folded triangle are sides. -/
theorem side_surjective (e : Fin 2) : ∃ f k, side f k = e := by
  fin_cases e
  · exact ⟨(), 0, rfl⟩
  · exact ⟨(), 1, rfl⟩

/-- No edge of the folded triangle is a side three times. -/
theorem sideLeTwo_side : SideLeTwo side := by
  intro p q r
  revert p q r
  decide

/-- Two points of the ideal triangle have the same image in the disc exactly when they are equal
or glued. -/
theorem toDisc_eq_iff (p q : (_ : Unit) × idealTriangle) :
    toDisc (toSimplex p.2) = toDisc (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  obtain ⟨⟨⟩, x⟩ := p
  obtain ⟨⟨⟩, y⟩ := q
  have key := fold_eq_iff x.2 y.2
  constructor
  · intro h
    have hX : foldX x.1 = foldX y.1 := congrArg (fun z : ClosedBall 2 => z.val 0) h
    have hY : foldY x.1 = foldY y.1 := congrArg (fun z : ClosedBall 2 => z.val 1) h
    rcases key.1 ⟨hX, hY⟩ with h1 | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · left
      rw [Subtype.ext h1]
    · exact Or.inr ⟨1, 2, fun h => absurd (Prod.mk.inj h).2 (by decide : (1 : Fin 3) ≠ 2), rfl,
        e1, e2, e3, e4⟩
    · exact Or.inr ⟨2, 1, fun h => absurd (Prod.mk.inj h).2 (by decide : (2 : Fin 3) ≠ 1), rfl,
        e1, e2, e3, e4⟩
  · rintro (h | ⟨k, l, hne, hs, h1, h2, h3, h4⟩)
    · rw [h]
    · have hkl : k ≠ l := fun hkl => hne (by rw [hkl])
      have aux : ∀ k l : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = ![0, 1, 1] l → k ≠ l →
          (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by decide
      rcases aux k l hs hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hX, hY⟩ := key.2 (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
        exact MarkedDisc.disc_ext hX hY
      · obtain ⟨hX, hY⟩ := key.2 (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
        exact MarkedDisc.disc_ext hX hY

/-- The closed disc minus its centre and the point `(-1, 0)` of its boundary, as one folded ideal
triangle: the sides `1` and `2` are glued along the radius and the side `0` is the boundary
circle. -/
def triangulation : Surface.IdealTriangulation opens Unit (Fin 2) :=
  IdealTriangulation.ofClosed marks side side_surjective sideLeTwo_side (fun _ => toDisc)
    (fun _ => continuous_toDisc) (fun _ hy => ⟨(), exists_toDisc_eq hy⟩)
    (fun _ x => toDisc_mem_marks_iff x) toDisc_eq_iff

/-- The sides of the folded triangulation. -/
theorem triangulation_side : triangulation.side = side :=
  rfl

/-- The point of the disc under a point of the face of the folded triangulation. -/
theorem faceMap_coe (x : idealTriangle) :
    ((triangulation.faceMap () x : opens) : ClosedBall 2) = toDisc (toSimplex x) :=
  IdealTriangulation.ofClosed_faceMap_coe _ _ _ _ _ _ _ _ _ () x

/-! ### The face in plane coordinates -/

/-- The angle in the coordinates of the plane triangle. -/
def planeAng (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  π * (2 * (p 0 / (1 - p 1)) - 1)

/-- The map from the triangle to the disc, read in the plane through the affine parametrisation
`Surface.planeToTriangle` of the triangle. -/
def planeMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - p 1) * cos (planeAng p), (1 - p 1) * sin (planeAng p)]

/-- The first coordinate of the map read in the plane. -/
theorem planeMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p 0 = (1 - p 1) * cos (planeAng p) := by
  simp [planeMap]

/-- The second coordinate of the map read in the plane. -/
theorem planeMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p 1 = (1 - p 1) * sin (planeAng p) := by
  simp [planeMap]

/-- The angle of the point of the triangle over a point of the plane. -/
theorem ang_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    ang (planeToTriangle p) = planeAng p := by
  have e : 1 - p 0 - p 1 + p 0 = 1 - p 1 := by ring
  simp only [ang, planeAng, planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, e]

/-- The map read in the plane is the map from the triangle, in the coordinates of the plane. -/
theorem planeMap_eq (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p = !₂[foldX (planeToTriangle p), foldY (planeToTriangle p)] := by
  have e : 1 - p 0 - p 1 + p 0 = 1 - p 1 := by ring
  simp only [planeMap, foldX, foldY, ang_planeToTriangle]
  simp only [planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, e]

/-- The angle is differentiable in the plane away from the line through the vertex `2`; its
partial derivatives. -/
theorem exists_hasFDerivAt_planeAng {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt planeAng D p ∧
      D (EuclideanSpace.single 0 1) = 2 * π / (1 - p 1) ∧
      D (EuclideanSpace.single 1 1) = 2 * π * p 0 / (1 - p 1) ^ 2 := by
  have h0 := DiscTriangle.hasFDerivAt_coord p 0
  have h1 := (DiscTriangle.hasFDerivAt_coord p 1).const_sub 1
  have hinv := (hasDerivAt_inv h).comp_hasFDerivAt p h1
  have hd := (((h0.mul hinv).const_mul 2).sub_const 1).const_mul π
  refine ⟨_, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), ?_, ?_⟩
  · simp [planeAng, div_eq_mul_inv]
  · simp
    field_simp
  · simp
    field_simp

/-- The first coordinate of the map is differentiable in the plane; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_zero {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap q 0) D p ∧
      D (EuclideanSpace.single 0 1) = -(2 * π * sin (planeAng p)) ∧
      D (EuclideanSpace.single 1 1) =
        -cos (planeAng p) - 2 * π * p 0 / (1 - p 1) * sin (planeAng p) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘ1⟩ := exists_hasFDerivAt_planeAng h
  have h1 := (DiscTriangle.hasFDerivAt_coord p 1).const_sub 1
  refine ⟨_, (h1.mul hΘ.cos).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_zero q), ?_, ?_⟩
  · simp [hΘ0]
    field_simp
  · simp [hΘ1]
    field_simp
    ring

/-- The second coordinate of the map is differentiable in the plane; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_one {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap q 1) D p ∧
      D (EuclideanSpace.single 0 1) = 2 * π * cos (planeAng p) ∧
      D (EuclideanSpace.single 1 1) =
        -sin (planeAng p) + 2 * π * p 0 / (1 - p 1) * cos (planeAng p) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘ1⟩ := exists_hasFDerivAt_planeAng h
  have h1 := (DiscTriangle.hasFDerivAt_coord p 1).const_sub 1
  refine ⟨_, (h1.mul hΘ.sin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_one q), ?_, ?_⟩
  · simp [hΘ0]
    field_simp
  · simp [hΘ1]
    field_simp
    ring

/-- The map read in the plane is smooth away from the line through the vertex `2`. -/
theorem contDiffAt_planeMap {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    ContDiffAt ℝ ∞ planeMap p := by
  have h0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => 1 - q 1) p := by fun_prop
  have hθ : ContDiffAt ℝ ∞ planeAng p :=
    contDiffAt_const.mul ((contDiffAt_const.mul (h0.div h1 h)).sub contDiffAt_const)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, planeMap_apply_zero]
    exact h1.mul (contDiff_cos.contDiffAt.comp p hθ)
  · simp only [Fin.mk_one, planeMap_apply_one]
    exact h1.mul (contDiff_sin.contDiffAt.comp p hθ)

/-- The coordinates of the derivative of the map are the derivatives of its coordinates. -/
theorem fderiv_planeMap_apply {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0)
    (i : Fin 2) {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q => planeMap q i) D p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planeMap p v i = D v := by
  have hΦ : DifferentiableAt ℝ planeMap p := (contDiffAt_planeMap h).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => planeMap q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp (fderiv ℝ planeMap p)) p :=
    (DiscTriangle.hasFDerivAt_coord (planeMap p) i).comp p hΦ.hasFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique hD)

/-- The Jacobian determinant of the map read in the plane is `2 π`: the map is an orientation
preserving immersion away from the line through the vertex `2`. -/
theorem det_fderiv_planeMap_pos {p : EuclideanSpace ℝ (Fin 2)} (h : 1 - p 1 ≠ 0) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      fderiv ℝ planeMap p (EuclideanSpace.single i 1) := by
  obtain ⟨DX, hDX, hX0, hX1⟩ := exists_hasFDerivAt_planeMap_zero h
  obtain ⟨DY, hDY, hY0, hY1⟩ := exists_hasFDerivAt_planeMap_one h
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [fderiv_planeMap_apply h 0 hDX, fderiv_planeMap_apply h 0 hDX,
    fderiv_planeMap_apply h 1 hDY, fderiv_planeMap_apply h 1 hDY, hX0, hX1, hY0, hY1]
  have key : -(2 * π * sin (planeAng p)) *
        (-sin (planeAng p) + 2 * π * p 0 / (1 - p 1) * cos (planeAng p)) -
      (-cos (planeAng p) - 2 * π * p 0 / (1 - p 1) * sin (planeAng p)) *
        (2 * π * cos (planeAng p)) =
      2 * π * (sin (planeAng p) ^ 2 + cos (planeAng p) ^ 2) := by
    field_simp
    ring
  rw [key, sin_sq_add_cos_sq]
  positivity

/-! ### The folded triangle is smooth and positively oriented -/

open Classical in
/-- The face of the folded triangulation, read in the plane through
`Surface.planeToTriangle`. -/
def planeFace (p : EuclideanSpace ℝ (Fin 2)) : opens :=
  if h : planeToTriangle p ∈ idealTriangle then triangulation.faceMap () ⟨planeToTriangle p, h⟩
  else triangulation.faceMap () MarkedDisc.basePoint

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace p = triangulation.faceMap () ⟨planeToTriangle p, hp⟩ :=
  dif_pos hp

/-- The point of the plane under a point of the face read in the plane. -/
theorem planeFace_val {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    (planeFace p : ClosedBall 2).val = planeMap p := by
  rw [planeFace_of_mem hp, faceMap_coe, planeMap_eq]
  rfl

/-- A point of the plane triangle minus its vertices does not lie on the line through the
vertex `2`. -/
theorem one_sub_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    1 - p 1 ≠ 0 := by
  have h : planeToTriangle p 2 ≠ 1 := hp.2 2
  intro h0
  exact h (by
    change p 1 = 1
    linarith)

/-- The face of the folded triangulation, read in the plane, is smooth on the plane triangle
minus its vertices, sides included. -/
theorem contMDiffOn_planeFace :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ planeFace
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ClosedBall.contMDiffWithinAt_of_val ?_
  have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      planeMap (planeToTriangle ⁻¹' idealTriangle) p :=
    (contDiffAt_planeMap (one_sub_ne_zero hp)).contMDiffAt.contMDiffWithinAt
  refine h1.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact planeFace_val hq

/-- The inclusion of the disc without its marked points into the plane is smooth. -/
theorem contMDiff_opens_val :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun y : opens => (y : ClosedBall 2).val) :=
  ClosedBall.contMDiff_val.comp contMDiff_subtype_val

/-- The inclusion of the disc without its marked points into the plane preserves the standard
orientations. -/
theorem preserves_opens_val :
    ((ClosedBall.orientation 2).restrictOpens opens).Preserves (Orientation.euclidean 2)
      (fun y : opens => (y : ClosedBall 2).val) := by
  intro y
  exact (ClosedBall.preserves_val (y : ClosedBall 2)).comp
    ((ClosedBall.orientation 2).restrictOpens_preserves opens y)
    ((ClosedBall.contMDiff_val (y : ClosedBall 2)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) y).mdifferentiableAt one_ne_zero)

/-- At every point of the plane triangle minus its vertices, the differential of the face of the
folded triangulation, read in the plane, sends the standard basis of the plane to a basis of the
tangent space which defines the standard orientation of the disc: the face is immersed and
positively oriented. -/
theorem exists_basis_mfderivWithin_planeFace {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (planeFace p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = ((ClosedBall.orientation 2).restrictOpens opens).toFun (planeFace p) := by
  have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : opens => (y : ClosedBall 2).val) (planeFace p) :=
    (contMDiff_opens_val (planeFace p)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
      (planeToTriangle ⁻¹' idealTriangle) p :=
    (contMDiffOn_planeFace p hp).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain := mfderiv_comp_mfderivWithin p hιd hfd huniq
  have hcomp : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) ∘ planeFace)
      (planeToTriangle ⁻¹' idealTriangle) p = fderiv ℝ planeMap p := by
    rw [mfderivWithin_eq_fderivWithin]
    have hdiff : DifferentiableAt ℝ planeMap p :=
      (contDiffAt_planeMap (one_sub_ne_zero hp)).differentiableAt (by simp)
    rw [← hdiff.fderivWithin (uniqueDiffOn_planeTriangle p hp)]
    exact fderivWithin_congr (fun q hq => planeFace_val hq) (planeFace_val hp)
  obtain ⟨A, hA, hAo⟩ := preserves_opens_val (planeFace p)
  have hdet := det_fderiv_planeMap_pos (one_sub_ne_zero hp)
  have hAw : ∀ i : Fin 2, A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) planeFace
      (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) =
      fderiv ℝ planeMap p (EuclideanSpace.single i 1) := by
    intro i
    rw [hA, ← hcomp, hchain]
    rfl
  let e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (planeFace p))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine exists_basis_orientation_eq_of_det_pos
    (V := TangentSpace (𝓡∂ 2) (planeFace p))
    (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((fun y : opens => (y : ClosedBall 2).val) (planeFace p)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    A.finrank_eq e A _ ?_ _ ?_
  · exact hAo.trans (Basis.orientation_reindex _ _).symm
  · exact lt_of_lt_of_eq hdet (congrArg e.det (funext fun i => (hAw i).symm))

end Surface.FoldedDisc
