import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# Coordinates of a framing against the framing of a drawing

Along a curve with immersed projection a framing vector is a combination of the velocity, of the
horizontal vector to its left and of the upward vector normal to both. The last two coefficients,
taken as a complex number, vanish exactly where the vector is tangent.
-/

noncomputable section

open scoped ContDiff

namespace Canon.Skein.RibbonTangle

/-- The squared length of the projection of a vector to the plane of the drawing. -/
def planeSq (v : Space) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- The squared length of the projection is positive when the projection is not zero. -/
lemma planeSq_pos {v : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) : 0 < planeSq v := by
  rcases h with h | h <;> unfold planeSq <;> positivity

/-- The vector with the coordinate `c` along `v` and the coordinates `z` against the vector to the
left of `v` in the plane and the upward vector normal to both. -/
def fieldVec (v : Space) (c : ℝ) (z : ℂ) : Space :=
  c • v + z.re • !₂[-v 1, v 0, 0] + z.im • !₂[-(v 0 * v 2), -(v 1 * v 2), planeSq v]

@[simp] lemma fieldVec_zero (v : Space) (c : ℝ) (z : ℂ) :
    fieldVec v c z 0 = c * v 0 - z.re * v 1 - z.im * (v 0 * v 2) := by
  simp [fieldVec]; ring

@[simp] lemma fieldVec_one (v : Space) (c : ℝ) (z : ℂ) :
    fieldVec v c z 1 = c * v 1 + z.re * v 0 - z.im * (v 1 * v 2) := by
  simp [fieldVec]; ring

@[simp] lemma fieldVec_two (v : Space) (c : ℝ) (z : ℂ) :
    fieldVec v c z 2 = c * v 2 + z.im * planeSq v := by
  simp [fieldVec]

/-- The coordinate of `w` along `v`. -/
def alongCoord (v w : Space) : ℝ :=
  (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) / (planeSq v + v 2 ^ 2)

/-- The coordinates of `w` normal to `v`. -/
def normalCoord (v w : Space) : ℂ :=
  ⟨(v 0 * w 1 - v 1 * w 0) / planeSq v,
    (w 2 * planeSq v - v 2 * (v 0 * w 0 + v 1 * w 1)) / (planeSq v * (planeSq v + v 2 ^ 2))⟩

/-- A vector is given by its three coordinates. -/
lemma fieldVec_coord {v : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) (w : Space) :
    fieldVec v (alongCoord v w) (normalCoord v w) = w := by
  have hq := (planeSq_pos h).ne'
  have hn : planeSq v + v 2 ^ 2 ≠ 0 := by nlinarith [planeSq_pos h, sq_nonneg (v 2)]
  ext i
  fin_cases i <;> simp [alongCoord, normalCoord] <;> field_simp <;> simp only [planeSq] <;> ring

/-- A vector with a normal coordinate is independent of the velocity. -/
lemma linearIndependent_fieldVec {v : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) (c : ℝ) {z : ℂ}
    (hz : z ≠ 0) : LinearIndependent ℝ ![v, fieldVec v c z] := by
  have hq := planeSq_pos h
  rw [LinearIndependent.pair_iff]
  intro a b e
  have e0 := congrArg (fun p : Space => p 0) e
  have e1 := congrArg (fun p : Space => p 1) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp at e0 e1 e2
  unfold planeSq at hq e2
  have hb : b = 0 := by
    by_contra hb
    have hre : b * z.re * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * e1 - v 1 * e0
    have him : b * z.im * ((v 0 ^ 2 + v 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) = 0 := by
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * e2 - v 2 * (v 0 * e0 + v 1 * e1)
    refine hz (Complex.ext ?_ ?_)
    · simpa [hb, hq.ne'] using hre
    · have : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (v 2)]
      simpa [hb, hq.ne', this] using him
  subst hb
  refine ⟨?_, rfl⟩
  rcases h with h | h
  · simpa [h] using e0
  · simpa [h] using e1

/-- A vector independent of the velocity has a normal coordinate. -/
lemma normalCoord_ne_zero {v w : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (hli : LinearIndependent ℝ ![v, w]) : normalCoord v w ≠ 0 := by
  intro hz
  have e := fieldVec_coord h w
  rw [hz] at e
  have hw : alongCoord v w • v = w := by simpa [fieldVec] using e
  have := (LinearIndependent.pair_iff.1 hli (alongCoord v w) (-1) (by rw [hw]; simp)).2
  norm_num at this

/-- The coordinates of the vector with given coordinates. -/
lemma coord_fieldVec {v : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) (c : ℝ) (z : ℂ) :
    alongCoord v (fieldVec v c z) = c ∧ normalCoord v (fieldVec v c z) = z := by
  have hq := (planeSq_pos h).ne'
  have hn : planeSq v + v 2 ^ 2 ≠ 0 := by nlinarith [planeSq_pos h, sq_nonneg (v 2)]
  refine ⟨?_, Complex.ext ?_ ?_⟩ <;> simp [alongCoord, normalCoord] <;> field_simp <;>
    simp only [planeSq] <;> ring

/-- The cross product of two vectors of space. -/
def crossVec (a b : Space) : Space :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The cross product of independent vectors with the second is independent of the second. -/
lemma linearIndependent_crossVec {a b : Space} (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ ![b, crossVec a b] := by
  have hb : b ≠ 0 := fun hb => by
    have := (LinearIndependent.pair_iff.1 h 0 1 (by simp [hb])).2
    norm_num at this
  have hc : crossVec a b ≠ 0 := fun hc => by
    have e0 := congrArg (fun p : Space => p 0) hc
    have e1 := congrArg (fun p : Space => p 1) hc
    have e2 := congrArg (fun p : Space => p 2) hc
    simp [crossVec] at e0 e1 e2
    refine hb (WithLp.ofLp_injective 2 (funext fun j => ?_))
    refine (LinearIndependent.pair_iff.1 h (b j) (-a j) ?_).1
    ext i
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [LinearIndependent.pair_iff]
  intro x y e
  have e0 := congrArg (fun p : Space => p 0) e
  have e1 := congrArg (fun p : Space => p 1) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [crossVec] at e0 e1 e2
  have hx : x = 0 := by
    have h0 : x * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = 0 := by
      linear_combination b 0 * e0 + b 1 * e1 + b 2 * e2
    refine (mul_eq_zero.1 h0).resolve_right fun hn => hb ?_
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)]
  subst hx
  refine ⟨rfl, ?_⟩
  simpa [hc] using e

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {v w : X → Space}
  {n : ℕ∞}

/-- The vector depends smoothly on the velocity and on the coordinates. -/
lemma contDiffOn_fieldVec {c : X → ℝ} {z : X → ℂ} (hv : ContDiffOn ℝ n v s)
    (hc : ContDiffOn ℝ n c s) (hz : ContDiffOn ℝ n z s) :
    ContDiffOn ℝ n (fun x => fieldVec (v x) (c x) (z x)) s := by
  have hi := fun i => (contDiffOn_euclidean.1 hv) i
  have hre : ContDiffOn ℝ n (fun x => (z x).re) s := Complex.reCLM.contDiff.comp_contDiffOn hz
  have him : ContDiffOn ℝ n (fun x => (z x).im) s := Complex.imCLM.contDiff.comp_contDiffOn hz
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> simp [planeSq] <;> fun_prop

/-- The coordinates depend smoothly on the velocity and on the vector. -/
lemma contDiffOn_coord (hv : ContDiffOn ℝ n v s) (hw : ContDiffOn ℝ n w s)
    (h : ∀ x ∈ s, v x 0 ≠ 0 ∨ v x 1 ≠ 0) :
    ContDiffOn ℝ n (fun x => alongCoord (v x) (w x)) s ∧
      ContDiffOn ℝ n (fun x => normalCoord (v x) (w x)) s := by
  have hi := fun i => (contDiffOn_euclidean.1 hv) i
  have hj := fun i => (contDiffOn_euclidean.1 hw) i
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have w0 := hj 0
  have w1 := hj 1
  have w2 := hj 2
  have hq : ContDiffOn ℝ n (fun x => planeSq (v x)) s := by unfold planeSq; fun_prop
  have hqne : ∀ x ∈ s, planeSq (v x) ≠ 0 := fun x hx => (planeSq_pos (h x hx)).ne'
  have hnne : ∀ x ∈ s, planeSq (v x) + v x 2 ^ 2 ≠ 0 := fun x hx => by
    nlinarith [planeSq_pos (h x hx), sq_nonneg (v x 2)]
  refine ⟨ContDiffOn.div (by fun_prop) (by fun_prop) hnne, ?_⟩
  have hre : ContDiffOn ℝ n
      (fun x => (v x 0 * w x 1 - v x 1 * w x 0) / planeSq (v x)) s :=
    ContDiffOn.div (by fun_prop) hq hqne
  have him : ContDiffOn ℝ n (fun x => (w x 2 * planeSq (v x) - v x 2 * (v x 0 * w x 0 +
      v x 1 * w x 1)) / (planeSq (v x) * (planeSq (v x) + v x 2 ^ 2))) s :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => mul_ne_zero (hqne x hx) (hnne x hx)
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hre.prodMk him)

end Canon.Skein.RibbonTangle
