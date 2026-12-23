import Canon.Published2.Hyperbolic.ConvexPolygon.Sanity
import Canon.Published2.Hyperbolic.RightAngledAction

/-!
# Tests for right-angled reflection groups of the hyperbolic plane

The reflection in a line fixes exactly its points, and two lines are perpendicular when their
half-circles cross at a right angle.  The sides of a right-angled polygon of the hyperboloid model
are lines of which neighbours are perpendicular.
-/

namespace Published2.Hyperbolic.RightAngledActionSanity

open UpperHalfPlane ComplexConjugate MinkowskiSpace

/-- The formula for the reflection in a line. -/
theorem coe_reflection (L : OrientedLine) (z : ℍ) :
    (L.reflection z : ℂ) = (L.b * conj (z : ℂ) - L.c) / (L.a * conj (z : ℂ) - L.b) := by
  have h : !![L.b, -L.c; L.a, -L.b].det = -1 := by
    rw [Matrix.det_fin_two_of]
    linarith [L.eq_one]
  have h1 : L.reflection z =
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![L.b, -L.c; L.a, -L.b] (by simp [h]) • z := rfl
  rw [h1, coe_smul]
  norm_num [σ, num, denom, h, sub_eq_add_neg]

/-- The reflection in a line fixes exactly the points of the line. -/
theorem reflection_eq_iff (L : OrientedLine) (z : ℍ) :
    L.reflection z = z ↔ L.a * Complex.normSq z - 2 * L.b * z.re + L.c = 0 := by
  have h : L.a * conj (z : ℂ) - L.b ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp [z.im_ne_zero] at h1
    simp [h1] at h2
    simpa [h1, h2] using L.eq_one
  rw [← coe_inj, coe_reflection, div_eq_iff h, Complex.ext_iff, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.conj_re, Complex.ofReal_im,
    Complex.conj_im, Complex.sub_im, Complex.mul_im, coe_re, coe_im]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h1
    exact ⟨by linarith, by ring⟩

/-- The reflection does not depend on the orientation of the line. -/
theorem reflection_neg (L : OrientedLine) (h : (-L.b) ^ 2 - -L.a * -L.c = 1) :
    (⟨-L.a, -L.b, -L.c, h⟩ : OrientedLine).reflection = L.reflection := by
  ext z
  rw [coe_reflection, coe_reflection, ← neg_div_neg_eq]
  congr 1 <;> push_cast <;> ring

/-- **Right angles.**  Two lines that cross at `z` are perpendicular exactly when the normals of
their half-circles at `z` are. -/
theorem isPerpendicular_iff (L L' : OrientedLine) (z : ℍ) (h : L.reflection z = z)
    (h' : L'.reflection z = z) : L.IsPerpendicular L' ↔
      (L.a * z.re - L.b) * (L'.a * z.re - L'.b) + L.a * z.im * (L'.a * z.im) = 0 := by
  rw [reflection_eq_iff, Complex.normSq_apply, coe_re, coe_im] at h h'
  rw [OrientedLine.IsPerpendicular]
  constructor
  · intro h1
    linear_combination h1 / 2 + L'.a / 2 * h + L.a / 2 * h'
  · intro h1
    linear_combination 2 * h1 - L'.a * h - L.a * h'

/-- Perpendicular lines cross. -/
theorem exists_reflection_eq_of_isPerpendicular {L L' : OrientedLine} (h : L.IsPerpendicular L') :
    ∃ z : ℍ, L.reflection z = z ∧ L'.reflection z = z := by
  have h1 := L.eq_one
  have h2 := L'.eq_one
  rw [OrientedLine.IsPerpendicular] at h
  let p := L.b * L'.b - L.c * L'.a
  let q := L.c * L'.b - L.b * L'.c
  let r := L.a * L'.b - L.b * L'.a
  have hd : p ^ 2 + 1 = -(q * r) := by
    simp only [p, q, r]
    linear_combination (L.b * L'.b - L.c * L'.a) * h - (L'.b ^ 2 - L'.a * L'.c) * h1 - h2
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hd
    linarith [sq_nonneg p]
  let z : ℍ := ⟨⟨p / r, |r|⁻¹⟩, inv_pos.2 (abs_pos.2 hr)⟩
  have hz : Complex.normSq z = -q / r := by
    have h3 : Complex.normSq z = p / r * (p / r) + |r|⁻¹ * |r|⁻¹ := Complex.normSq_apply _
    rw [h3, ← mul_inv, abs_mul_abs_self]
    field_simp
    linarith
  have hz' : z.re = p / r := rfl
  refine ⟨z, (reflection_eq_iff L z).2 ?_, (reflection_eq_iff L' z).2 ?_⟩
  all_goals
    rw [hz, hz']
    field_simp
    simp only [p, q, r]
  · linear_combination -L.b * h
  · linear_combination -L'.b * h

/-- **Lines through two points.**  Any two points lie on a line. -/
theorem exists_line (z w : ℍ) : ∃ L : OrientedLine,
    L.a * Complex.normSq z - 2 * L.b * z.re + L.c = 0 ∧
      L.a * Complex.normSq w - 2 * L.b * w.re + L.c = 0 := by
  by_cases h : z = w
  · exact ⟨⟨0, 1, 2 * z.re, by ring⟩, by ring, by rw [h]; ring⟩
  have hz : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply, coe_re, coe_im]
    ring
  have hw : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply, coe_re, coe_im]
    ring
  let a := 2 * (z.re - w.re)
  let b := Complex.normSq z - Complex.normSq w
  let c := 2 * b * z.re - a * Complex.normSq z
  have hD : 0 < b ^ 2 - a * c := by
    have h1 : b ^ 2 - a * c = (b - a * z.re) ^ 2 + (a * z.im) ^ 2 := by
      simp only [c]
      rw [hz]
      ring
    refine lt_of_le_of_ne (h1 ▸ by positivity) fun h0 => h ?_
    have h2 : a * z.im = 0 := by nlinarith
    have h3 : a = 0 := (mul_eq_zero.1 h2).resolve_right z.im_ne_zero
    have h4 : b = 0 := by
      rw [← h0, h3] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h5 : z.re = w.re := by linarith
    have h6 : z.im ^ 2 = w.im ^ 2 := by
      have : b = z.re ^ 2 + z.im ^ 2 - (w.re ^ 2 + w.im ^ 2) := by rw [← hz, ← hw]
      rw [h5, h4] at this
      linarith
    exact UpperHalfPlane.ext (Complex.ext h5 ((sq_eq_sq₀ z.im_pos.le w.im_pos.le).1 h6))
  have hs := Real.sq_sqrt hD.le
  have hs0 := (Real.sqrt_pos.2 hD).ne'
  set s := Real.sqrt (b ^ 2 - a * c)
  refine ⟨⟨a / s, b / s, c / s, ?_⟩, ?_, ?_⟩
  · field_simp
    exact hs.symm
  · simp only [c]
    ring
  · simp only [a, b, c]
    ring

variable {S W : Type*} [Group W] {G : SimpleGraph S}

/-- A generator acts as the reflection in its line. -/
theorem rightAngledAction_simple (cs : CoxeterSystem (RightAngledCoxeter.coxeterMatrix G) W)
    (L : S → OrientedLine) (hL : ∀ s t, G.Adj s t → (L s).IsPerpendicular (L t)) (s : S) :
    rightAngledAction cs L hL (cs.simple s) = (L s).reflection :=
  cs.lift_apply_simple _ s

/-- **Right-angled polygons.**  The unit normals of the sides of a polygon with right angles, in the
hyperboloid model, give lines of which neighbours are perpendicular. -/
theorem exists_line_of_isConvexPolygon {n : ℕ} {e v : ZMod n → Fin 3 → ℝ}
    (h : IsConvexPolygon e v fun _ => Real.pi / 2) : ∃ L : ZMod n → OrientedLine,
      (∀ i, (L i).a = e i 0 + e i 1 ∧ (L i).b = e i 2 ∧ (L i).c = e i 0 - e i 1) ∧
        ∀ i, (L i).IsPerpendicular (L (i + 1)) := by
  have h1 (i : ZMod n) := h.normal_self i
  have h2 (i : ZMod n) := (h.angle i).2
  simp only [ConvexPolygonSanity.form_three, Real.cos_pi_div_two] at h1 h2
  refine ⟨fun i => ⟨e i 0 + e i 1, e i 2, e i 0 - e i 1, by linarith [h1 i]⟩,
    fun i => ⟨rfl, rfl, rfl⟩, fun i => ?_⟩
  change 2 * e i 2 * e (i + 1) 2 = (e i 0 + e i 1) * (e (i + 1) 0 - e (i + 1) 1) +
    (e (i + 1) 0 + e (i + 1) 1) * (e i 0 - e i 1)
  linarith [h2 i]

end Published2.Hyperbolic.RightAngledActionSanity
