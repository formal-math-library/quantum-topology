import Canon.Skein.Surface.ArcCurve

noncomputable section

namespace OutermostTriangleWidening

open Set Topology Real

local notation "D²" => Metric.closedBall (0 : ℂ) 1

/-- The polar triangle: `x ↦ (1 - x₂/2) · exp(iπ(x₀ - x₁)/4)`, radius in `[1/2, 1]`, angle in
`[-π/4, π/4]`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
def polar (x : stdSimplex ℝ (Fin 3)) : ℂ :=
  ((1 - x.1 2 / 2 : ℝ) : ℂ) * Complex.exp (((x.1 0 - x.1 1) * (π / 4) : ℝ) * Complex.I)

/-- The coordinates of a point of `Δ²` lie in `[0, 1]` and sum to `1`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem coords (x : stdSimplex ℝ (Fin 3)) :
    0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2 ∧ x.1 0 + x.1 1 + x.1 2 = 1 := by
  have hs := x.2.2
  rw [Fin.sum_univ_three] at hs
  exact ⟨x.2.1 0, x.2.1 1, x.2.1 2, hs⟩

/-- The norm of `polar x` is its radius `1 - x₂/2`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem norm_polar (x : stdSimplex ℝ (Fin 3)) : ‖polar x‖ = 1 - x.1 2 / 2 := by
  obtain ⟨h0, h1, h2, hs⟩ := coords x
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- The real part of `polar x` is positive.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem re_polar_pos (x : stdSimplex ℝ (Fin 3)) : 0 < (polar x).re := by
  obtain ⟨h0, h1, h2, hs⟩ := coords x
  have hpi := pi_pos
  rw [polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (by linarith) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> nlinarith

/-- The polar triangle is injective: the norm gives `x₂`, the imaginary part then gives the angle,
hence `x₀ - x₁`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem polar_injective : Function.Injective polar := by
  intro x y h
  obtain ⟨x0, x1, x2, xs⟩ := coords x
  obtain ⟨y0, y1, y2, ys⟩ := coords y
  have hpi := pi_pos
  have hn := congrArg norm h
  rw [norm_polar, norm_polar] at hn
  have e2 : x.1 2 = y.1 2 := by linarith
  have hi := congrArg Complex.im h
  rw [polar, polar, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im, e2] at hi
  have hs : sin ((x.1 0 - x.1 1) * (π / 4)) = sin ((y.1 0 - y.1 1) * (π / 4)) :=
    mul_left_cancel₀ (show (1 - y.1 2 / 2 : ℝ) ≠ 0 by linarith) hi
  have ha := injOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hs
  have ed : x.1 0 - x.1 1 = y.1 0 - y.1 1 :=
    mul_right_cancel₀ (show π / 4 ≠ 0 by positivity) ha
  apply Subtype.ext
  funext k
  fin_cases k
  · show x.1 0 = y.1 0
    linarith
  · show x.1 1 = y.1 1
    linarith
  · exact e2

/-- The polar triangle is continuous.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem continuous_polar : Continuous polar := by
  have hk : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp (continuous_const.sub ((hk 2).div_const 2))).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (((hk 0).sub (hk 1)).mul continuous_const)).mul continuous_const))

/-- The side `x₀ = 0` of the polar triangle, from the apex `1/2` to `exp(-iπ/4)`: the one arc of
`A₁`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
def arcOne : Set ℂ := polar '' {x | x.1 0 = 0}

/-- The side `x₁ = 0` of the polar triangle, from the apex `1/2` to `exp(iπ/4)`: the one arc of
`A₂`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
def arcTwo : Set ℂ := polar '' {x | x.1 1 = 0}

/-- The polar triangle is an outermost triangle of `A₁ = {arcOne}`, `A₂ = {arcTwo}` with the one
marked point `P = {-1}`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem isOutermostTriangle_polar :
    IsOutermostTriangle {arcOne} {arcTwo} {-1} (range polar) := by
  refine ⟨polar, (continuous_polar.isClosedEmbedding polar_injective).isEmbedding, rfl, ?_, ?_,
    ?_, ⟨arcOne, rfl, fun x hx => ⟨⟨x, hx, rfl⟩, ?_⟩⟩,
    ⟨arcTwo, rfl, fun x hx => ⟨⟨x, hx, rfl⟩, ?_⟩⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [mem_closedBall_zero_iff, norm_polar]
    linarith [(coords x).2.2.1]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ (h : polar x = -1)
    have := re_polar_pos x
    rw [h] at this
    norm_num at this
  · intro x hx
    rw [norm_polar, hx]
    norm_num
  · rintro ⟨_, rfl, y, (hy : y.1 1 = 0), hyx⟩
    obtain rfl := polar_injective hyx
    obtain ⟨-, -, -, hs⟩ := coords y
    linarith
  · rintro ⟨_, rfl, y, (hy : y.1 0 = 0), hyx⟩
    obtain rfl := polar_injective hyx
    obtain ⟨-, -, -, hs⟩ := coords y
    linarith
  · intro x hx hmem
    rcases hmem with ⟨_, (rfl | rfl), y, hy, hyx⟩
    · obtain rfl := polar_injective hyx
      exact (hx 0).ne' hy
    · obtain rfl := polar_injective hyx
      exact (hx 1).ne' hy

/-- The marked set `{-1}` is not a set of three distinct points `{p, q, r}`.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem not_three_points :
    ¬ ∃ p q r : ℂ, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ({-1} : Set ℂ) = {p, q, r} := by
  rintro ⟨p, q, r, hpq, -, -, h⟩
  have hp : p ∈ ({-1} : Set ℂ) := h ▸ Or.inl rfl
  have hq : q ∈ ({-1} : Set ℂ) := h ▸ Or.inr (Or.inl rfl)
  exact hpq ((mem_singleton_iff.1 hp).trans (mem_singleton_iff.1 hq).symm)

/-- The witness together: the polar triangle is outermost for the marked set `{-1}`, which is not
a set of three points.
See more: abdiel-frohman-frobenius, p. 11, prose.
Catalogue: qt-def-outermost-triangle. -/
theorem isOutermostTriangle_outside_range :
    IsOutermostTriangle {arcOne} {arcTwo} {-1} (range polar) ∧
      ¬ ∃ p q r : ℂ, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ({-1} : Set ℂ) = {p, q, r} :=
  ⟨isOutermostTriangle_polar, not_three_points⟩

end OutermostTriangleWidening
