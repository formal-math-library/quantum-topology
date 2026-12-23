import Canon.Topology.Knot.FiniteType.Legendrian

noncomputable section

open Set Function Manifold Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace QT.Witnesses.Topology.Knot.FiniteType.Legendrian

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => !₂[f t, g t, h t]) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

theorem loopVelocity_eq {γ : ℝ → ℝ³} {v : ℝ³} {t : ℝ} (h : HasDerivAt γ v t) :
    loopVelocity γ t = v := by
  rw [loopVelocity, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ v

theorem mlieBracket_eq (X Y : (x : ℝ³) → TangentSpace (𝓡 3) x) (x : ℝ³) :
    (VectorField.mlieBracket (𝓡 3) X Y x : ℝ³) =
      fderiv ℝ (Y : ℝ³ → ℝ³) x (X x) - fderiv ℝ (X : ℝ³ → ℝ³) x (Y x) := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  simp only [VectorField.lieBracketWithin]
  have hY : fderivWithin ℝ (Y : ℝ³ → ℝ³) univ = fderiv ℝ (Y : ℝ³ → ℝ³) := fderivWithin_univ
  have hX : fderivWithin ℝ (X : ℝ³ → ℝ³) univ = fderiv ℝ (X : ℝ³ → ℝ³) := fderivWithin_univ
  exact hY ▸ hX ▸ rfl

theorem contDiff_of_isSmoothVectorField {X : (x : ℝ³) → TangentSpace (𝓡 3) x}
    (h : IsSmoothVectorField ℝ³ X) : ContDiff ℝ ∞ (X : ℝ³ → ℝ³) :=
  contMDiff_vectorSpace_iff_contDiff.1 h

/-- The standard contact form `α = dz - y dx` on `ℝ³`, at the point `x`. -/
def stdAlpha (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3) - x 1 • EuclideanSpace.proj (0 : Fin 3)

theorem stdAlpha_apply (x v : ℝ³) : stdAlpha x v = v 2 - x 1 * v 0 := by
  simp [stdAlpha]

/-- Differentiating `α (Y y) = 0` in the direction `w`. -/
theorem stdAlpha_fderiv {Y : ℝ³ → ℝ³} (hY : ContDiff ℝ ∞ Y) (h : ∀ y, stdAlpha y (Y y) = 0)
    (x w : ℝ³) : fderiv ℝ Y x w 2 - x 1 * fderiv ℝ Y x w 0 - w 1 * Y x 0 = 0 := by
  have hd : HasFDerivAt Y (fderiv ℝ Y x) x :=
    (hY.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hd
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x hd
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hg := h2.sub (h1.mul h0)
  have hg' := hg.congr_of_eventuallyEq (f₁ := fun _ : ℝ³ => (0 : ℝ))
    (Filter.Eventually.of_forall fun y => by simpa [stdAlpha_apply] using (h y).symm)
  have := congrArg (fun L : ℝ³ →L[ℝ] ℝ => L w) ((hasFDerivAt_const (0 : ℝ) x).unique hg')
  simp at this
  linarith

/-- Two independent vectors of a plane `v₂ = c v₀` have independent `(v₀, v₁)`-projections. -/
theorem det_ne_zero_of_linearIndependent {a b : ℝ³} (c : ℝ) (ha : a 2 = c * a 0)
    (hb : b 2 = c * b 0) (h : LinearIndependent ℝ ![a, b]) : a 1 * b 0 - b 1 * a 0 ≠ 0 := by
  intro hd
  by_cases h0 : a 0 = 0 ∧ b 0 = 0
  · obtain ⟨ha0, hb0⟩ := h0
    have := LinearIndependent.pair_iff.1 h (b 1) (-a 1) (by
      ext i; fin_cases i <;> simp [ha, hb, ha0, hb0]; ring)
    have ha1 : a 1 = 0 := by linarith [this.2]
    refine h.ne_zero 0 ?_
    ext i; fin_cases i <;> simp [ha, ha0, ha1]
  · have := LinearIndependent.pair_iff.1 h (b 0) (-a 0) (by
      ext i; fin_cases i <;> simp [ha, hb] <;> ring_nf; linarith)
    exact h0 ⟨by linarith [this.2], this.1⟩

theorem stdAlpha_bracket_ne_zero {x a b p q : ℝ³} (ha : stdAlpha x a = 0)
    (hb : stdAlpha x b = 0) (hp : p 2 - x 1 * p 0 - b 1 * a 0 = 0)
    (hq : q 2 - x 1 * q 0 - a 1 * b 0 = 0) (h : LinearIndependent ℝ ![a, b]) :
    stdAlpha x (q - p) ≠ 0 := by
  rw [stdAlpha_apply] at ha hb ⊢
  have hd := det_ne_zero_of_linearIndependent (x 1) (by linarith) (by linarith) h
  simp only [PiLp.sub_apply]
  intro h'
  exact hd (by linarith)

/-- The standard contact structure `ξ_std = ker (dz - y dx)` on `ℝ³`. -/
def stdContactForm : ContactForm ℝ³ where
  toFun := stdAlpha
  smooth X hX := by
    have hc := contDiff_of_isSmoothVectorField hX
    refine contMDiff_iff_contDiff.2 ?_
    have h2 := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h0 := (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp hc
    have h1 := (EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff (n := ∞)
    convert h2.sub (h1.mul h0) using 1
    funext y; exact stdAlpha_apply y (X y)
  ne_zero x h := by
    have h' : stdAlpha x !₂[0, 0, 1] = 0 := by rw [h]; rfl
    simp [stdAlpha_apply] at h'
  contact X Y hX hY hXα hYα x hind := by
    have hx := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hX) hXα x (Y x)
    have hy := stdAlpha_fderiv (contDiff_of_isSmoothVectorField hY) hYα x (X x)
    rw [mlieBracket_eq]
    exact stdAlpha_bracket_ne_zero (hXα x) (hYα x) hx hy hind

theorem eq_of_sin_cos_eq {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h1 : sin (2 * π * s) = sin (2 * π * t)) (h2 : cos (2 * π * s) = cos (2 * π * t)) :
    s = t := by
  have hc : cos (2 * π * s - 2 * π * t) = 1 := by
    rw [cos_sub, ← h1, ← h2]; linear_combination cos_sq_add_sin_sq (2 * π * s)
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hc
  have hn' : (n : ℝ) = s - t := by
    have := mul_right_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
      (hn.trans (by ring : 2 * π * s - 2 * π * t = (s - t) * (2 * π)))
    exact this
  have h3 : (-1 : ℝ) < n := by rw [hn']; linarith [hs.1, ht.2]
  have h4 : (n : ℝ) < 1 := by rw [hn']; linarith [hs.2, ht.1]
  have h5 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast h3
    have : n < (1 : ℤ) := by exact_mod_cast h4
    omega
  rw [h5, Int.cast_zero] at hn'
  linarith

theorem eq_zero_or_half_of_sin_eq_zero {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : sin (2 * π * s) = 0) : s = 0 ∨ s = 1 / 2 := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have hn' : (n : ℝ) = 2 * s :=
    mul_right_cancel₀ pi_ne_zero (hn.trans (by ring : 2 * π * s = 2 * s * π))
  have h3 : (0 : ℝ) ≤ n := by rw [hn']; linarith [hs.1]
  have h4 : (n : ℝ) < 2 := by rw [hn']; linarith [hs.2]
  have h0 : (0 : ℤ) ≤ n := by exact_mod_cast h3
  have h2 : n < (2 : ℤ) := by exact_mod_cast h4
  interval_cases n
  · left; simp at hn'; linarith
  · right; simp at hn'; linarith

theorem not_cos_eq_zero_and (t : ℝ) : ¬ (cos (2 * π * t) = 0 ∧ cos (4 * π * t) = 0) := by
  rintro ⟨h1, h2⟩
  rw [show 4 * π * t = 2 * (2 * π * t) by ring, cos_two_mul, h1] at h2
  norm_num at h2

/-- The round unit circle `t ↦ (cos 2πt, sin 2πt, 0)` in the plane `z = 0`. -/
def roundCircle (t : ℝ) : ℝ³ := !₂[cos (2 * π * t), sin (2 * π * t), 0]

theorem hasDerivAt_two_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * π)

theorem roundCircle_hasDerivAt (t : ℝ) :
    HasDerivAt roundCircle !₂[-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π), 0] t :=
  hasDerivAt_vec (hasDerivAt_two_pi_mul t).cos (hasDerivAt_two_pi_mul t).sin
    (hasDerivAt_const t 0)

/-- The round unit circle in `ℝ³` is a smooth immersed loop: the underlying loop of the unknot
(ohtsuki-problems-invariants, §12.1, pdf p. 158: knots in a 3-manifold `W`). -/
theorem isImmersedLoop_roundCircle : IsImmersedLoop ℝ³ roundCircle where
  smooth := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [roundCircle] <;> fun_prop
  periodic t := by
    simp only [roundCircle, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  immersion t h := by
    rw [loopVelocity_eq (roundCircle_hasDerivAt t)] at h
    replace h : (!₂[-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π), 0] : ℝ³) = 0 := h
    have h0 := congrArg (fun v : ℝ³ => v 0) h
    have h1 := congrArg (fun v : ℝ³ => v 1) h
    simp [pi_ne_zero] at h0 h1
    have := cos_sq_add_sin_sq (2 * π * t)
    rw [h0, h1] at this
    norm_num at this

/-- The vertical unit field `∂_z` on `ℝ³`. -/
def vertical : (x : ℝ³) → TangentSpace (𝓡 3) x := fun _ => (!₂[0, 0, 1] : ℝ³)

theorem isSmoothVectorField_vertical : IsSmoothVectorField ℝ³ vertical :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

theorem vertical_ne_zero (x : ℝ³) : vertical x ≠ 0 := by
  intro h
  replace h : (!₂[0, 0, 1] : ℝ³) = 0 := h
  have := congrArg (fun v : ℝ³ => v 2) h
  simp at this

/-- `Φ p t = (sin 2πt, sin 4πt, p₀ cos 2πt)`: the plane figure eight (one double point, at
`t = 0, 1/2`) lifted to height `±p₀` at the two branches. For `p₀ ≠ 0` an unknot, for `p₀ = 0`
the singular knot with one transverse double point; crossing `p₀ = 0` is a crossing change. -/
def figureEight (p : Fin 1 → ℝ) (t : ℝ) : ℝ³ :=
  !₂[sin (2 * π * t), sin (4 * π * t), p 0 * cos (2 * π * t)]

theorem figureEight_hasDerivAt (p : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (figureEight p) !₂[cos (2 * π * t) * (2 * π), cos (4 * π * t) * (4 * π),
      p 0 * (-sin (2 * π * t) * (2 * π))] t := by
  have h4 : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  exact hasDerivAt_vec (hasDerivAt_two_pi_mul t).sin h4.sin
    ((hasDerivAt_two_pi_mul t).cos.const_mul (p 0))

/-- The velocity of `figureEight p` at `t`. -/
def velocity (p : Fin 1 → ℝ) (t : ℝ) : ℝ³ :=
  !₂[cos (2 * π * t) * (2 * π), cos (4 * π * t) * (4 * π), p 0 * (-sin (2 * π * t) * (2 * π))]

theorem figureEight_velocity (p : Fin 1 → ℝ) (t : ℝ) :
    loopVelocity (figureEight p) t = velocity p t :=
  loopVelocity_eq (figureEight_hasDerivAt p t)

theorem contDiff_figureEight : ContDiff ℝ ∞ (uncurry figureEight) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [figureEight, uncurry] <;> fun_prop

theorem linearIndependent_velocity_vertical (p : Fin 1 → ℝ) (t : ℝ) :
    LinearIndependent ℝ ![velocity p t, (!₂[0, 0, 1] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have h2 := congrArg (fun v : ℝ³ => v 2) hab
  simp [velocity] at h0 h1 h2
  have ha : a = 0 := by
    by_contra ha
    refine not_cos_eq_zero_and t ⟨?_, ?_⟩
    · rcases h0 with h0 | h0
      · exact absurd h0 ha
      · simpa [pi_ne_zero] using h0
    · rcases h1 with h1 | h1
      · exact absurd h1 ha
      · simpa [pi_ne_zero] using h1
  subst ha
  simpa using h2

theorem isImmersedLoop_figureEight (p : Fin 1 → ℝ) : IsImmersedLoop ℝ³ (figureEight p) where
  smooth := by
    have := contDiff_figureEight.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞
      fun t : ℝ => (p, t))
    exact contMDiff_iff_contDiff.2 this
  periodic t := by
    simp only [figureEight, mul_add, mul_one,
      show 4 * π = 2 * π + 2 * π by ring, ← add_assoc, sin_add_two_pi, cos_add_two_pi]
  immersion t h := by
    rw [figureEight_velocity] at h
    exact (linearIndependent_velocity_vertical p t).ne_zero 0 h

theorem figureEight_eq_iff {p : Fin 1 → ℝ} {s t : ℝ} :
    figureEight p s = figureEight p t ↔ sin (2 * π * s) = sin (2 * π * t) ∧
      sin (4 * π * s) = sin (4 * π * t) ∧ p 0 * cos (2 * π * s) = p 0 * cos (2 * π * t) := by
  constructor
  · intro h
    exact ⟨by simpa [figureEight] using congrArg (fun v : ℝ³ => v 0) h,
      by simpa [figureEight] using congrArg (fun v : ℝ³ => v 1) h,
      by simpa [figureEight] using congrArg (fun v : ℝ³ => v 2) h⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [figureEight, h0, h1, h2]

/-- Off the crossing hyperplane the loop is embedded. -/
theorem injOn_figureEight {p : Fin 1 → ℝ} (hp : p 0 ≠ 0) : InjOn (figureEight p) (Ico 0 1) := by
  intro s hs t ht h
  obtain ⟨h0, -, h2⟩ := figureEight_eq_iff.1 h
  exact eq_of_sin_cos_eq hs ht h0 (mul_left_cancel₀ hp h2)

theorem linearIndependent_velocity_crossing (p : Fin 1 → ℝ) :
    LinearIndependent ℝ ![velocity p 0, velocity p (1 / 2)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun v : ℝ³ => v 0) hab
  have h1 := congrArg (fun v : ℝ³ => v 1) hab
  have e1 : 2 * π * 2⁻¹ = π := by ring
  have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
  simp [velocity, e1, e2] at h0 h1
  have hπ := pi_pos
  constructor <;> nlinarith

/-- The only possible double point of `figureEight p` on a period is `(0, 1/2)`. -/
theorem figureEight_double_unique {p : Fin 1 → ℝ} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1) (hab : a < b) (h : figureEight p a = figureEight p b) :
    a = 0 ∧ b = 1 / 2 := by
  obtain ⟨h0, h1, -⟩ := figureEight_eq_iff.1 h
  rw [show 4 * π * a = 2 * (2 * π * a) by ring, show 4 * π * b = 2 * (2 * π * b) by ring,
    sin_two_mul, sin_two_mul, ← h0] at h1
  have hc : sin (2 * π * a) * (cos (2 * π * a) - cos (2 * π * b)) = 0 := by linarith
  rcases mul_eq_zero.1 hc with hs | hc
  · have hs' : sin (2 * π * b) = 0 := h0 ▸ hs
    rcases eq_zero_or_half_of_sin_eq_zero ha hs with rfl | rfl <;>
      rcases eq_zero_or_half_of_sin_eq_zero hb hs' with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | norm_num at hab
  · exact absurd (eq_of_sin_cos_eq ha hb h0 (by linarith)) hab.ne

/-- At `p₀ = 0` the loop has exactly one double point, `Φ 0 = Φ (1/2) = 0`, and it is transverse. -/
theorem hasOneTransverseDoublePoint_figureEight {p : Fin 1 → ℝ} (hp : p 0 = 0) :
    HasOneTransverseDoublePoint ℝ³ (figureEight p) := by
  have e1 : 2 * π * 2⁻¹ = π := by ring
  have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
  refine ⟨0, ⟨le_rfl, one_pos⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · refine figureEight_eq_iff.2 ⟨?_, ?_, ?_⟩ <;> simp [e1, e2, hp]
  · rw [figureEight_velocity, figureEight_velocity]
    exact linearIndependent_velocity_crossing p
  · exact fun a ha b hb hab h => figureEight_double_unique ha hb hab h

/-- The `p₀`-velocity of the figure eight at `t`: `∂_{p₀} Φ p t = (0, 0, cos 2πt)`. -/
theorem figureEight_paramVelocity (p : Fin 1 → ℝ) (t : ℝ) :
    loopVelocity (fun s => figureEight (update p 0 s) t) 0 = (!₂[0, 0, cos (2 * π * t)] : ℝ³) := by
  have h : (fun s => figureEight (update p 0 s) t) =
      fun s => !₂[sin (2 * π * t), sin (4 * π * t), s * cos (2 * π * t)] := by
    funext s; simp only [figureEight, update_self]
  have hd := hasDerivAt_vec (hasDerivAt_const (0 : ℝ) (sin (2 * π * t)))
    (hasDerivAt_const (0 : ℝ) (sin (4 * π * t)))
    ((hasDerivAt_id' (0 : ℝ)).mul_const (cos (2 * π * t)))
  rw [one_mul] at hd
  rw [h]
  exact loopVelocity_eq hd

/-- At the double point the two branches and the `p₀`-separation `(0, 0, 2)` are independent. -/
theorem linearIndependent_crossing_param {p : Fin 1 → ℝ} (hp : p 0 = 0) :
    LinearIndependent ℝ ![velocity p 0, velocity p (1 / 2),
      (!₂[0, 0, cos (2 * π * 0)] : ℝ³) - !₂[0, 0, cos (2 * π * (1 / 2))]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : ℝ³ => v 0) hg
  have h1 := congrArg (fun v : ℝ³ => v 1) hg
  have h2 := congrArg (fun v : ℝ³ => v 2) hg
  have e1 : 2 * π * 2⁻¹ = π := by ring
  have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
  simp [Fin.sum_univ_three, velocity, e1, e2, hp] at h0 h1 h2
  have hπ := pi_pos
  intro i; fin_cases i <;> simp <;> nlinarith

/-- The crossing-change cube of the figure-eight singular unknot in the (pL) category of `ℝ³`,
decorated by the vertical field `∂_z`; its double point is `(0, 1/2)`. -/
def figureEightCube : (LoopCategory.pseudoLegendrian ℝ³).ResolutionCube 1 where
  Φ := figureEight
  δ _ := vertical
  admissible :=
    ⟨⟨contDiff_figureEight.contMDiff, isImmersedLoop_figureEight⟩,
      fun p => ⟨⟨isSmoothVectorField_vertical, vertical_ne_zero⟩, fun t => by
        rw [figureEight_velocity]; exact linearIndependent_velocity_vertical p t⟩,
      isSmoothVectorField_vertical.continuous.comp continuous_snd⟩
  dbl _ _ := (0, 1 / 2)
  dbl_mem _ _ _ := ⟨le_rfl, by norm_num, by norm_num⟩
  double_iff p a ha b hb hab := by
    constructor
    · intro h
      by_cases hp : p 0 = 0
      · obtain ⟨rfl, rfl⟩ := figureEight_double_unique ha hb hab h
        exact ⟨0, hp, rfl⟩
      · exact absurd (injOn_figureEight hp ha hb h) hab.ne
    · rintro ⟨i, hi, hd⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      have e1 : 2 * π * 2⁻¹ = π := by ring
      have e2 : 4 * π * 2⁻¹ = 2 * π := by ring
      refine figureEight_eq_iff.2 ⟨?_, ?_, ?_⟩ <;> simp [e1, e2, hi]
  distinct _ i j _ _ hij := absurd (Subsingleton.elim i j) hij
  transverse p i hi := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [figureEight_velocity, figureEight_velocity, figureEight_paramVelocity,
      figureEight_paramVelocity]
    exact linearIndependent_crossing_param hi

/-- The (pL) category of `ℝ³`: knots with a nonsingular vector field on `ℝ³` transverse to them. -/
def pseudoLegendrianR3 : LoopCategory ℝ³ := LoopCategory.pseudoLegendrian ℝ³

theorem stdAlpha_vertical_pos (x : ℝ³) : 0 < stdContactForm.toFun x (vertical x) := by
  show 0 < stdAlpha x (!₂[0, 0, 1] : ℝ³)
  simp [stdAlpha_apply]

/-- The forgetting map `f₁` for the standard contact structure of `ℝ³`: a Legendrian knot `K` goes
to the (pL)-knot `(K, ∂_z)`, `∂_z` positively transverse to `ξ_std = ker (dz - y dx)`. -/
def stdLegendrianToPseudoLegendrian :
    (LoopCategory.legendrian ℝ³ stdContactForm).Hom (LoopCategory.pseudoLegendrian ℝ³) :=
  LoopCategory.Hom.legendrianToPseudoLegendrian stdContactForm vertical
    isSmoothVectorField_vertical stdAlpha_vertical_pos

end QT.Witnesses.Topology.Knot.FiniteType.Legendrian
