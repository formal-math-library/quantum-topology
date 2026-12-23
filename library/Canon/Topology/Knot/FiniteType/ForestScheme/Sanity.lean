import Canon.Topology.Knot.FiniteType.ForestScheme

noncomputable section

open Set Real Metric
open scoped Manifold ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)]
variable {P : LinkPattern 𝓜 M} {o : ManifoldOrientation 𝓜 M} {γ : P.Link}
  {l : ℕ}

/-- A simple forest scheme is a forest scheme. -/
theorem Scheme.IsSimpleForest.isForest {S : Scheme o γ l} (h : S.IsSimpleForest) : S.IsForest :=
  fun i => ⟨(h i).1, fun K => ((h i).2 K).1⟩

/-- A scheme of size `l` has degree at least `l` (every clasper has degree at least one). -/
theorem Scheme.le_degree (S : Scheme o γ l) : l ≤ S.degree := by
  calc l = ∑ _i : Fin l, 1 := by simp
    _ ≤ S.degree := Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _

/-- The empty scheme (size `0`) has degree `0`. -/
theorem Scheme.degree_of_size_zero (S : Scheme o γ 0) : S.degree = 0 := by
  simp [Scheme.degree]

end Clasper

namespace LinkPattern.Link

variable [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)]
variable {P : LinkPattern 𝓜 M} (o : ManifoldOrientation 𝓜 M) (k l : ℕ) (γ₀ : P.Link)

/-- `J^S_{k,l}(γ₀) ⊆ J_{k,l}(γ₀)` (Habiro: ⸢clearly⸣). -/
theorem simpleForestFiltration_le : γ₀.simpleForestFiltration o k l ≤ γ₀.forestFiltration o k l :=
  AddSubgroup.closure_mono fun _ ⟨γ, S, h1, h2, h3, h4⟩ => ⟨γ, S, h1, h2.isForest, h3, h4⟩

/-- `J_{k,l}(γ₀) = 0` for `l > k`: no forest scheme of size `l` has degree `k`. -/
theorem forestFiltration_eq_bot_of_lt (h : k < l) : γ₀.forestFiltration o k l = ⊥ := by
  refine le_bot_iff.1 ((AddSubgroup.closure_le _).2 ?_)
  rintro a ⟨γ, S, -, -, hk, -⟩
  have := S.le_degree
  omega

variable {o k l γ₀} in
/-- `[γ, S] ∈ J_{deg S, l}(γ₀)` for every forest scheme `S` of size `l` for `γ` homotopic to
`γ₀`. -/
theorem bracket_mem_forestFiltration {γ : P.Link} (S : Clasper.Scheme o γ l)
    (hγ : γ.Homotopic γ₀) (hS : S.IsForest) : S.bracket ∈ γ₀.forestFiltration o S.degree l :=
  AddSubgroup.subset_closure ⟨γ, S, hγ, hS, rfl, rfl⟩

end LinkPattern.Link

namespace ParametrizedLink

/-- The Bing pattern is an embedding of two disjoint circles. -/
theorem bingPattern_injective : Function.Injective bingPattern := by
  have same : ∀ (j : Fin 2) (z w : Circle), bingPattern (j, z) = bingPattern (j, w) → z = w := by
    intro j z w h
    simp only [bingPattern, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hre : (z : ℂ).re = (w : ℂ).re := by
      have := Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h2)
      linarith
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have key : ((z : ℂ).im - (w : ℂ).im - 3 * m) * π = 0 := by
      linear_combination (3 / 2 : ℝ) * hm
    have h6 := (mul_eq_zero.1 key).resolve_right pi_ne_zero
    have bz := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    have bw := abs_le.1 ((Complex.abs_im_le_norm w).trans_eq (Circle.norm_coe w))
    have hm0 : m = 0 := by
      have h1' : (m : ℝ) < 1 := by linarith
      have h2' : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast h1'
      have : -1 < m := by exact_mod_cast h2'
      omega
    subst hm0
    exact Circle.ext (Complex.ext hre (by simpa [sub_eq_zero] using h6))
  have cross : ∀ z w : Circle, bingPattern (0, z) ≠ bingPattern (1, w) := by
    intro z w h
    simp only [bingPattern, Prod.mk.injEq, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add, mul_one, pow_zero, pow_one, one_mul] at h
    obtain ⟨h1, h2⟩ := h
    have hz : (z : ℂ).re = 0 := by
      have := congrArg Complex.re h2
      simp at this
      linarith
    have hw : (w : ℂ).re = 0 := by
      have := congrArg Complex.im h2
      simp at this
      linarith
    have nz := Circle.normSq_coe z
    have nw := Circle.normSq_coe w
    rw [Complex.normSq_apply, hz] at nz
    rw [Complex.normSq_apply, hw] at nw
    have hz' : (z : ℂ).im * (z : ℂ).im = 1 := by linarith
    have hw' : (w : ℂ).im * (w : ℂ).im = 1 := by linarith
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have key : (2 * (z : ℂ).im - 2 * (w : ℂ).im - 3 - 6 * m) * π = 0 := by
      linear_combination 3 * hm
    have h6 := (mul_eq_zero.1 key).resolve_right pi_ne_zero
    have h7 : ((6 * m + 3 : ℤ) : ℝ) = 2 * (z : ℂ).im - 2 * (w : ℂ).im := by push_cast; linarith
    rcases mul_self_eq_one_iff.1 hz' with a | a <;> rcases mul_self_eq_one_iff.1 hw' with b | b <;>
      rw [a, b] at h7
    · have : (6 * m + 3 : ℤ) = 2 * 1 - 2 * 1 := by exact_mod_cast h7
      omega
    · have : (6 * m + 3 : ℤ) = 2 * 1 - 2 * (-1) := by exact_mod_cast h7
      omega
    · have : (6 * m + 3 : ℤ) = 2 * (-1) - 2 * 1 := by exact_mod_cast h7
      omega
    · have : (6 * m + 3 : ℤ) = 2 * (-1) - 2 * (-1) := by exact_mod_cast h7
      omega
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl (same i z w h)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (cross z w h).elim
    · exact (cross w z h.symm).elim
    · exact absurd rfl hij

/-- The Bing pattern lies in the interior of the solid torus `S¹ × D²`. -/
theorem bingPattern_mem_ball (p : Fin 2 × Circle) : (bingPattern p).2 ∈ ball (0 : ℂ) 1 := by
  have hb := abs_le.1 ((Complex.abs_re_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe p.2))
  rw [mem_ball_zero_iff]
  simp only [bingPattern, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_lt]
  constructor <;> linarith [hb.1, hb.2]

/-- The components clasp: the first passes through the flat disc
`{(e^{i(π + (2π/3) s sin u)}, (i/2) s cos u) | 0 ≤ s ≤ 1}` bounded by the second. -/
theorem bingPattern_clasp : ∃ s ∈ Icc (0 : ℝ) 1, ∃ z : Circle,
    bingPattern (0, Circle.exp (π / 2)) = (Circle.exp (π + 2 * π / 3 * (s * (z : ℂ).im)),
      Complex.I * ((s * (z : ℂ).re / 2 : ℝ) : ℂ)) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Circle.exp (-(π / 2)), ?_⟩
  have h1 : (Circle.exp (-(π / 2)) : ℂ).im = -1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
  have h2 : (Circle.exp (-(π / 2)) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]
  have h3 : (Circle.exp (π / 2) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have h4 : (Circle.exp (π / 2) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  simp only [bingPattern, h1, h2, h3, h4, Prod.mk.injEq]
  refine ⟨congrArg Circle.exp ?_, by simp⟩
  simp only [Fin.val_zero, Nat.cast_zero]
  ring

open ParametrizedKnot

/-- The flat disc `w ↦ (re w, im w, 0)` as a linear map. -/
def planeDisc : ℂ →L[ℝ] ℝ³ :=
  Complex.reCLM.smulRight !₂[1, 0, 0] + Complex.imCLM.smulRight !₂[0, 1, 0]

lemma planeDisc_apply (w : ℂ) : planeDisc w = !₂[w.re, w.im, 0] := by
  ext i; fin_cases i <;> simp [planeDisc]

/-- The flat unit disc spanning `standardCircle`. -/
def standardDisc : standardCircle.SpanningDisk where
  toFun := planeDisc
  contDiff' := planeDisc.contDiff
  injective_fderiv' w _ a b hab := by
    rw [ContinuousLinearMap.fderiv, planeDisc_apply, planeDisc_apply] at hab
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    simp at h0 h1
    exact Complex.ext h0 h1
  boundary' z := planeDisc_apply z

lemma frameDet_standardDisc (B : ParametrizedKnot) (w : ℂ) (t : ℝ) :
    standardDisc.frameDet B w t = B.velocity t 2 := by
  simp only [SpanningDisk.frameDet, standardDisc, ContinuousLinearMap.fderiv, planeDisc_apply]
  simp [Matrix.det_fin_three]

lemma disc_re {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : -1 ≤ w.re ∧ w.re ≤ 1 :=
  abs_le.1 ((Complex.abs_re_le_norm w).trans (by simpa using hw))

lemma circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- The one-twisted tube `V(z, w) = ((1 + re(zw)/2) z, im(zw)/2)` of radius `½` around
`standardCircle`: the disc coordinate turns once as `z` runs once round the core. -/
def twistedTube (q : Circle × ℂ) : ℝ³ :=
  !₂[(1 + ((q.1 : ℂ) * q.2).re / 2) * (q.1 : ℂ).re, (1 + ((q.1 : ℂ) * q.2).re / 2) * (q.1 : ℂ).im,
    ((q.1 : ℂ) * q.2).im / 2]

lemma twistedTube_exp (t : ℝ) : twistedTube (Circle.exp t, 1) =
    !₂[(1 + cos t / 2) * cos t, (1 + cos t / 2) * sin t, sin t / 2] := by
  simp [twistedTube, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma hasDerivAt_twistedTube (t : ℝ) : HasDerivAt (fun t => twistedTube (Circle.exp t, 1))
    !₂[-sin t / 2 * cos t + (1 + cos t / 2) * -sin t,
      -sin t / 2 * sin t + (1 + cos t / 2) * cos t, cos t / 2] t := by
  simp only [twistedTube_exp]
  have hd : HasDerivAt (fun t => ![(1 + cos t / 2) * cos t, (1 + cos t / 2) * sin t, sin t / 2])
      ![-sin t / 2 * cos t + (1 + cos t / 2) * -sin t,
        -sin t / 2 * sin t + (1 + cos t / 2) * cos t, cos t / 2] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [(((hasDerivAt_cos t).div_const 2).const_add 1).mul (hasDerivAt_cos t),
        (((hasDerivAt_cos t).div_const 2).const_add 1).mul (hasDerivAt_sin t),
        (hasDerivAt_sin t).div_const 2]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

/-- The longitude `V(·, 1)` of the one-twisted tube. -/
def twistedLongitude : ParametrizedKnot where
  toFun z := twistedTube (z, 1)
  injective' z w h := by
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
    simp [twistedTube] at h0 h1 h2
    have hz := circle_sq z; have hw := circle_sq w
    have hre : (z : ℂ).re = (w : ℂ).re := by
      have bz := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
      have bw := abs_le.1 ((Complex.abs_re_le_norm w).trans_eq (Circle.norm_coe w))
      have : ((z : ℂ).re - (w : ℂ).re) * (2 + (z : ℂ).re + (w : ℂ).re) = 0 := by
        linear_combination 2 * h0
      rcases mul_eq_zero.1 this with h | h <;> linarith
    exact Circle.ext (Complex.ext hre h2)
  contDiff' := by
    simp only [twistedTube_exp]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    rw [(hasDerivAt_twistedTube t).deriv]
    intro h
    have h1 : -sin t / 2 * sin t + (1 + cos t / 2) * cos t = 0 := congrArg (· 1) h
    have h2 : cos t / 2 = 0 := congrArg (· 2) h
    have hc : cos t = 0 := by linarith
    rw [hc] at h1
    nlinarith [sin_sq_add_cos_sq t]

lemma twistedLongitude_exp (t : ℝ) : twistedLongitude (Circle.exp t) =
    !₂[(1 + cos t / 2) * cos t, (1 + cos t / 2) * sin t, sin t / 2] :=
  twistedTube_exp t

lemma twistedLongitude_velocity (t : ℝ) : twistedLongitude.velocity t 2 = cos t / 2 := by
  change (deriv (fun t => twistedTube (Circle.exp t, 1)) t) 2 = _
  rw [(hasDerivAt_twistedTube t).deriv]
  simp

lemma twistedLongitude_cos {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) (t : ℝ)
    (ht : standardDisc.toFun w = twistedLongitude (Circle.exp t)) : cos t = -1 ∧ w = -2⁻¹ := by
  rw [twistedLongitude_exp] at ht
  change planeDisc w = _ at ht
  rw [planeDisc_apply] at ht
  have h0 := congrArg (· 0) ht; have h1 := congrArg (· 1) ht; have h2 := congrArg (· 2) ht
  simp at h0 h1 h2
  have hw1 := disc_re hw
  have hs : sin t = 0 := by linarith
  have hc : cos t ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq t
  have hc' : cos t = -1 := by
    have : (cos t - 1) * (cos t + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 this with h | h
    · nlinarith
    · linarith
  refine ⟨hc', Complex.ext ?_ ?_⟩
  · rw [h0, hc']; norm_num
  · rw [h1, hs]; simp

lemma twistedLongitude_intersections :
    standardDisc.intersections twistedLongitude = {-2⁻¹} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, Circle.exp π, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_neg, norm_inv, Complex.norm_ofNat]; norm_num
  · rw [twistedLongitude_exp, cos_pi, sin_pi]
    change _ = planeDisc _
    rw [planeDisc_apply]
    ext i; fin_cases i <;> norm_num
  · rintro w ⟨hw, z, hz⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z  
    exact (twistedLongitude_cos hw t hz.symm).2

lemma twistedLongitude_localSign : standardDisc.localSign twistedLongitude (-2⁻¹) = -1 := by
  have hm : (-2⁻¹ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_neg, norm_inv, Complex.norm_ofNat]; norm_num
  have hneg : ¬ ∃ t, standardDisc.toFun (-2⁻¹) = twistedLongitude (Circle.exp t) ∧
      0 < standardDisc.frameDet twistedLongitude (-2⁻¹) t := by
    rintro ⟨t, ht, hpos⟩
    rw [frameDet_standardDisc, twistedLongitude_velocity, (twistedLongitude_cos hm t ht).1] at hpos
    norm_num at hpos
  have hpos : ∃ t, standardDisc.toFun (-2⁻¹) = twistedLongitude (Circle.exp t) ∧
      standardDisc.frameDet twistedLongitude (-2⁻¹) t < 0 := by
    refine ⟨π, ?_, ?_⟩
    · rw [twistedLongitude_exp, cos_pi, sin_pi]
      change planeDisc _ = _
      rw [planeDisc_apply]
      ext i; fin_cases i <;> norm_num
    · rw [frameDet_standardDisc, twistedLongitude_velocity, cos_pi]
      norm_num
  rw [SpanningDisk.localSign, if_neg hneg, if_pos hpos]

lemma disjoint_standardCircle_twistedLongitude :
    Disjoint (range standardCircle) (range twistedLongitude) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
  rw [twistedLongitude_exp] at hz'
  change _ = !₂[(z : ℂ).re, (z : ℂ).im, 0] at hz'
  have h0 := congrArg (· 0) hz'; have h1 := congrArg (· 1) hz'; have h2 := congrArg (· 2) hz'
  simp at h0 h1 h2
  have hz := circle_sq z
  have hs : sin t = 0 := by linarith
  have hc : cos t ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq t
  rw [← h0, ← h1, hs] at hz
  have : (cos t - 1) * (cos t + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 this with h | h
  · rw [show cos t = 1 by linarith] at hz; norm_num at hz
  · rw [show cos t = -1 by linarith] at hz; norm_num at hz

/-- The longitude of the one-twisted tube links the core once: the flat unit disc meets it once,
at `-½`, negatively. -/
theorem isLinkingNumber_twistedLongitude :
    standardCircle.IsLinkingNumber twistedLongitude (-1) := by
  refine ⟨disjoint_standardCircle_twistedLongitude, standardDisc,
    ⟨by rw [twistedLongitude_intersections]; exact finite_singleton _, fun w hw t ht => ?_⟩, ?_⟩
  · rw [frameDet_standardDisc, twistedLongitude_velocity, (twistedLongitude_cos hw.1 t ht).1]
    norm_num
  · rw [SpanningDisk.intersectionNumber, twistedLongitude_intersections, finsum_mem_singleton,
      twistedLongitude_localSign]

/-- The one-twisted tube around the first component of the Hopf link presents no Bing double: its
longitude has linking number `-1`, not `0`, with the core (given that the linking number of this
pair does not depend on the spanning disc, `IsLinkingNumber.unique`). -/
theorem not_isBingDoubleAlong_twistedTube
    (huniq : ∀ m n : ℤ, standardCircle.IsLinkingNumber twistedLongitude m →
      standardCircle.IsLinkingNumber twistedLongitude n → m = n)
    (L' : ParametrizedLink 3) : ¬ hopf.IsBingDoubleAlong twistedTube 0 L' := by
  rintro ⟨-, -, -, -, ⟨K, K', hK, hK', hlk⟩, -⟩
  obtain rfl : K = standardCircle := DFunLike.coe_injective hK
  obtain rfl : K' = twistedLongitude := DFunLike.coe_injective hK'
  exact absurd (huniq _ _ hlk isLinkingNumber_twistedLongitude) (by norm_num)

/-- The untwisted tube `V(z, w) = ((1 + re w/2) z, im w/2)` of radius `½` around
`standardCircle`. -/
def hopfTube (q : Circle × ℂ) : ℝ³ :=
  !₂[(1 + q.2.re / 2) * (q.1 : ℂ).re, (1 + q.2.re / 2) * (q.1 : ℂ).im, q.2.im / 2]

lemma hopfTube_exp_one (t : ℝ) :
    hopfTube (Circle.exp t, 1) = !₂[3 / 2 * cos t, 3 / 2 * sin t, 0] := by
  ext i; fin_cases i <;> simp [hopfTube, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> norm_num

/-- The longitude `V(·, 1)` of the untwisted tube, the plane circle of radius `3/2`. -/
def hopfLongitude : ParametrizedKnot where
  toFun z := hopfTube (z, 1)
  injective' z w h := by
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp [hopfTube] at h0 h1
    exact Circle.ext (Complex.ext (h0.resolve_right (by norm_num))
      (h1.resolve_right (by norm_num)))
  contDiff' := by
    simp only [hopfTube_exp_one]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [hopfTube_exp_one]
    have hd : HasDerivAt (fun t => ![3 / 2 * cos t, 3 / 2 * sin t, 0])
        ![3 / 2 * -sin t, 3 / 2 * cos t, 0] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [(hasDerivAt_cos t).const_mul _, (hasDerivAt_sin t).const_mul _,
          hasDerivAt_const t (0 : ℝ)]
    have hd' : HasDerivAt (fun t => !₂[3 / 2 * cos t, 3 / 2 * sin t, 0])
        !₂[3 / 2 * -sin t, 3 / 2 * cos t, 0] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h
    have h0 : 3 / 2 * -sin t = 0 := congrArg (· 0) h
    have h1 : 3 / 2 * cos t = 0 := congrArg (· 1) h
    nlinarith [sin_sq_add_cos_sq t]

lemma standardDisc_ne_hopfLongitude {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) (z : Circle) :
    standardDisc.toFun w ≠ hopfLongitude z := by
  intro h
  change planeDisc w = hopfTube (z, 1) at h
  rw [planeDisc_apply] at h
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  simp [hopfTube] at h0 h1
  have hz := circle_sq z
  have hw' : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have : ‖w‖ ≤ 1 := by simpa using hw
    nlinarith [norm_nonneg w]
  rw [h0, h1] at hw'
  nlinarith

/-- The longitude of the untwisted tube has linking number `0` with the core: the flat unit disc
misses it. -/
theorem isLinkingNumber_hopfLongitude : standardCircle.IsLinkingNumber hopfLongitude 0 := by
  have he : standardDisc.intersections hopfLongitude = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun w ⟨hw, z, hz⟩ => standardDisc_ne_hopfLongitude hw z hz.symm
  refine ⟨?_, standardDisc, ⟨by rw [he]; exact finite_empty, fun w hw => by simp [he] at hw⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact standardDisc_ne_hopfLongitude (w := z) (by simp [Circle.norm_coe]) z'
      (hz'.trans (standardDisc.boundary' z).symm).symm
  · rw [SpanningDisk.intersectionNumber, he, finsum_mem_empty]

lemma bingPattern_exp (a : Fin 2) (t : ℝ) : bingPattern (a, Circle.exp t) =
    (Circle.exp (π * (a : ℕ) + 2 * π / 3 * sin t),
      Complex.I ^ (a : ℕ) * ((cos t / 2 : ℝ) : ℂ)) := by
  simp only [bingPattern, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma hopfTube_bing₀ (t : ℝ) : hopfTube (bingPattern (0, Circle.exp t)) =
    !₂[(1 + cos t / 4) * cos (2 * π / 3 * sin t), (1 + cos t / 4) * sin (2 * π / 3 * sin t),
      0] := by
  rw [bingPattern_exp]
  ext i; fin_cases i <;>
    simp only [hopfTube, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma hopfTube_bing₁ (t : ℝ) : hopfTube (bingPattern (1, Circle.exp t)) =
    !₂[cos (π + 2 * π / 3 * sin t), sin (π + 2 * π / 3 * sin t), cos t / 4] := by
  rw [bingPattern_exp]
  ext i; fin_cases i <;>
    simp only [hopfTube, Fin.val_one, Nat.cast_one, mul_one, pow_one, Complex.I_mul_re,
      Complex.I_mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_div, add_zero, one_mul,
      PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma hopfTube_injOn : InjOn hopfTube (univ ×ˢ closedBall 0 1) := by
  rintro ⟨z, w⟩ ⟨-, hw⟩ ⟨z', w'⟩ ⟨-, hw'⟩ h
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
  simp only [hopfTube, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have hA : 0 < 1 + w.re / 2 := by linarith [(disc_re hw).1]
  have hB : 0 < 1 + w'.re / 2 := by linarith [(disc_re hw').1]
  have hsq : (1 + w.re / 2) ^ 2 = (1 + w'.re / 2) ^ 2 := by
    have hz := circle_sq z; have hz' := circle_sq z'
    linear_combination ((1 + w.re / 2) * (z : ℂ).re + (1 + w'.re / 2) * (z' : ℂ).re) * h0 +
      ((1 + w.re / 2) * (z : ℂ).im + (1 + w'.re / 2) * (z' : ℂ).im) * h1 +
      - (1 + w.re / 2) ^ 2 * hz + (1 + w'.re / 2) ^ 2 * hz'
  have hAB := (pow_left_inj₀ hA.le hB.le two_ne_zero).1 hsq
  rw [← hAB] at h0 h1
  have hre : w.re = w'.re := by linarith
  exact Prod.ext (Circle.ext (Complex.ext (mul_left_cancel₀ hA.ne' h0)
    (mul_left_cancel₀ hA.ne' h1))) (Complex.ext hre (by linarith))

lemma hopfTube_ne_hopfPartner {q : Circle × ℂ} (hq : q ∈ univ ×ˢ closedBall (0 : ℂ) 1)
    (z : Circle) : hopfTube q ≠ hopfPartner z := by
  obtain ⟨ζ, w⟩ := q
  intro h
  change _ = !₂[1 + (z : ℂ).re, 0, (z : ℂ).im] at h
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
  simp only [hopfTube, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have hw := hq.2
  have hw' : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have : ‖w‖ ≤ 1 := by simpa using hw
    nlinarith [norm_nonneg w]
  have hA : 0 < 1 + w.re / 2 := by linarith [(disc_re hw).1]
  have hζ : (ζ : ℂ).im = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  have hζ2 : (ζ : ℂ).re ^ 2 = 1 := by have := circle_sq ζ; rw [hζ] at this; linarith
  have hz := circle_sq z
  have hzre := disc_re (w := (z : ℂ)) (by simp [Circle.norm_coe])
  have : ((ζ : ℂ).re - 1) * ((ζ : ℂ).re + 1) = 0 := by linear_combination hζ2
  rcases mul_eq_zero.1 this with h | h
  · rw [show (ζ : ℂ).re = 1 by linarith] at h0
    rw [show (z : ℂ).re = w.re / 2 by linarith, ← h2] at hz
    nlinarith
  · rw [show (ζ : ℂ).re = -1 by linarith] at h0
    nlinarith

lemma hopfTube_bing_inj {a b : Fin 2} {z w : Circle}
    (h : hopfTube (bingPattern (a, z)) = hopfTube (bingPattern (b, w))) : (a, z) = (b, w) :=
  bingPattern_injective (hopfTube_injOn
    ⟨mem_univ _, ball_subset_closedBall (bingPattern_mem_ball _)⟩
    ⟨mem_univ _, ball_subset_closedBall (bingPattern_mem_ball _)⟩ h)

lemma hopfTube_bing_ne (a : Fin 2) (z w : Circle) :
    hopfTube (bingPattern (a, z)) ≠ hopfPartner w :=
  hopfTube_ne_hopfPartner ⟨mem_univ _, ball_subset_closedBall (bingPattern_mem_ball _)⟩ w

/-- The first Bing component `V ∘ bingPattern(0, ·)` in the untwisted tube. -/
def hopfBing₀ : ParametrizedKnot where
  toFun z := hopfTube (bingPattern (0, z))
  injective' z w h := (Prod.mk.inj (hopfTube_bing_inj h)).2
  contDiff' := by
    simp only [hopfTube_bing₀]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [hopfTube_bing₀]
    set θ' := 2 * π / 3 * cos t
    have hθ : HasDerivAt (fun t => 2 * π / 3 * sin t) θ' t := (hasDerivAt_sin t).const_mul _
    have hr : HasDerivAt (fun t => 1 + cos t / 4) (-sin t / 4) t :=
      ((hasDerivAt_cos t).div_const 4).const_add 1
    have hd : HasDerivAt (fun t => ![(1 + cos t / 4) * cos (2 * π / 3 * sin t),
        (1 + cos t / 4) * sin (2 * π / 3 * sin t), 0])
        ![-sin t / 4 * cos (2 * π / 3 * sin t) + (1 + cos t / 4) * (-sin (2 * π / 3 * sin t) * θ'),
          -sin t / 4 * sin (2 * π / 3 * sin t) + (1 + cos t / 4) * (cos (2 * π / 3 * sin t) * θ'),
          0] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [hr.mul hθ.cos, hr.mul hθ.sin, hasDerivAt_const t (0 : ℝ)]
    have hd' : HasDerivAt (fun t => !₂[(1 + cos t / 4) * cos (2 * π / 3 * sin t),
        (1 + cos t / 4) * sin (2 * π / 3 * sin t), 0])
        !₂[-sin t / 4 * cos (2 * π / 3 * sin t) + (1 + cos t / 4) * (-sin (2 * π / 3 * sin t) * θ'),
          -sin t / 4 * sin (2 * π / 3 * sin t) + (1 + cos t / 4) * (cos (2 * π / 3 * sin t) * θ'),
          0] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h
    have hx : -sin t / 4 * cos (2 * π / 3 * sin t) +
        (1 + cos t / 4) * (-sin (2 * π / 3 * sin t) * θ') = 0 := congrArg (· 0) h
    have hy : -sin t / 4 * sin (2 * π / 3 * sin t) +
        (1 + cos t / 4) * (cos (2 * π / 3 * sin t) * θ') = 0 := congrArg (· 1) h
    set c := cos (2 * π / 3 * sin t)
    set s := sin (2 * π / 3 * sin t)
    have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    set a := -sin t / 4
    set R := (1 + cos t / 4) * θ'
    have key : a ^ 2 + R ^ 2 = 0 := by
      linear_combination (a * c - R * s) * hx + (a * s + R * c) * hy - (a ^ 2 + R ^ 2) * hcs
    have ha : a = 0 := by nlinarith
    have hR : R = 0 := by nlinarith
    have hs : sin t = 0 := by simp only [a] at ha; linarith
    have hc1 : 0 < 1 + cos t / 4 := by linarith [neg_one_le_cos t]
    have hc : cos t = 0 := by
      rcases mul_eq_zero.1 hR with h | h
      · linarith
      · simp only [θ', mul_eq_zero] at h
        rcases h with h | h
        · exact absurd h (by positivity)
        · exact h
    nlinarith [sin_sq_add_cos_sq t]

/-- The second Bing component `V ∘ bingPattern(1, ·)` in the untwisted tube. -/
def hopfBing₁ : ParametrizedKnot where
  toFun z := hopfTube (bingPattern (1, z))
  injective' z w h := (Prod.mk.inj (hopfTube_bing_inj h)).2
  contDiff' := by
    simp only [hopfTube_bing₁]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [hopfTube_bing₁]
    set θ' := 2 * π / 3 * cos t
    have hθ : HasDerivAt (fun t => π + 2 * π / 3 * sin t) θ' t :=
      ((hasDerivAt_sin t).const_mul _).const_add π
    have hd : HasDerivAt (fun t => ![cos (π + 2 * π / 3 * sin t), sin (π + 2 * π / 3 * sin t),
        cos t / 4])
        ![-sin (π + 2 * π / 3 * sin t) * θ', cos (π + 2 * π / 3 * sin t) * θ', -sin t / 4] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [hθ.cos, hθ.sin, (hasDerivAt_cos t).div_const 4]
    have hd' : HasDerivAt (fun t => !₂[cos (π + 2 * π / 3 * sin t), sin (π + 2 * π / 3 * sin t),
        cos t / 4])
        !₂[-sin (π + 2 * π / 3 * sin t) * θ', cos (π + 2 * π / 3 * sin t) * θ', -sin t / 4] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h
    have hx : -sin (π + 2 * π / 3 * sin t) * θ' = 0 := congrArg (· 0) h
    have hy : cos (π + 2 * π / 3 * sin t) * θ' = 0 := congrArg (· 1) h
    have hz : -sin t / 4 = 0 := congrArg (· 2) h
    have hcs := sin_sq_add_cos_sq (π + 2 * π / 3 * sin t)
    have hθ0 : θ' = 0 := by
      have : θ' ^ 2 = 0 := by
        linear_combination (-sin (π + 2 * π / 3 * sin t) * θ') * hx +
          (cos (π + 2 * π / 3 * sin t) * θ') * hy - θ' ^ 2 * hcs
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hc : cos t = 0 := by
      simp only [θ', mul_eq_zero] at hθ0
      rcases hθ0 with h | h
      · exact absurd h (by positivity)
      · exact h
    nlinarith [sin_sq_add_cos_sq t]

/-- A Bing double of the Hopf link at its first component: the two Bing components in the
untwisted tube `hopfTube`, with `hopfPartner` as the middle component. -/
def hopfBingDouble : ParametrizedLink 3 where
  toFun p := (![hopfBing₀, hopfPartner, hopfBing₁] p.1 : ParametrizedKnot) p.2
  injective' := by
    rintro ⟨i, z⟩ ⟨j, w⟩ hzw
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hzw
    · exact Prod.ext rfl (hopfBing₀.injective' hzw)
    · exact absurd hzw (hopfTube_bing_ne 0 z w)
    · exact absurd (Prod.mk.inj (hopfTube_bing_inj hzw)).1 (by decide)
    · exact absurd hzw.symm (hopfTube_bing_ne 0 w z)
    · exact Prod.ext rfl (hopfPartner.injective' hzw)
    · exact absurd hzw.symm (hopfTube_bing_ne 1 w z)
    · exact absurd (Prod.mk.inj (hopfTube_bing_inj hzw)).1 (by decide)
    · exact absurd hzw (hopfTube_bing_ne 1 z w)
    · exact Prod.ext rfl (hopfBing₁.injective' hzw)
  contDiff' i := by
    fin_cases i
    exacts [hopfBing₀.contDiff', hopfPartner.contDiff', hopfBing₁.contDiff']
  deriv_ne_zero' i t := by
    fin_cases i
    exacts [hopfBing₀.deriv_ne_zero' t, hopfPartner.deriv_ne_zero' t, hopfBing₁.deriv_ne_zero' t]

/-- `hopfBingDouble` is the Bing double of the Hopf link at its first component along the untwisted
tube `hopfTube`. -/
theorem isBingDoubleAlong_hopfTube : hopf.IsBingDoubleAlong hopfTube 0 hopfBingDouble := by
  refine ⟨?_, hopfTube_injOn, fun z => ?_, fun i hi z q hq => ?_,
    ⟨standardCircle, hopfLongitude, rfl, rfl, isLinkingNumber_hopfLongitude⟩,
    fun i hi z => ?_, fun z => ⟨rfl, rfl⟩⟩
  · refine Continuous.continuousOn ?_
    unfold hopfTube
    fun_prop
  · change _ = !₂[(z : ℂ).re, (z : ℂ).im, 0]
    ext i; fin_cases i <;> simp [hopfTube]
  · fin_cases i
    · exact absurd rfl hi
    · exact hopfTube_ne_hopfPartner hq z
  · fin_cases i
    · exact absurd rfl hi
    · rfl

/-- The Bing double of the Hopf link at a component exists (`L₃`, the Borromean rings): the
predicate is inhabited. -/
theorem exists_isBingDouble_hopf : ∃ L', hopf.IsBingDouble 0 L' :=
  ⟨hopfBingDouble, hopfTube, isBingDoubleAlong_hopfTube⟩

lemma li12 : LinearIndependent ℝ ![(!₂[1, 0, 0] : ℝ³), (!₂[0, 1, 0] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  simp at h0 h1
  exact ⟨by linarith, by linarith⟩

lemma li13 : LinearIndependent ℝ ![(!₂[1, 0, 0] : ℝ³), (!₂[0, 0, 1] : ℝ³)] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
  simp at h0 h2
  exact ⟨by linarith, by linarith⟩

end ParametrizedLink

end

namespace ParametrizedKnot

open Real

/-- The partner circle `(1 + cos t, 0, sin t)` of the Hopf link at `t = 0` and at `t = π/2`,
from Habiro's formula: `(2, 0, 0)` and `(1, 0, 1)`. A constant, the zero map or
the plane circle `(cos t, sin t, 0)` would give other points.
Catalogue: qt-def-bing-double. -/
theorem hopfPartner_values :
    hopfPartner 1 = !₂[2, 0, 0] ∧ hopfPartner (Circle.exp (π / 2)) = !₂[1, 0, 1] := by
  constructor
  · change !₂[1 + ((1 : Circle) : ℂ).re, 0, ((1 : Circle) : ℂ).im] = _
    ext i; fin_cases i <;> simp; norm_num
  · change !₂[1 + ((Circle.exp (π / 2) : Circle) : ℂ).re, 0,
      ((Circle.exp (π / 2) : Circle) : ℂ).im] = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi_div_two,
      sin_pi_div_two, add_zero]

end ParametrizedKnot

namespace ParametrizedLink

open ParametrizedKnot Real

/-- The two components of the Hopf link at the parameter `t = π/2`: the plane
circle `(cos t, sin t, 0)` passes `(0, 1, 0)`, the partner `(1 + cos t, 0, sin t)` passes
`(1, 0, 1)`. A link with its components swapped, or both equal, would fail one of the two.
Catalogue: qt-def-bing-double. -/
theorem hopf_component_values :
    hopf.toFun (0, Circle.exp (π / 2)) = !₂[0, 1, 0] ∧
      hopf.toFun (1, Circle.exp (π / 2)) = !₂[1, 0, 1] := by
  constructor
  · change !₂[((Circle.exp (π / 2) : Circle) : ℂ).re, ((Circle.exp (π / 2) : Circle) : ℂ).im,
      0] = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi_div_two,
      sin_pi_div_two]
  · exact hopfPartner_values.2

/-- The Bing pattern at three explicit points, from the formula
`(e^{i(π a + (2π/3) sin t)}, i^a (cos t)/2)`: at `(0, 1)` it is `(1, ½)`, at `(1, 1)` it is
`(-1, i/2)` (the second ellipse, turned by `π`, in the plane `Re w = 0`), and at
`(0, e^{iπ/2})` its first coordinate is `e^{2πi/3}`, the end of an arc of length `4π/3`. A
pattern with arcs of other length, or without the turn between its two components, fails.
Catalogue: qt-def-bing-double. -/
theorem bingPattern_values :
    ((bingPattern (0, 1)).1 : ℂ) = 1 ∧ (bingPattern (0, 1)).2 = 1 / 2 ∧
      ((bingPattern (1, 1)).1 : ℂ) = -1 ∧ (bingPattern (1, 1)).2 = Complex.I / 2 ∧
      (bingPattern (0, Circle.exp (π / 2))).1 = Circle.exp (2 * π / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bingPattern]
  · simp [bingPattern]
  · simp [bingPattern, Circle.coe_exp, Complex.exp_pi_mul_I]
  · simp [bingPattern, div_eq_mul_inv]
  · simp only [bingPattern, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_two]
    congr 1
    simp

/-- Along the untwisted tube `hopfTube` about the plane circle, `hopfBingDouble` is the Bing double
of the Hopf link at its first component; at the second component it is not, since the core
`V(z, 0)` of that tube is the plane circle, which passes `(1, 0, 0)` at `z = 1`, while the second
component passes `(2, 0, 0)` there. A definition that ignored the core condition would pass both.
Catalogue: qt-def-bing-double. -/
theorem isBingDoubleAlong_hopfTube_zero_not_one :
    hopf.IsBingDoubleAlong hopfTube 0 hopfBingDouble ∧
      ¬ hopf.IsBingDoubleAlong hopfTube 1 hopfBingDouble := by
  refine ⟨isBingDoubleAlong_hopfTube, ?_⟩
  rintro ⟨-, -, hcore, -⟩
  have h := hcore 1
  change hopfTube (1, 0) = !₂[1 + ((1 : Circle) : ℂ).re, 0, ((1 : Circle) : ℂ).im] at h
  have h0 := congrArg (· 0) h
  simp [hopfTube] at h0

/-- `hopfBingDouble` is a Bing double of the Hopf link at its first component, and it is not a Bing
double of the Hopf link at its second component along any solid torus: that would keep the first
component, the plane circle through `(1, 0, 0)` at `z = 1`, while the first component of
`hopfBingDouble` passes `(5/4, 0, 0)` there (`bingPattern (0, 1) = (1, ½)`, so
`hopfTube` gives `(1 + ¼) · 1`). A definition that left the other components free would pass both.
Catalogue: qt-def-bing-double. -/
theorem isBingDouble_hopf_zero_not_one :
    hopf.IsBingDouble 0 hopfBingDouble ∧ ¬ hopf.IsBingDouble 1 hopfBingDouble := by
  refine ⟨⟨hopfTube, isBingDoubleAlong_hopfTube⟩, ?_⟩
  rintro ⟨V, -, -, -, -, -, hkeep, -⟩
  have h := hkeep 0 (by decide) 1
  change hopfTube (bingPattern (0, 1)) = standardCircle 1 at h
  rw [← Circle.exp_zero, hopfTube_bing₀] at h
  change _ = !₂[((Circle.exp 0 : Circle) : ℂ).re, ((Circle.exp 0 : Circle) : ℂ).im, 0] at h
  have h0 := congrArg (· 0) h
  simp at h0

end ParametrizedLink

namespace ParametrizedLink

open ParametrizedKnot Real Set Metric

/-- The third coordinate of the velocity of `hopfPartner` at `e^{it}` is `cos t`. -/
lemma hopfPartner_velocity (t : ℝ) : hopfPartner.velocity t 2 = cos t := by
  have hd : HasDerivAt (fun t => ![1 + cos t, 0, sin t]) ![-sin t, 0, cos t] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [(hasDerivAt_cos t).const_add 1, hasDerivAt_const t (0 : ℝ), hasDerivAt_sin t]
  have hd' : HasDerivAt (fun t => !₂[1 + cos t, 0, sin t]) !₂[-sin t, 0, cos t] t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun t => hopfPartner (Circle.exp t)) = fun t => !₂[1 + cos t, 0, sin t] := by
    funext s
    change !₂[1 + ((Circle.exp s : Circle) : ℂ).re, 0, ((Circle.exp s : Circle) : ℂ).im] = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  change deriv (fun t => hopfPartner (Circle.exp t)) t 2 = cos t
  rw [he, hd'.deriv]
  simp

/-- The third coordinate of the velocity of `hopfPartner'` at `e^{it}` is `-cos t`. -/
lemma hopfPartner'_velocity (t : ℝ) : hopfPartner'.velocity t 2 = -cos t := by
  have hd : HasDerivAt (fun t => ![1 + cos t, 0, -sin t]) ![-sin t, 0, -cos t] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [(hasDerivAt_cos t).const_add 1, hasDerivAt_const t (0 : ℝ),
        (hasDerivAt_sin t).neg]
  have hd' : HasDerivAt (fun t => !₂[1 + cos t, 0, -sin t]) !₂[-sin t, 0, -cos t] t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun t => hopfPartner' (Circle.exp t)) = fun t => !₂[1 + cos t, 0, -sin t] := by
    funext s
    change !₂[1 + ((Circle.exp s : Circle) : ℂ).re, 0, -((Circle.exp s : Circle) : ℂ).im] = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  change deriv (fun t => hopfPartner' (Circle.exp t)) t 2 = -cos t
  rw [he, hd'.deriv]
  simp

/-- A point `w` of the closed unit disc with `w = 1 + cos t` and `sin t = 0` is the centre, and
`cos t = -1`: the flat disc meets the partner circle of either sign at its centre alone. -/
lemma partner_cos {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {t : ℝ} (hre : w.re = 1 + cos t)
    (him : w.im = 0) (hs : sin t = 0) : cos t = -1 ∧ w = 0 := by
  have hw1 := disc_re hw
  have hc : cos t ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq t
  have hc' : cos t = -1 := by
    have : (cos t - 1) * (cos t + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  exact ⟨hc', Complex.ext (by simp [hre, hc']) (by simp [him])⟩

/-- The linking number of the plane circle with the partner circle `(1 + cos t, 0, sin t)`
of `hopf` is `-1`: the flat unit disc meets the partner once, at its centre (`t = π`), where the
partner runs downwards. A partner of the other sign would count `+1`.
Catalogue: qt-def-bing-double. -/
theorem isLinkingNumber_hopfPartner : standardCircle.IsLinkingNumber hopfPartner (-1) := by
  have key : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t,
      standardDisc.toFun w = hopfPartner (Circle.exp t) → cos t = -1 ∧ w = 0 := by
    intro w hw t ht
    change planeDisc w =
      !₂[1 + ((Circle.exp t : Circle) : ℂ).re, 0, ((Circle.exp t : Circle) : ℂ).im] at ht
    rw [planeDisc_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at ht
    have h0 := congrArg (· 0) ht; have h1 := congrArg (· 1) ht; have h2 := congrArg (· 2) ht
    simp at h0 h1 h2
    exact partner_cos hw (by linarith) (by linarith) (by linarith)
  have hat : standardDisc.toFun 0 = hopfPartner (Circle.exp π) := by
    change planeDisc 0 =
      !₂[1 + ((Circle.exp π : Circle) : ℂ).re, 0, ((Circle.exp π : Circle) : ℂ).im]
    rw [planeDisc_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, cos_pi, sin_pi]
    ext i; fin_cases i <;> norm_num
  have hint : standardDisc.intersections hopfPartner = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, Circle.exp π, hat.symm⟩, ?_⟩
    rintro w ⟨hw, z, hz⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (key w hw t hz.symm).2
  have hsign : standardDisc.localSign hopfPartner 0 = -1 := by
    have hneg : ¬ ∃ t, standardDisc.toFun 0 = hopfPartner (Circle.exp t) ∧
        0 < standardDisc.frameDet hopfPartner 0 t := by
      rintro ⟨t, ht, hpos⟩
      rw [frameDet_standardDisc, hopfPartner_velocity, (key 0 (by simp) t ht).1] at hpos
      norm_num at hpos
    have hpos : ∃ t, standardDisc.toFun 0 = hopfPartner (Circle.exp t) ∧
        standardDisc.frameDet hopfPartner 0 t < 0 := by
      refine ⟨π, hat, ?_⟩
      rw [frameDet_standardDisc, hopfPartner_velocity, cos_pi]
      norm_num
    rw [SpanningDisk.localSign, if_neg hneg, if_pos hpos]
  refine ⟨?_, standardDisc, ⟨by rw [hint]; exact finite_singleton _, fun w hw t ht => ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    exact Circle.coe_ne_zero z (key z (by simp [Circle.norm_coe]) t
      ((standardDisc.boundary' z).trans hz'.symm)).2
  · rw [frameDet_standardDisc, hopfPartner_velocity, (key w hw.1 t ht).1]
    norm_num
  · rw [SpanningDisk.intersectionNumber, hint, finsum_mem_singleton, hsign]

/-- The linking number of the plane circle with the partner circle `(1 + cos t, 0, -sin t)`
of `hopf'` is `+1`: the flat unit disc meets the partner once, at its centre (`t = π`), where the
partner runs upwards. The partner of `hopf` counts `-1`.
Catalogue: qt-def-bing-double. -/
theorem isLinkingNumber_hopfPartner' : standardCircle.IsLinkingNumber hopfPartner' 1 := by
  have key : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t,
      standardDisc.toFun w = hopfPartner' (Circle.exp t) → cos t = -1 ∧ w = 0 := by
    intro w hw t ht
    change planeDisc w =
      !₂[1 + ((Circle.exp t : Circle) : ℂ).re, 0, -((Circle.exp t : Circle) : ℂ).im] at ht
    rw [planeDisc_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at ht
    have h0 := congrArg (· 0) ht; have h1 := congrArg (· 1) ht; have h2 := congrArg (· 2) ht
    simp at h0 h1 h2
    exact partner_cos hw (by linarith) (by linarith) (by linarith)
  have hat : standardDisc.toFun 0 = hopfPartner' (Circle.exp π) := by
    change planeDisc 0 =
      !₂[1 + ((Circle.exp π : Circle) : ℂ).re, 0, -((Circle.exp π : Circle) : ℂ).im]
    rw [planeDisc_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, cos_pi, sin_pi]
    ext i; fin_cases i <;> norm_num
  have hint : standardDisc.intersections hopfPartner' = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, Circle.exp π, hat.symm⟩, ?_⟩
    rintro w ⟨hw, z, hz⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (key w hw t hz.symm).2
  have hsign : standardDisc.localSign hopfPartner' 0 = 1 := by
    have hpos : ∃ t, standardDisc.toFun 0 = hopfPartner' (Circle.exp t) ∧
        0 < standardDisc.frameDet hopfPartner' 0 t := by
      refine ⟨π, hat, ?_⟩
      rw [frameDet_standardDisc, hopfPartner'_velocity, cos_pi]
      norm_num
    rw [SpanningDisk.localSign, if_pos hpos]
  refine ⟨?_, standardDisc, ⟨by rw [hint]; exact finite_singleton _, fun w hw t ht => ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    exact Circle.coe_ne_zero z (key z (by simp [Circle.norm_coe]) t
      ((standardDisc.boundary' z).trans hz'.symm)).2
  · rw [frameDet_standardDisc, hopfPartner'_velocity, (key w hw.1 t ht).1]
    norm_num
  · rw [SpanningDisk.intersectionNumber, hint, finsum_mem_singleton, hsign]

end ParametrizedLink
