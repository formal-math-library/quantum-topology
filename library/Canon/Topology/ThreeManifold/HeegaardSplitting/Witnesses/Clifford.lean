import Canon.Topology.ThreeManifold.HeegaardSplitting.Witnesses.SolidTorus

/-!
# The genus one Heegaard splitting of the 3-sphere

The unit sphere of `ℝ⁴ = ℂ²` is cut along the Clifford torus `x₀² + x₁² = x₂² + x₃² = 1/2` into
the two solid tori `x₀² + x₁² ≤ 1/2` and `x₂² + x₃² ≤ 1/2`. The meridian disc of the first is
the disc of the first two coordinates and its core circle turns in the last two; for the second
the roles are exchanged. So the gluing exchanges meridian and longitude, and the splitting is
not the double of a solid torus.
-/

noncomputable section

open Set Metric

namespace HeegaardSplitting.GenusOne

/-- Euclidean four-space, whose unit sphere is the 3-sphere. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : E4) 1


/-- The square of the norm of a point of `ℝ⁴` in coordinates. -/
lemma norm_sq_four (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The squares of the coordinates of a point of the 3-sphere add up to one. -/
lemma sum_sq_eq_one (x : S3) :
    (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = 1 := by
  rw [← norm_sq_four, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The first solid torus of the 3-sphere: the points with `x₀² + x₁² ≤ 1/2`. -/
def cliffordInner : Set S3 := {x | (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2}

/-- The second solid torus of the 3-sphere: the points with `x₂² + x₃² ≤ 1/2`. -/
def cliffordOuter : Set S3 := {x | (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ 1 / 2}

/-- The meridian disc coordinate `√2 (x₀ + i x₁)` of a point of the first solid torus. -/
def discCoord (x : E4) : ℂ := (√2 * x 0 : ℝ) + (√2 * x 1 : ℝ) * Complex.I

/-- The core circle coordinate `(x₂ + i x₃) / |x₂ + i x₃|` of a point of the first solid
torus. -/
def circleCoord (x : E4) : ℂ :=
  (x 2 / √(x 2 ^ 2 + x 3 ^ 2) : ℝ) + (x 3 / √(x 2 ^ 2 + x 3 ^ 2) : ℝ) * Complex.I

/-- The point of `ℝ⁴` with meridian disc coordinate `z` and core circle coordinate `u`. -/
def cliffordPoint (z u : ℂ) : E4 :=
  WithLp.toLp 2 ![z.re / √2, z.im / √2, √(1 - ‖z‖ ^ 2 / 2) * u.re, √(1 - ‖z‖ ^ 2 / 2) * u.im]

/-- The real part of the meridian disc coordinate. -/
lemma discCoord_re (x : E4) : (discCoord x).re = √2 * x 0 := by simp [discCoord]

/-- The imaginary part of the meridian disc coordinate. -/
lemma discCoord_im (x : E4) : (discCoord x).im = √2 * x 1 := by simp [discCoord]

/-- The real part of the core circle coordinate. -/
lemma circleCoord_re (x : E4) : (circleCoord x).re = x 2 / √(x 2 ^ 2 + x 3 ^ 2) := by
  simp [circleCoord]

/-- The imaginary part of the core circle coordinate. -/
lemma circleCoord_im (x : E4) : (circleCoord x).im = x 3 / √(x 2 ^ 2 + x 3 ^ 2) := by
  simp [circleCoord]

/-- The squared norm of the meridian disc coordinate is `2 (x₀² + x₁²)`. -/
lemma sq_norm_discCoord (x : E4) : ‖discCoord x‖ ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, discCoord_re, discCoord_im]
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- On the first solid torus the meridian disc coordinate lies in the closed unit disc. -/
lemma norm_discCoord_le {x : S3} (hx : x ∈ cliffordInner) : ‖discCoord x‖ ≤ 1 := by
  have h := sq_norm_discCoord (x : E4)
  have hx' : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2 := hx
  nlinarith [norm_nonneg (discCoord (x : E4))]

/-- On the first solid torus the meridian disc coordinate has norm one exactly on the second
solid torus, that is, on the Clifford torus. -/
lemma norm_discCoord_eq_one_iff {x : S3} (hx : x ∈ cliffordInner) :
    ‖discCoord x‖ = 1 ↔ x ∈ cliffordOuter := by
  have h := sq_norm_discCoord (x : E4)
  have hx' : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2 := hx
  have hs := sum_sq_eq_one x
  change _ ↔ (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ 1 / 2
  constructor
  · intro h1
    rw [h1] at h
    linarith
  · intro h1
    have h2 : ‖discCoord (x : E4)‖ ^ 2 = 1 := by rw [h]; linarith
    nlinarith [norm_nonneg (discCoord (x : E4))]

/-- On the first solid torus `x₂² + x₃²` is at least `1/2`. -/
lemma half_le_sq {x : S3} (hx : x ∈ cliffordInner) :
    1 / 2 ≤ (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 := by
  have hx' : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2 := hx
  have hs := sum_sq_eq_one x
  linarith

/-- On the first solid torus the last two coordinates do not both vanish. -/
lemma sqrt_pos_of_inner {x : S3} (hx : x ∈ cliffordInner) :
    0 < √((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) :=
  Real.sqrt_pos.2 (by linarith [half_le_sq hx])

/-- On the first solid torus the core circle coordinate has norm one. -/
lemma norm_circleCoord {x : S3} (hx : x ∈ cliffordInner) : ‖circleCoord x‖ = 1 := by
  have hρ := sqrt_pos_of_inner hx
  have h1 : ‖circleCoord (x : E4)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, circleCoord_re, circleCoord_im]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (circleCoord (x : E4))]

/-- `cliffordPoint z u` lies on the 3-sphere, for `z` in the closed unit disc and `u` on the
unit circle. -/
lemma norm_cliffordPoint {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : ‖u‖ = 1) : ‖cliffordPoint z u‖ = 1 := by
  have h0 : 0 ≤ 1 - ‖z‖ ^ 2 / 2 := by nlinarith [norm_nonneg z]
  have hz2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 := sq_re_add_sq_im hu
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ‖cliffordPoint z u‖ ^ 2 = 1 := by
    rw [norm_sq_four]
    change (z.re / √2) ^ 2 + (z.im / √2) ^ 2 + (√(1 - ‖z‖ ^ 2 / 2) * u.re) ^ 2 +
      (√(1 - ‖z‖ ^ 2 / 2) * u.im) ^ 2 = 1
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt h0, h2]
    nlinarith
  nlinarith [norm_nonneg (cliffordPoint z u)]

/-- `cliffordPoint z u` lies in the first solid torus, for `z` in the closed unit disc. -/
lemma cliffordPoint_mem_inner {z u : ℂ} (hz : ‖z‖ ≤ 1) :
    (cliffordPoint z u) 0 ^ 2 + (cliffordPoint z u) 1 ^ 2 ≤ 1 / 2 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change (z.re / √2) ^ 2 + (z.im / √2) ^ 2 ≤ 1 / 2
  rw [div_pow, div_pow, h2]
  nlinarith [norm_nonneg z]

/-- A point of the first solid torus is recovered from its two coordinates. -/
lemma cliffordPoint_coord {x : S3} (hx : x ∈ cliffordInner) :
    cliffordPoint (discCoord x) (circleCoord x) = x := by
  have hρ := sqrt_pos_of_inner hx
  have hs := sum_sq_eq_one x
  have h2 : √2 ≠ 0 := by positivity
  have hm : √(1 - ‖discCoord (x : E4)‖ ^ 2 / 2) = √((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) := by
    rw [sq_norm_discCoord]; congr 1; linarith
  ext i
  fin_cases i
  · change (discCoord (x : E4)).re / √2 = (x : E4) 0
    rw [discCoord_re]; field_simp
  · change (discCoord (x : E4)).im / √2 = (x : E4) 1
    rw [discCoord_im]; field_simp
  · change √(1 - ‖discCoord (x : E4)‖ ^ 2 / 2) * (circleCoord (x : E4)).re = (x : E4) 2
    rw [hm, circleCoord_re]; field_simp
  · change √(1 - ‖discCoord (x : E4)‖ ^ 2 / 2) * (circleCoord (x : E4)).im = (x : E4) 3
    rw [hm, circleCoord_im]; field_simp

/-- The meridian disc coordinate of `cliffordPoint z u` is `z`. -/
lemma discCoord_cliffordPoint (z u : ℂ) : discCoord (cliffordPoint z u) = z := by
  have h2 : √2 ≠ 0 := by positivity
  apply Complex.ext
  · rw [discCoord_re]
    change √2 * (z.re / √2) = z.re
    field_simp
  · rw [discCoord_im]
    change √2 * (z.im / √2) = z.im
    field_simp

/-- The core circle coordinate of `cliffordPoint z u` is `u`. -/
lemma circleCoord_cliffordPoint {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : ‖u‖ = 1) :
    circleCoord (cliffordPoint z u) = u := by
  have h0 : 0 < 1 - ‖z‖ ^ 2 / 2 := by nlinarith [norm_nonneg z]
  have hm : 0 < √(1 - ‖z‖ ^ 2 / 2) := Real.sqrt_pos.2 h0
  have hu2 := sq_re_add_sq_im hu
  have hn : √((cliffordPoint z u) 2 ^ 2 + (cliffordPoint z u) 3 ^ 2) = √(1 - ‖z‖ ^ 2 / 2) := by
    change √((√(1 - ‖z‖ ^ 2 / 2) * u.re) ^ 2 + (√(1 - ‖z‖ ^ 2 / 2) * u.im) ^ 2) = _
    rw [show (√(1 - ‖z‖ ^ 2 / 2) * u.re) ^ 2 + (√(1 - ‖z‖ ^ 2 / 2) * u.im) ^ 2 =
      √(1 - ‖z‖ ^ 2 / 2) ^ 2 * (u.re ^ 2 + u.im ^ 2) by ring, hu2, mul_one, Real.sqrt_sq hm.le]
  apply Complex.ext
  · rw [circleCoord_re, hn]
    exact mul_div_cancel_left₀ _ hm.ne'
  · rw [circleCoord_im, hn]
    exact mul_div_cancel_left₀ _ hm.ne'

/-! ### The two solid tori and the exchange of coordinates -/

/-- The meridian disc coordinate is continuous. -/
lemma continuous_discCoord : Continuous discCoord := by
  unfold discCoord
  fun_prop

/-- The core circle coordinate is continuous on the first solid torus. -/
lemma continuous_circleCoord : Continuous fun x : cliffordInner => circleCoord (x : S3) := by
  have hρ : Continuous fun x : cliffordInner =>
      √(((x : S3) : E4) 2 ^ 2 + ((x : S3) : E4) 3 ^ 2) := by fun_prop
  have hne : ∀ x : cliffordInner, √(((x : S3) : E4) 2 ^ 2 + ((x : S3) : E4) 3 ^ 2) ≠ 0 :=
    fun x => (sqrt_pos_of_inner x.2).ne'
  have h2 : Continuous fun x : cliffordInner => ((x : S3) : E4) 2 := by fun_prop
  have h3 : Continuous fun x : cliffordInner => ((x : S3) : E4) 3 := by fun_prop
  exact (Complex.continuous_ofReal.comp (h2.div hρ hne)).add
    ((Complex.continuous_ofReal.comp (h3.div hρ hne)).mul continuous_const)

/-- `cliffordPoint` is continuous in both arguments. -/
lemma continuous_cliffordPoint : Continuous fun p : ℂ × ℂ => cliffordPoint p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The first solid torus of the 3-sphere is the product of its meridian disc and its core
circle. -/
def cliffordInnerHomeo : cliffordInner ≃ₜ closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1 where
  toFun x := (⟨discCoord (x : S3), mem_closedBall_zero_iff.2 (norm_discCoord_le x.2)⟩,
    ⟨circleCoord (x : S3), mem_sphere_zero_iff_norm.2 (norm_circleCoord x.2)⟩)
  invFun p := ⟨⟨cliffordPoint p.1 p.2, mem_sphere_zero_iff_norm.2
      (norm_cliffordPoint (mem_closedBall_zero_iff.1 p.1.2) (mem_sphere_zero_iff_norm.1 p.2.2))⟩,
    cliffordPoint_mem_inner (mem_closedBall_zero_iff.1 p.1.2)⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact cliffordPoint_coord x.2
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact discCoord_cliffordPoint p.1 p.2
    · apply Subtype.ext
      exact circleCoord_cliffordPoint (mem_closedBall_zero_iff.1 p.1.2)
        (mem_sphere_zero_iff_norm.1 p.2.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_discCoord.comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact continuous_circleCoord
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_cliffordPoint.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))

/-- The exchange `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)` of the two complex coordinates. -/
def exchange : E4 ≃ₜ E4 where
  toFun x := WithLp.toLp 2 ![x 2, x 3, x 0, x 1]
  invFun x := WithLp.toLp 2 ![x 2, x 3, x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The exchange of the two complex coordinates preserves the norm. -/
lemma norm_exchange (x : E4) : ‖exchange x‖ = ‖x‖ := by
  have h : ‖exchange x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_four, norm_sq_four]
    change x 2 ^ 2 + x 3 ^ 2 + x 0 ^ 2 + x 1 ^ 2 = _
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The exchange of the two complex coordinates, on the 3-sphere. -/
def sphereExchange : S3 ≃ₜ S3 :=
  exchange.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_exchange]

/-- The exchange of coordinates carries the second solid torus onto the first. -/
def cliffordOuterHomeo : cliffordOuter ≃ₜ cliffordInner :=
  sphereExchange.subtype fun _ => Iff.rfl

/-- The exchange of coordinates carries the first solid torus onto the second. -/
lemma sphereExchange_mem_outer (x : S3) : sphereExchange x ∈ cliffordOuter ↔ x ∈ cliffordInner :=
  Iff.rfl

/-- The genus one Heegaard splitting of the 3-sphere along the Clifford torus. -/
def clifford : HeegaardSplitting S3 1 where
  inner := cliffordInner
  outer := cliffordOuter
  union_eq := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    have hs := sum_sq_eq_one x
    by_cases h : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ 1 / 2
    · exact Or.inl h
    · exact Or.inr (show (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ 1 / 2 by linarith)
  innerHomeo := cliffordInnerHomeo.trans solidTorusHomeo
  outerHomeo := cliffordOuterHomeo.trans (cliffordInnerHomeo.trans solidTorusHomeo)
  mem_outer_iff x := by
    change _ ↔ (solidTorusHomeo (cliffordInnerHomeo x) : E3) ∈ _
    rw [solidTorusHomeo_mem_frontier]
    exact (norm_discCoord_eq_one_iff x.2).symm
  mem_inner_iff x := by
    change _ ↔ (solidTorusHomeo (cliffordInnerHomeo (cliffordOuterHomeo x)) : E3) ∈ _
    rw [solidTorusHomeo_mem_frontier]
    exact (norm_discCoord_eq_one_iff (cliffordOuterHomeo x).2).symm
  isClosed_inner := isClosed_le (by fun_prop) continuous_const
  isClosed_outer := isClosed_le (by fun_prop) continuous_const

/-! ### Meridian and longitude -/

/-- The homeomorphism of the first solid torus with the model, in coordinates. -/
lemma clifford_innerHomeo_apply (x : cliffordInner) :
    (clifford.innerHomeo x : E3) =
      torusPoint (discHomeo (discCoord (x : S3))) (circleCoord (x : S3)) := rfl

/-- The homeomorphism of the second solid torus with the model, in coordinates: the two
complex coordinates are exchanged first. -/
lemma clifford_outerHomeo_apply (x : cliffordOuter) :
    (clifford.outerHomeo x : E3) =
      torusPoint (discHomeo (discCoord (exchange (x : S3)))) (circleCoord (exchange (x : S3))) :=
  rfl

/-- The meridian disc `x₃ = 0`, `x₂ > 0` of the first solid torus is carried into the half-plane
`y₁ = 0`, `y₀ > 0`, where the model has its cross-section. -/
lemma clifford_innerHomeo_meridian (x : cliffordInner) (h3 : ((x : S3) : E4) 3 = 0)
    (h2 : 0 < ((x : S3) : E4) 2) :
    (clifford.innerHomeo x : E3) 1 = 0 ∧ 0 < (clifford.innerHomeo x : E3) 0 := by
  have hw := discHomeo_mem_crossSection.2 (norm_discCoord_le x.2)
  have hre : (circleCoord ((x : S3) : E4)).re = 1 := by
    rw [circleCoord_re, h3]
    rw [show ((x : S3) : E4) 2 ^ 2 + 0 ^ 2 = ((x : S3) : E4) 2 ^ 2 by ring, Real.sqrt_sq h2.le]
    exact div_self h2.ne'
  have him : (circleCoord ((x : S3) : E4)).im = 0 := by
    rw [circleCoord_im, h3, zero_div]
  rw [clifford_innerHomeo_apply]
  constructor
  · change (discHomeo (discCoord ((x : S3) : E4))).re * (circleCoord ((x : S3) : E4)).im = 0
    rw [him, mul_zero]
  · change 0 < (discHomeo (discCoord ((x : S3) : E4))).re * (circleCoord ((x : S3) : E4)).re
    rw [hre, mul_one]
    linarith [(mem_crossSection.1 hw).1]

/-- The boundary of that meridian disc, the circle `x₀² + x₁² = 1/2`, `x₃ = 0`, `x₂ > 0` on the
Clifford torus, is carried by the second solid torus into one horizontal circle around the
tunnel of the model: it is a longitude there. -/
lemma clifford_outerHomeo_longitude (x : cliffordOuter)
    (h : ((x : S3) : E4) 0 ^ 2 + ((x : S3) : E4) 1 ^ 2 = 1 / 2) (h3 : ((x : S3) : E4) 3 = 0)
    (h2 : 0 < ((x : S3) : E4) 2) :
    (clifford.outerHomeo x : E3) 0 ^ 2 + (clifford.outerHomeo x : E3) 1 ^ 2 =
        (discHomeo 1).re ^ 2 ∧
      (clifford.outerHomeo x : E3) 2 = (discHomeo 1).im := by
  have hs := sum_sq_eq_one (x : S3)
  have hx2 : ((x : S3) : E4) 2 ^ 2 = 1 / 2 := by rw [h3] at hs; linarith
  have h22 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < √2 := by positivity
  have hone : √2 * ((x : S3) : E4) 2 = 1 := by
    have h4 : (√2 * ((x : S3) : E4) 2) ^ 2 = 1 := by rw [mul_pow, h22, hx2]; norm_num
    nlinarith [mul_pos hs2 h2]
  have hd : discCoord (exchange ((x : S3) : E4)) = 1 := by
    apply Complex.ext
    · rw [discCoord_re]
      change √2 * ((x : S3) : E4) 2 = _
      rw [hone]; rfl
    · rw [discCoord_im]
      change √2 * ((x : S3) : E4) 3 = _
      rw [h3, mul_zero]; rfl
  have hu : ‖circleCoord (exchange ((x : S3) : E4))‖ = 1 :=
    norm_circleCoord (x := sphereExchange (x : S3)) (cliffordOuterHomeo x).2
  rw [clifford_outerHomeo_apply, hd]
  exact ⟨torusPoint_sq hu, rfl⟩

end HeegaardSplitting.GenusOne
