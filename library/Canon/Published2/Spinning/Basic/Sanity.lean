/-
Tests for spinning and twist spinning.
-/
import Canon.Published2.Spinning.Basic
import Canon.Lemmas.SurfaceKnot.RectangleKnot

/-!
# Tests for spinning

* The value of the spinning map in polar coordinates, and the surface that it describes.
* The half circle describes the round sphere.
* For a continuous arc with its ends on the boundary plane the map is continuous, and for a properly
  embedded arc it is injective.
* Without twists the two constructions agree, and the surfaces described with `m` twists are the
  `m`-twist spins of `SurfaceKnot.IsTwistSpin`.
-/

namespace Published2.SpinningSanity

open Real Metric Set Published2.Spinning SurfaceKnot
open scoped Manifold ContDiff

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The point of the sphere with the polar coordinates `t` and `θ`. -/
noncomputable def polar (θ t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[-cos t, sin t * cos θ, sin t * sin θ], RoundedRectangle.latitude_mem_sphere θ t⟩

/-- Every point has polar coordinates. -/
theorem exists_polar (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ θ, ∃ t ∈ Icc 0 π, p = polar θ t :=
  let ⟨θ, t, ht, h⟩ := RoundedRectangle.exists_latitude p
  ⟨θ, t, ht, Subtype.ext h⟩

theorem arccos_polar (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 π) : arccos (-(polar θ t).1 0) = t := by
  simpa [polar] using arccos_cos ht.1 ht.2

/-- Between the poles the argument is `θ` up to full turns. -/
theorem exists_arg_polar (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ∃ n : ℤ, Complex.arg ⟨(polar θ t).1 1, (polar θ t).1 2⟩ = θ - n * (2 * π) := by
  have e : (⟨(polar θ t).1 1, (polar θ t).1 2⟩ : ℂ) =
      (sin t : ℝ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [polar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨toIocDiv two_pi_pos (-π) θ, ?_⟩
  rw [e, Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod (sin_pos_of_mem_Ioo ht),
    ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]

/-- The value of the spinning map in polar coordinates. -/
theorem spun_polar (h0 : γ 0 2 = 0) (hπ : γ π 2 = 0) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 π) :
    spun γ (polar θ t) = !₂[γ t 0, γ t 1, cos θ * γ t 2, sin θ * γ t 2] := by
  rw [spun, arccos_polar θ ht, spinPoint]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [h0]
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp [hπ]
  obtain ⟨n, hn⟩ := exists_arg_polar θ ⟨ht0, ht1⟩
  rw [hn, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- The surface that an arc describes: every point of the arc, turned by every angle. -/
theorem range_spun (h0 : γ 0 2 = 0) (hπ : γ π 2 = 0) :
    range (spun γ) = {x | ∃ t ∈ Icc 0 π, ∃ θ, x = spinPoint θ (γ t)} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
    exact ⟨t, ht, θ, spun_polar h0 hπ θ ht⟩
  · rintro ⟨t, ht, θ, rfl⟩
    exact ⟨polar θ t, spun_polar h0 hπ θ ht⟩

/-- The half circle describes the round sphere. -/
theorem spun_halfCircle (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    spun (fun t => !₂[-cos t, 0, sin t]) p = !₂[p.1 0, 0, p.1 1, p.1 2] := by
  obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
  rw [spun_polar (by simp) (by simp) θ ht]
  ext i
  fin_cases i <;> simp [polar, mul_comm]

/-- If the arc has no double point and is above the boundary plane except at its ends, the sphere
has no double point. -/
theorem spun_injective (h0 : γ 0 2 = 0) (hπ : γ π 2 = 0) (hpos : ∀ t ∈ Ioo 0 π, 0 < γ t 2)
    (hγ : InjOn γ (Icc 0 π)) : Function.Injective (spun γ) := by
  intro p q h
  obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
  obtain ⟨φ, s, hs, rfl⟩ := exists_polar q
  rw [spun_polar h0 hπ θ ht, spun_polar h0 hπ φ hs] at h
  have hnn : ∀ r ∈ Icc 0 π, 0 ≤ γ r 2 := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact h0.ge
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact hπ.ge
    exact (hpos r ⟨hr0, hr1⟩).le
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [Matrix.cons_val] at e0 e1 e2 e3
  have hz : γ t 2 = γ s 2 := by
    have := hnn t ht
    have := hnn s hs
    have h2 : γ t 2 ^ 2 = γ s 2 ^ 2 := by
      linear_combination (cos θ * γ t 2 + cos φ * γ s 2) * e2 + (sin θ * γ t 2 + sin φ * γ s 2) * e3 -
        γ t 2 ^ 2 * sin_sq_add_cos_sq θ + γ s 2 ^ 2 * sin_sq_add_cos_sq φ
    nlinarith
  obtain rfl : t = s := hγ ht hs (by
    ext i
    fin_cases i
    exacts [e0, e1, hz])
  rcases eq_or_ne (γ t 2) 0 with hz0 | hz0
  · have hst : sin t = 0 := by
      by_contra hst
      refine (hpos t ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩).ne' hz0
      · rintro rfl
        simp at hst
      · rintro rfl
        simp at hst
    ext i
    fin_cases i <;> simp [polar, hst]
  · have hc := mul_right_cancel₀ hz0 e2
    have hs := mul_right_cancel₀ hz0 e3
    simp [polar, hc, hs]

/-- For a continuous arc with its ends on the boundary plane the spinning map is continuous. -/
theorem continuous_spun (hγ : Continuous γ) (h0 : γ 0 2 = 0) (hπ : γ π 2 = 0) :
    Continuous (spun γ) := by
  have hcos (u : Circle) : cos (Complex.arg u) = (u : ℂ).re := by
    rw [Complex.cos_arg u.coe_ne_zero, u.norm_coe, div_one]
  have hsin (u : Circle) : sin (Complex.arg u) = (u : ℂ).im := by
    rw [Complex.sin_arg, u.norm_coe, div_one]
  let f (x : Circle × Icc 0 π) := polar (Complex.arg x.1) x.2
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    simp only [hcos, hsin]
    fun_prop
  have hs : Function.Surjective f := fun p => by
    obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
    refine ⟨(Circle.exp θ, ⟨t, ht⟩), Subtype.ext ?_⟩
    simp [f, polar, hcos, hsin, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [(Topology.IsQuotientMap.of_surjective_continuous hs hf).continuous_iff]
  have : spun γ ∘ f = fun x => !₂[γ x.2 0, γ x.2 1, (x.1 : ℂ).re * γ x.2 2, (x.1 : ℂ).im * γ x.2 2] :=
    funext fun x => by simp [f, spun_polar h0 hπ _ x.2.2, hcos, hsin]
  rw [this]
  fun_prop

/-- The spun sphere of `RoundedRectangle` is the spun 2-knot of its profile. -/
theorem isSpunKnot_spunSphere :
    IsSpunKnot (fun t => !₂[-RoundedRectangle.xProfile (cos t), 0,
        sin t * RoundedRectangle.zWeight (sin t ^ 2)])
      (RoundedRectangle.spunSphere 0 (by norm_num)) where
  toFun_eq := by
    funext p
    obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
    rw [spun_polar (by simp) (by simp) θ ht]
    refine (RoundedRectangle.spunMap_latitude 0 θ ht).trans ?_
    ext i
    fin_cases i <;> simp
  orientation_eq := rfl

/-- A spun 2-knot starts, at the pole of the sphere, at the start of its arc. -/
theorem isSpunKnot_pole {K : SurfaceKnot (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hK : IsSpunKnot γ K) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hp : p.1 = !₂[-1, 0, 0]) :
    K.toFun p = !₂[γ 0 0, γ 0 1, γ 0 2, 0] := by
  have harg : Complex.arg ⟨0, 0⟩ = 0 := Complex.arg_zero
  rw [hK.toFun_eq, spun, hp]
  ext i
  fin_cases i <;> simp [spinPoint, harg]

/-- A spun 2-knot is determined by its arc. -/
theorem isSpunKnot_unique {K L : SurfaceKnot (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hK : IsSpunKnot γ K) (hL : IsSpunKnot γ L) : K = L := by
  have hf := hK.toFun_eq.trans hL.toFun_eq.symm
  have ho := hK.orientation_eq.trans hL.orientation_eq.symm
  cases K
  cases L
  cases hf
  cases ho
  rfl

/-- The reverse of a spun 2-knot is not the spun 2-knot of the same arc. -/
theorem not_isSpunKnot_reverse {K : SurfaceKnot (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hK : IsSpunKnot γ K) : ¬ IsSpunKnot γ K.reverse := by
  intro h
  have := congrArg (fun o => o.toFun ⟨EuclideanSpace.single 0 1, by simp⟩)
    (h.orientation_eq.trans hK.orientation_eq.symm)
  exact Module.Ray.ne_neg_self _ this.symm

/-- Without twists the arc is only spun. -/
theorem twistSpun_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : twistSpun 0 γ = spun γ := by
  funext p
  have (x : EuclideanSpace ℝ (Fin 3)) : ballTurn 0 x = x := by
    rw [ballTurn]
    split_ifs
    · ext i
      fin_cases i <;> simp [axisRotation]
    · rfl
  simp [twistSpun, spun, this]

/-- The value of the twist spinning map in polar coordinates. -/
theorem twistSpun_polar (m : ℤ) (h0 : γ 0 2 = 0) (hπ : γ π 2 = 0) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 π) :
    twistSpun m γ (polar θ t) = spinPoint θ (ballTurn (m * θ) (γ t)) := by
  have hout : ∀ (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x 2 = 0 → ballTurn φ x = x := fun φ x hx => by
    refine if_neg fun h => ?_
    have := EuclideanSpace.dist_eq x twistCentre ▸ mem_ball.1 h
    rw [Fin.sum_univ_three, sqrt_lt' one_pos] at this
    simp [twistCentre, hx, Real.dist_eq] at this
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [twistSpun, arccos_polar θ ht]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [hout _ _ h0, spinPoint, h0]
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp [hout _ _ hπ, spinPoint, hπ]
  obtain ⟨n, hn⟩ := exists_arg_polar θ ⟨ht0, ht1⟩
  have e : (m : ℝ) * (θ - n * (2 * π)) = m * θ - (m * n : ℤ) * (2 * π) := by
    push_cast
    ring
  simp only [hn, spinPoint, ballTurn, axisRotation, e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- With one twist, a quarter of the spin makes a quarter of the twist: the point `(0, 1/2, 2)` of
the arc gets to the top of its circle about the axis. -/
theorem twistSpun_one_apply (hγ : γ (π / 2) = !₂[0, 1 / 2, 2])
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hp : p.1 = !₂[0, 0, 1]) :
    twistSpun 1 γ p = !₂[0, 0, 0, 5 / 2] := by
  have e : γ (arccos (-p.1 0)) = !₂[0, 1 / 2, 2] := by
    rw [hp]
    simpa using hγ
  have hθ : Complex.arg ⟨p.1 1, p.1 2⟩ = π / 2 := by
    rw [hp]
    exact Complex.arg_I
  have hball : (!₂[0, 1 / 2, 2] : EuclideanSpace ℝ (Fin 3)) ∈ ball twistCentre 1 := by
    rw [mem_ball, EuclideanSpace.dist_eq, sqrt_lt' one_pos, Fin.sum_univ_three]
    simp [twistCentre]
    norm_num
  rw [twistSpun, hθ, e, ballTurn, if_pos hball]
  ext i
  fin_cases i <;> simp [spinPoint, axisRotation]
  norm_num

/-- The surfaces described by an arc with `m` twists are its `m`-twist spins. -/
theorem isTwistSpin_iff_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] (m : ℤ) (c : TwistSpinArc) (K : SurfaceKnot M) :
    IsTwistSpin m c K ↔ range K.toFun = range (twistSpun m (c.knot 0)) := by
  have hc : Continuous fun t => c.knot 0 t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (c.knot.contMDiff 0).continuous
  have hup : ∀ t ∈ Icc 0 π, 0 ≤ c.knot 0 t 2 := by
    rw [← closure_Ioo pi_ne_zero.symm]
    exact closure_minimal (fun t ht => (c.arc_pos t ht).le) (isClosed_le continuous_const hc)
  have hdown : ∀ t ∈ Icc π (2 * π), c.knot 0 t 2 ≤ 0 := by
    rw [← closure_Ioo (by linarith [pi_pos])]
    exact closure_minimal (fun t ht => (c.closing_neg t ht).le) (isClosed_le hc continuous_const)
  have hend : c.knot 0 0 2 = 0 ∧ c.knot 0 π 2 = 0 := by
    have h2 := hdown (2 * π) (by simp [pi_pos.le, two_mul])
    rw [← zero_add (2 * π), c.knot.periodic 0 0] at h2
    exact ⟨h2.antisymm (hup 0 (by simp [pi_pos.le])),
      (hdown π (by simp [pi_pos.le, two_mul])).antisymm (hup π (by simp [pi_pos.le]))⟩
  rw [IsTwistSpin]
  refine Eq.congr_right (Set.ext fun x => ?_)
  constructor
  · rintro ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨polar θ t, twistSpun_polar m hend.1 hend.2 θ ht⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨θ, t, ht, rfl⟩ := exists_polar p
    exact ⟨(θ, t), ⟨trivial, ht⟩, (twistSpun_polar m hend.1 hend.2 θ ht).symm⟩

end Published2.SpinningSanity
