import Canon.Skein.Diagram.Blackboard
import Canon.Skein.Diagram.Blackboard.Widening.ExampleHalfTwistCore
import Canon.Models.MirrorObstruction.AffineMirror

/-!
Tests for the positive full twist of the framing: the chart of an annulus that fixes the direction
of twisting, the turning band, and the flat core of the solid torus with its once twisted copy.
-/

namespace PositiveTwistSanity

open Set unitInterval Real
open scoped Manifold ContDiff

/-- The middle point `1/2` of the unit interval. -/
noncomputable def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The chart of the annulus is centred on the core, at the angle `0`. -/
theorem annulusChart_center :
    SkeinCube.annulusChart SkeinCube.center = (Circle.exp 0, mid, mid) := by
  simp only [mid, SkeinCube.annulusChart, SkeinCube.center, ContinuousMap.coe_mk]
  norm_num

/-- The chart of the annulus is injective, so it is a ball around the core. -/
theorem annulusChart_injective : Function.Injective SkeinCube.annulusChart := by
  intro p q h
  simp only [SkeinCube.annulusChart, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hp := p.2.1.1
  have hp' := p.2.2.1
  have hq := q.2.1.1
  have hq' := q.2.2.1
  simp only [Prod.fst_neg, Prod.fst_one] at hp hp' hq hq'
  have h₀ : p.1.1 / 4 = q.1.1 / 4 :=
    Circle.exp_injOn_Ico (a := -1) (b := -1 + 2 * π) (le_of_eq (by ring))
      ⟨by linarith, by linarith [Real.two_le_pi]⟩
      ⟨by linarith, by linarith [Real.two_le_pi]⟩ h₁
  exact Subtype.ext (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))

/-- The chart of the annulus stays in the middle square `[1/4, 3/4]²` of the tube, where the band
of a component turns. -/
theorem annulusChart_mem_middle (p : SkeinCube) :
    ((SkeinCube.annulusChart p).2.1 : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) ∧
      ((SkeinCube.annulusChart p).2.2 : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) := by
  obtain ⟨⟨-, h₁, h₂⟩, -, h₁', h₂'⟩ := p.2
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h₁ h₂ h₁' h₂'
  simp only [SkeinCube.annulusChart, ContinuousMap.coe_mk, Set.mem_Icc]
  constructor <;> constructor <;> linarith

/-- The middle of the interval is the fixed point of the reversal `s ↦ 1 - s`. -/
theorem symm_middle : unitInterval.symm SkeinCube.middle = SkeinCube.middle := by
  apply Subtype.ext
  norm_num [SkeinCube.middle, unitInterval.coe_symm_eq]

/-- At the angle `0` the turning band is the band of the component. -/
theorem ribbonTurn_one (s : I) : ribbonTurn 1 s = (FramedLink.band s, mid) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [ribbonTurn, FramedLink.band]
    ring
  · simp [mid, ribbonTurn]

/-- A quarter of the way round, the band has turned from the first axis to the positive side of
the second one. -/
theorem ribbonTurn_I (s : I) : ribbonTurn (Circle.exp (π / 2)) s = (mid, FramedLink.band s) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [mid, ribbonTurn, Circle.coe_exp]
  · simp [ribbonTurn, FramedLink.band, Circle.coe_exp]
    ring

/-- The core is fixed while the band turns. -/
theorem ribbonTurn_mid (z : Circle) : ribbonTurn z mid = (mid, mid) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [mid, ribbonTurn]

/-- The flat framing of the core of the solid torus. -/
noncomputable def flatLink : FramedLink SolidTorus where
  ι := Unit
  toFun _ := ⟨fun p => (p.1, (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, sub_left_inj] at h
    obtain ⟨rfl, h₂, h₃⟩ := h
    rw [Subtype.ext h₂, Subtype.ext h₃]

/-- The framing with one positive full twist: the square over `θ` is rotated by `θ`. -/
noncomputable def twistLink : FramedLink SolidTorus where
  ι := Unit
  toFun _ := ⟨fun p => (p.1,
    (p.1 : ℂ).re * ((p.2.1 : ℝ) - 1 / 2) - (p.1 : ℂ).im * ((p.2.2 : ℝ) - 1 / 2),
    (p.1 : ℂ).im * ((p.2.1 : ℝ) - 1 / 2) + (p.1 : ℂ).re * ((p.2.2 : ℝ) - 1 / 2)), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, h₂, h₃⟩ := h
    have hn : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe θ
      rw [Complex.normSq_apply] at this
      linarith
    have hs : (s : ℝ) = s' := by
      linear_combination (θ : ℂ).re * h₂ + (θ : ℂ).im * h₃ + ((s' : ℝ) - s) * hn
    have hu : (u : ℝ) = u' := by
      linear_combination -(θ : ℂ).im * h₂ + (θ : ℂ).re * h₃ + ((u' : ℝ) - u) * hn
    rw [Subtype.ext hs, Subtype.ext hu]

/-- The twisted framing of the core is a positive twist of the flat one in the oriented solid
torus. -/
theorem flatLink_isPositiveTwist :
    flatLink.IsPositiveTwist SolidTorus.orientation twistLink := by
  refine ⟨Equiv.refl Unit, (), ⟨SolidTorus.chart, SolidTorus.chart_mem_orientedCharts, ?_⟩,
    fun _ hj => (hj rfl).elim, fun θ s => ?_⟩
  · have h : (flatLink.toFun ()).comp SkeinCube.annulusChart =
        HalfTwistCoreExample.flatCoreMap.comp
          ⟨fun p => (p.1.1 / 4, (SkeinCube.annulusChart p).2), by fun_prop⟩ :=
      ContinuousMap.ext fun p => rfl
    rw [h]
    exact HalfTwistCoreExample.flatCore_mem_isotopicBalls
  · simp only [twistLink, flatLink, ribbonTurn, FramedLink.band, ContinuousMap.coe_mk,
      Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩

/-- The twist has a sign: the flat framing is no positive twist of the twisted one. -/
theorem not_twistLink_isPositiveTwist :
    ¬ twistLink.IsPositiveTwist SolidTorus.orientation flatLink := by
  rintro ⟨e, k, -, -, h⟩
  have h₁ := congrArg (fun x : SolidTorus => x.2.1) (h (Circle.exp (π / 2)) 1)
  simp [twistLink, flatLink, ribbonTurn, FramedLink.band, Circle.coe_exp] at h₁
  norm_num at h₁

/-- A twist changes the framing: no link is the positive twist of itself in the same numbering
as the flat core. -/
theorem not_flatLink_isPositiveTwist_self :
    ¬ flatLink.IsPositiveTwist SolidTorus.orientation flatLink := by
  rintro ⟨e, k, -, -, h⟩
  have h₁ := congrArg (fun x : SolidTorus => x.2.1) (h (Circle.exp (π / 2)) 1)
  simp [flatLink, ribbonTurn, FramedLink.band, Circle.coe_exp] at h₁
  norm_num at h₁

/-- The chart of the annulus keeps the direction of the circle: along the first axis of the cube
the angle increases, measured near `0` by its sine. -/
theorem annulusChart_strictMono_angle (p q : SkeinCube) (h : p.1.1 < q.1.1) :
    ((SkeinCube.annulusChart p).1 : ℂ).im < ((SkeinCube.annulusChart q).1 : ℂ).im := by
  have hp := p.2.1.1
  have hq := q.2.2.1
  simp only [Prod.fst_neg, Prod.fst_one] at hp hq
  simp only [SkeinCube.annulusChart, ContinuousMap.coe_mk, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.two_le_pi])
    (by linarith [Real.two_le_pi]) (by linarith)

/-- Along the second axis of the cube the first coordinate of the square increases. -/
theorem annulusChart_strictMono_fst (p q : SkeinCube) (h : p.1.2.1 < q.1.2.1) :
    ((SkeinCube.annulusChart p).2.1 : ℝ) < (SkeinCube.annulusChart q).2.1 := by
  simp only [SkeinCube.annulusChart, ContinuousMap.coe_mk]
  linarith

/-- Along the third axis of the cube the second coordinate of the square increases, so the chart
keeps the orientation. -/
theorem annulusChart_strictMono_snd (p q : SkeinCube) (h : p.1.2.2 < q.1.2.2) :
    ((SkeinCube.annulusChart p).2.2 : ℝ) < (SkeinCube.annulusChart q).2.2 := by
  simp only [SkeinCube.annulusChart, ContinuousMap.coe_mk]
  linarith

/-- The extended charts of `ℝ³` are the identity. -/
theorem extChartAt_space (x z : ℝ × ℝ × ℝ) :
    extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) x z =
      0 + ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ) (id z) :=
  (zero_add z).symm

/-- The standard orientation of `ℝ³`, the identity being its only chart. -/
noncomputable def euclideanOrientation :
    ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  ManifoldOrientation.ofAffineCharts id 0 (fun _ => ContinuousLinearEquiv.refl ℝ _)
    extChartAt_space
    (Orientation.reindex ℝ _ (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
      Canon.Skein.StandardBall.orientation)

/-- The solid torus placed in space with the opposite orientation: the mirror image of
`SolidTorus.toEuclidean` in the horizontal plane. -/
noncomputable def reversingMap : C(SolidTorus, ℝ × ℝ × ℝ) :=
  ⟨fun p => (Real.exp p.2.1 * (p.1 : ℂ).re, Real.exp p.2.1 * (p.1 : ℂ).im, p.2.2), by fun_prop⟩

theorem reversingMap_injective : Function.Injective reversingMap := by
  rintro ⟨θ, a, b⟩ ⟨θ', a', b'⟩ h
  simp only [reversingMap, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc : (Real.exp a : ℂ) * θ = (Real.exp a' : ℂ) * θ' :=
    Complex.ext (by simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] using h1)
      (by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] using h2)
  have hn := congrArg norm hc
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_one] at hn
  obtain rfl := Real.exp_injective hn
  obtain rfl : θ = θ' :=
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos a).ne') hc)
  subst h3
  rfl

/-- The flat unknot in space, parametrised against the orientation of `ℝ³`. -/
noncomputable def reversedLink : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun k := reversingMap.comp (flatLink.toFun k)
  injective _ _ h := flatLink.injective (reversingMap_injective h)

/-- The orientation matters: a framed link whose tube is parametrised against the orientation of
space has no positive twist in this parametrisation. -/
theorem not_reversedLink_isPositiveTwist (L' : FramedLink (ℝ × ℝ × ℝ)) :
    ¬ reversedLink.IsPositiveTwist euclideanOrientation L' := by
  rintro ⟨e, k, ⟨β, hβ, H, hH, h0, h1⟩, -, -⟩
  obtain ⟨U, W, hU, hcU, hW, hβW, hpos⟩ :=
    AffineMirror.exists_of_mem_orientedCharts_ofAffineCharts id 0
      (fun _ => ContinuousLinearEquiv.refl ℝ _) extChartAt_space _
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ)) (by
        induction Canon.Skein.StandardBall.orientation using Module.Ray.ind with | h v hv => rfl) hβ
  let V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (Real.exp (v.2.1 / 4) * Real.cos (v.1 / 4),
    Real.exp (v.2.1 / 4) * Real.sin (v.1 / 4), v.2.2 / 4)
  have hV : ContDiff ℝ 2 V := by fun_prop
  let D : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    ((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((1 / 4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hx : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1 / 4)
      ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using (hasFDerivAt_fst (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
  have hy : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1 / 4)
      ((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      0 := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp (0 : ℝ × ℝ × ℝ) hasFDerivAt_snd).const_mul (1 / 4 : ℝ)
  have hz : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2 / 4)
      ((1 / 4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      0 := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp (0 : ℝ × ℝ × ℝ) hasFDerivAt_snd).const_mul (1 / 4 : ℝ)
  have hD : HasFDerivAt V D 0 := by
    simpa [V, D] using (hy.exp.mul hx.cos).prodMk ((hy.exp.mul hx.sin).prodMk hz)
  have hdet : LinearMap.det (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) < 0 := by
    let q : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v => ![v.1, v.2.1, v.2.2]
        invFun := fun f => (f 0, f 1, f 2)
        map_add' := fun v w => by ext i; fin_cases i <;> rfl
        map_smul' := fun r v => by ext i; fin_cases i <;> rfl
        left_inv := fun v => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    have hq : ∀ v, q v = ![v.1, v.2.1, v.2.2] := fun _ => rfl
    have hq' : ∀ f, q.symm f = (f 0, f 1, f 2) := fun _ => rfl
    let c : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) := Module.Basis.ofEquivFun q
    rw [← LinearMap.det_toMatrix c, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, c, D, hq, hq']
  let K : C(I × SkeinCube, ℝ × ℝ × ℝ) := H
  obtain ⟨t, ht⟩ := KauffmanBracketSanity.Degree3.not_injective_of_opposite_jacobians_on K
    hU isOpen_univ hcU (fun v _ => trivial) hW hV.contDiffOn
    (fun x => (h0 x).trans (by simpa using hβW x))
    (fun x => (h1 x).trans (by
      simp only [reversedLink, flatLink, reversingMap, SkeinCube.annulusChart,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, V]
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring_nf))
    (by rw [hD.fderiv]; exact mul_neg_of_pos_of_neg hpos hdet)
  exact ht (SphereDiscSizing.injective_of_isTameBall (hH t))

/-- A twist keeps the cores of all components. -/
theorem core_eq {M : Type*} [TopologicalSpace M] {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    [IsManifold IM ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ EM = 3)] {o : ManifoldOrientation IM M} {L L' : FramedLink M}
    (h : L.IsPositiveTwist o L') :
    ∃ e : L.ι ≃ L'.ι, ∀ j θ, L'.toFun (e j) (θ, mid, mid) = L.toFun j (θ, mid, mid) := by
  obtain ⟨e, k, -, h₁, h₂⟩ := h
  refine ⟨e, fun j θ => ?_⟩
  by_cases hj : j = k
  · subst hj
    have h₃ := h₂ θ mid
    have hb : FramedLink.band mid = mid := Subtype.ext (by simp [mid, FramedLink.band]; norm_num)
    rwa [hb, ribbonTurn_mid] at h₃
  · rw [h₁ j hj]

/-- In the solid torus, in particular, every component keeps its core point by point. -/
theorem core_eq_solidTorus (L L' : FramedLink SolidTorus)
    (h : L.IsPositiveTwist SolidTorus.orientation L') :
    ∃ e : L.ι ≃ L'.ι, ∀ j θ, L'.toFun (e j) (θ, mid, mid) = L.toFun j (θ, mid, mid) :=
  core_eq h

end PositiveTwistSanity
