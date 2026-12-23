import Canon.Other.Proofs.Lemmas.Manifold.TransverseDisc
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.BallArc
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# The ball with one arc as a decorated cobordism

The closed ball with the orthogonal arc of `Canon.BallArc`, coloured by `V₀`, is a decorated
cobordism from the empty surface to `Ŝ_0`; its class is the winding about the arc.

## Main definitions

* `Canon.BallArc.cobordism r`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology Real unitInterval

namespace Canon.BallArc

open SphereCurves (sphere₂ southPole)
open DecoratedSurface (gradingSphere gradingPoint gradingSlots turnDegree coe_gradingPoint)

theorem val_outFace (y : UnitSphere 2) :
    domain.val (bordism.outFace y) = (y : EuclideanSpace ℝ (Fin 3)) :=
  val_collar_zero y

theorem exists_outFace_eq {z : domain.Space} (h : ‖domain.val z‖ = 1) :
    bordism.outFace ⟨domain.val z, mem_sphere_zero_iff_norm.2 h⟩ = z :=
  domain.val_injective (val_outFace _)

/-- The function whose zeros in the ball are the arc. -/
def circleFunction (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 10 / 3 * v 2 + 1) / 2, v 1⟩

theorem contDiff_circleFunction : ContDiff ℝ ∞ circleFunction := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) ↦
      (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 10 / 3 * v 2 + 1) / 2, v 1) := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp h

theorem circleFunction_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    circleFunction v = 0 ↔ ∃ t ∈ Icc (0 : ℝ) 1, point t = v := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [circleFunction] at hre him
    have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
      have := EuclideanSpace.norm_sq_eq v
      simp [Fin.sum_univ_three] at this
      nlinarith [norm_nonneg v]
    rw [him] at hre hn
    set x := 3 / 4 * v 0 with hx
    have hz : v 2 ≤ 3 / 5 := by linarith
    have hx2 : x ^ 2 ≤ (3 / 5) ^ 2 := by rw [hx]; nlinarith
    have hxb : |x| ≤ 3 / 5 := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)]
      exact sq_le_sq.1 hx2
    have hx' := abs_le.1 hxb
    refine ⟨(Real.arcsin x / halfAngle + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ Real.arcsin x / halfAngle := by
        rw [le_div_iff₀ halfAngle_pos, neg_one_mul, halfAngle, ← Real.arcsin_neg]
        exact Real.monotone_arcsin hx'.1
      linarith
    · have : Real.arcsin x / halfAngle ≤ 1 := by
        rw [div_le_one halfAngle_pos]
        exact Real.monotone_arcsin hx'.2
      linarith
    · have ha : angle ((Real.arcsin x / halfAngle + 1) / 2) = Real.arcsin x := by
        have := halfAngle_pos
        unfold angle
        field_simp
        ring
      have hc : Real.sqrt (1 - x ^ 2) = 5 / 4 - 3 / 4 * v 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith), hx]
        linear_combination (9 / 16) * hre
      ext i
      fin_cases i
      · simp [point, ha, Real.sin_arcsin (by linarith [hx'.1] : -1 ≤ x) (by linarith [hx'.2])]
        rw [hx]; ring
      · simp [point, him]
      · simp [point, ha, Real.cos_arcsin, hc]
        ring
  · rintro ⟨t, -, rfl⟩
    have h := norm_point_sq t
    simp [point] at h
    apply Complex.ext <;> simp [circleFunction, point]
    linarith

theorem circleFunction_re_neg {v : EuclideanSpace ℝ (Fin 3)} (h : v 2 ≤ 0) :
    (circleFunction v).re < 0 := by
  simp [circleFunction]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem surjective_fderiv_circleFunction {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ ≤ 1) :
    Surjective (fderiv ℝ circleFunction p) := fun w ↦ by
  have hp : (5 / 3 - p 2) ≠ 0 := by
    have := PiLp.norm_apply_le (p := 2) p 2
    rw [Real.norm_eq_abs] at this
    have := abs_le.1 (this.trans h)
    intro h0
    linarith
  refine ⟨!₂[0, w.im, (w.re + p 1 * w.im) / (5 / 3 - p 2)], ?_⟩
  have hd : HasDerivAt (fun a : ℝ ↦ circleFunction
      (p + a • !₂[0, w.im, (w.re + p 1 * w.im) / (5 / 3 - p 2)])) w 0 := by
    set z := (w.re + p 1 * w.im) / (5 / 3 - p 2) with hz
    have hz' : z * (5 / 3 - p 2) = w.re + p 1 * w.im := div_mul_cancel₀ _ hp
    have hb : HasDerivAt (fun a : ℝ ↦ p 1 + a * w.im) w.im 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const w.im).const_add (p 1)
    have hc : HasDerivAt (fun a : ℝ ↦ p 2 + a * z) z 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const z).const_add (p 2)
    have h1 := ((((hb.fun_pow 2).const_add (p 0 ^ 2)).fun_add (hc.fun_pow 2)).fun_sub
      (hc.const_mul (10 / 3))).add_const 1 |>.div_const 2 |>.fun_neg
    refine ((h1.ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I)).congr_deriv ?_)
      |>.congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
    · apply Complex.ext <;> simp
      linear_combination hz'
    · apply Complex.ext <;> simp [circleFunction, pow_two]
      ring
  exact (((contDiff_circleFunction.differentiable (by simp) p).hasFDerivAt).hasLineDerivAt
    _).unique hd

/-- On the sphere it is the grading function with a scaled real part. -/
theorem circleFunction_sphere (y : UnitSphere 2) :
    circleFunction y = ((5 / 3 * ((y : EuclideanSpace ℝ (Fin 3)) 2 - 3 / 5) : ℝ) : ℂ) +
      ((y : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) * Complex.I := by
  have h := SphereCurves.sum_sq y
  apply Complex.ext <;> simp [circleFunction]
  linarith

variable (r : ℕ) [r.AtLeastTwo]

/-- The colour of the arc. -/
abbrev colour : UnrolledWeightModule r := UnrolledWeightModule.highestWeightModule r 0

/-- The ribbon graph of the arc. -/
@[reducible]
def graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) domain.Space where
  numLoops := 0
  numEdges := 1
  numCoupons := 0
  numEnds := 2
  loop := Fin.elim0
  edge := fun _ ↦ band
  coupon := Fin.elim0
  loopColour := Fin.elim0
  edgeColour := fun _ ↦ colour r
  label := Fin.elim0
  endpoint :=
    { toFun := fun p ↦ Sum.inr p.2
      invFun := Sum.elim (fun p ↦ p.1.elim0) fun e ↦ (0, e)
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := by
        rintro (⟨c, -⟩ | e)
        · exact c.elim0
        · rfl }
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge _ := contMDiffOn_band
  independent_edge _ _ ht := linearIndependent_band ht
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    exact Prod.ext (Subsingleton.elim i j) (injOn_band hs ht h)
  injOn_coupon p := p.1.elim0
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon _ _ _ i := i.elim0
  end_notMem_coupon _ _ _ _ i := i.elim0
  attached _ _ i := i.elim0

theorem mem_image {z : domain.Space} :
    z ∈ (graph r).image ↔ ∃ t ∈ Icc (0 : ℝ) 1, point t = domain.val z := by
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact e.elim0
      · exact ⟨t, ht, (val_band ht).symm⟩
    · exact (mem_iUnion.1 h).choose.elim0
  · rintro ⟨t, ht, h⟩
    exact Or.inl (mem_iUnion.2
      ⟨Sum.inr 0, t, ht, domain.val_injective ((val_band ht).trans h)⟩)

theorem circleFunction_val_eq_zero {z : domain.Space} :
    circleFunction (domain.val z) = 0 ↔ z ∈ (graph r).image := by
  rw [mem_image, circleFunction_eq_zero]
  exact mem_closedBall_zero_iff.1 (domain.val_mem z)

/-- The function on the complement of the arc, nowhere zero. -/
def unit : C(↥(graph r).imageᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨circleFunction (domain.val z.1), fun h ↦ z.2 ((circleFunction_val_eq_zero r).1 h)⟩,
    (contDiff_circleFunction.continuous.comp
      (domain.continuous_val.comp continuous_subtype_val)).subtype_mk _⟩

theorem subsingleton_basePoints :
    (Subtype.val ⁻¹' (bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      bordism.outFace '' range (gradingSphere r 0).basePoint) :
      Set ↥(graph r).imageᶜ).Subsingleton := by
  rintro x (⟨a, -, -⟩ | ⟨a, ⟨_, rfl⟩, hx⟩)
  · exact isEmptyElim a
  rintro y (⟨b, -, -⟩ | ⟨b, ⟨_, rfl⟩, hy⟩)
  · exact isEmptyElim b
  · exact Subtype.ext (hx.symm.trans hy)

/-- The class of the ball. -/
def omega : RelativeCohomologyOne ↥(graph r).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' (bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      bordism.outFace '' range (gradingSphere r 0).basePoint)) :=
  CircleWinding.logClass (unit r) (subsingleton_basePoints r) (turnDegree r)

theorem re_div_gradingFunction_pos {y : UnitSphere 2}
    (hne : DecoratedSurface.gradingFunction y ≠ 0) :
    0 < (circleFunction y / DecoratedSurface.gradingFunction y).re := by
  rw [circleFunction_sphere]
  set u := (y : EuclideanSpace ℝ (Fin 3)) 2 - 3 / 5 with hu
  set w := (y : EuclideanSpace ℝ (Fin 3)) 1 with hw
  have h0 : 0 < u * u + w * w := by
    rcases eq_or_ne u 0 with e | e
    · have : w ≠ 0 := fun e' ↦ hne (by
        unfold DecoratedSurface.gradingFunction
        rw [← hu, ← hw, e, e']; simp)
      nlinarith [mul_self_pos.2 this]
    · nlinarith [mul_self_pos.2 e, mul_self_nonneg w]
  unfold DecoratedSurface.gradingFunction
  rw [← hu, ← hw, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_add, add_zero, sub_zero]
  rw [← add_div]
  exact div_pos (by nlinarith) h0

theorem omega_outFace (f : C((gradingSphere r 0).Punctured, ↥(graph r).imageᶜ))
    (h : MapsTo f (gradingSphere r 0).baseSet (Subtype.val ⁻¹'
      (bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
        bordism.outFace '' range (gradingSphere r 0).basePoint)))
    (hf : ∀ y, (f y : domain.Space) = bordism.outFace y.1) :
    RelativeCohomologyOne.map f h (omega r) = (gradingSphere r 0).omega := by
  refine (CircleWinding.map_logClass (unit r) (subsingleton_basePoints r) (turnDegree r) f h
    (DecoratedSurface.subsingleton_southPole 0)).trans ?_
  refine CircleWinding.logClass_eq_of_div_mem_slitPlane _ _ _ fun y ↦ Or.inl ?_
  show 0 < (circleFunction (domain.val (f y).1) / DecoratedSurface.gradingFunction y.1).re
  exact lt_of_lt_of_eq (re_div_gradingFunction_pos (DecoratedSurface.gradingUnit 0 y).2)
    (congrArg (fun v ↦ (circleFunction v / DecoratedSurface.gradingFunction y.1).re)
      ((congrArg domain.val (hf y)).trans (val_outFace _))).symm

theorem omega_meridian (γ : C(Circle, ↥(graph r).imageᶜ))
    (hγ : IsMeridianLoop domain.orientation (graph r).image ((graph r).curve (Sum.inr 0))
      (Icc 0 1) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (omega r) (loopHomologyClass γ)) (colour r) := by
  obtain ⟨φ, hφ, -, -, hK, -, hw⟩ := hγ
  have hφd : ContMDiff (𝓡 3) (collarModel 2) ∞ φ := fun x ↦ (hφ x).contMDiffAt
  have hψd : ContDiff ℝ ∞ (domain.val ∘ φ) := (domain.contMDiff_val.comp hφd).contDiff
  have hA := domain.surjective_fderiv_val_comp (hφ 0)
  have haxis (z : ℝ) : circleFunction ((domain.val ∘ φ) (z • EuclideanSpace.single 2 1)) = 0 :=
    (circleFunction_val_eq_zero r).2 ((hK _).2 (by simp))
  obtain ⟨ε, hε, hfinj⟩ := exists_injOn_horizontal (F := circleFunction) hψd hA
    contDiff_circleFunction.contDiffAt
    (surjective_fderiv_circleFunction (mem_closedBall_zero_iff.1 (domain.val_mem (φ 0)))) haxis
  set f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ circleFunction (domain.val (φ (horizontal x)))
  have hzero : ∀ x, f x = 0 ↔ x = 0 := fun x ↦ by
    refine (circleFunction_val_eq_zero r).trans ((hK _).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · ext i; fin_cases i <;> simp [horizontal_apply] at h ⊢
      exacts [h.1, h.2]
    · subst h; simp
  set g : C(Circle, {z : ℂ // z ≠ 0}) := (unit r).comp γ with hg
  have hgv : ∀ z, (g z : ℂ) = f (CircleWinding.unitVector z) := fun z ↦
    (congrArg (fun q ↦ circleFunction (domain.val q)) (hw z)).trans
      (congrArg (fun v ↦ circleFunction (domain.val (φ v)))
        (by ext i; fin_cases i <;> simp [horizontal_apply, CircleWinding.unitVector]))
  rw [omega, CircleWinding.toHomologyHom_logClass, ← hg]
  obtain ⟨m, hm⟩ := CircleWinding.exists_odd_increment_of_zero
    ((contDiff_circleFunction.comp (hψd.comp horizontal.contDiff)).continuous :)
    hzero hε hfinj g hgv
  rw [hm, show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℤ) : ℂ) by push_cast; ring,
    DecoratedSurface.turnDegree_mul]
  refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨((r : ℤ) - 1) * m, ?_⟩)
  simp [UnrolledQuantumGroup.hwWeight]
  ring

/-! ### The ends -/

theorem sphereIncl_gradingPoint (j : Fin 3) :
    sphereIncl (gradingPoint j).proj (gradingPoint j).2 =
      ![!₂[24 / 25, 0, 32 / 25], !₂[2, 0, 0], !₂[24 / 25, 0, -32 / 25]] j := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set w := DecoratedSurface.gradingCoordinate j with hw
  have hc := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 3))
      (n := 2)).mdifferentiableAt (x := SpherePlane.point w) (by simp))
    (SpherePlane.contMDiff_point.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  refine (DFunLike.congr_fun hc (EuclideanSpace.single 0 1)).symm.trans ?_
  set b : ℝ := ![-1 / 2, 0, 1 / 2] j with hb
  have hd : HasDerivAt (fun s : ℝ ↦ SpherePlane.embedding (w + s • EuclideanSpace.single 0 1))
      (((2 - 2 * b ^ 2) / (1 + b ^ 2) ^ 2) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((-4 * b) / (1 + b ^ 2) ^ 2) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) 0 := by
    have e : (fun s : ℝ ↦ SpherePlane.embedding (w + s • EuclideanSpace.single 0 1)) =
        fun s ↦ (2 * (b + s) / (1 + (b + s) ^ 2)) • !₂[1, 0, 0] +
          ((1 - (b + s) ^ 2) / (1 + (b + s) ^ 2)) • !₂[0, 0, 1] := funext fun s ↦ by
      ext i
      fin_cases i <;>
        simp [SpherePlane.embedding, hw, DecoratedSurface.gradingCoordinate, hb, add_comm]
    have h1 : HasDerivAt (fun s : ℝ ↦ b + s) 1 0 := (hasDerivAt_id' 0).const_add b
    have hne : 1 + (b + 0) ^ 2 ≠ 0 := by positivity
    rw [e]
    refine (((h1.const_mul 2).fun_div ((h1.fun_pow 2).const_add 1) hne).congr_deriv ?_).smul_const _
      |>.fun_add ((((h1.fun_pow 2).const_sub 1).fun_div
        ((h1.fun_pow 2).const_add 1) hne).congr_deriv
        ?_ |>.smul_const _) <;>
      · simp; field_simp; ring
  refine (((SpherePlane.contDiff_embedding.differentiable (by simp) w).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single 0 1)).unique hd).trans ?_
  ext i
  fin_cases j <;> fin_cases i <;> norm_num [hb]

theorem val_band_zero : domain.val (band 0).proj = !₂[-4 / 5, 0, 3 / 5] :=
  (val_band (left_mem_Icc.2 zero_le_one)).trans point_zero

theorem val_band_one : domain.val (band 1).proj = !₂[4 / 5, 0, 3 / 5] :=
  (val_band (right_mem_Icc.2 zero_le_one)).trans point_one

theorem band_zero_proj : (band 0).proj = bordism.outFace (gradingPoint 0).proj :=
  domain.val_injective (val_band_zero.trans
    ((coe_gradingPoint 0).symm.trans (val_outFace _).symm))

theorem band_one_proj : (band 1).proj = bordism.outFace (gradingPoint 2).proj :=
  domain.val_injective (val_band_one.trans
    ((coe_gradingPoint 2).symm.trans (val_outFace _).symm))

theorem differential_val_outFace (y : UnitSphere 2) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) domain.val (bordism.outFace y)
      (differential (𝓡 2) (collarModel 2) bordism.outFace y v) = sphereIncl y v := by
  have hs : ContMDiff (𝓡 2) (collarModel 2) ∞ bordism.outFace :=
    domain.isLocalDiffeomorph_collar.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_comp y ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    ((hs y).mdifferentiableAt (by simp))
  rw [show domain.val ∘ bordism.outFace = (Subtype.val : UnitSphere 2 → _) from
    funext val_outFace] at h
  exact (DFunLike.congr_fun h v).symm

/-- An end of the arc is a marked end. -/
theorem isMarkedEnd_band {b : Fin 2} {j : Fin 3} {pos : Bool} {a : ℝ} (ha : 0 < a)
    (hproj : (band ((b : ℕ) : ℝ)).proj = bordism.outFace (gradingPoint j).proj)
    (hnormal : normal ((b : ℕ) : ℝ) = a • (if pos then (1 : ℝ) else -1) •
      sphereIncl (gradingPoint j).proj (gradingPoint j).2)
    (hcross : point ((b : ℕ) : ℝ) 0 * tangent ((b : ℕ) : ℝ) 0 +
      point ((b : ℕ) : ℝ) 2 * tangent ((b : ℕ) : ℝ) 2 ≠ 0) :
    IsMarkedEnd (graph r) bordism.outFace (gradingPoint j) pos (colour r) 0 b := by
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  refine ⟨rfl, hproj, ?_, a, ha, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 := differential_val_velocity ht
    rw [show (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band s).proj) (Icc 0 1) ((b : ℕ) : ℝ)
      (1 : ℝ)) = differential (𝓡 2) (collarModel 2) bordism.outFace (gradingPoint j).proj v
      from hv.symm, hproj, differential_val_outFace] at h1
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hy : point ((b : ℕ) : ℝ) = ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) := by
      rw [← val_band ht, hproj, val_outFace]
    have hm : sphereIncl (gradingPoint j).proj v ∈
        (ℝ ∙ ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)))ᗮ :=
      (range_mvfderiv_subtypeVal (n := 2) (gradingPoint j).proj).le
        (LinearMap.mem_range_self _ v)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, h1, ← hy] at hm
    refine hcross (Eq.trans ?_ hm)
    simp [PiLp.inner_apply, Fin.sum_univ_three, tangent, point]
    ring
  · refine (domain.bijective_differential_val (band ((b : ℕ) : ℝ)).proj).1 ?_
    show differential (collarModel 2) (𝓡 3) domain.val (band ((b : ℕ) : ℝ)).proj
      (band ((b : ℕ) : ℝ)).2 = _
    rw [differential_val_band ht, hnormal]
    erw [hproj, map_smul, differential_val_outFace, map_smul]

/-- The two points of `Ŝ_0` in their order. -/
def pointIndex : Fin 2 ≃ Fin (gradingSphere r 0).numPoints :=
  finCongr (by simp [gradingSphere, gradingSlots])

theorem gradingSphere_pointIndex (b : Fin 2) :
    (gradingSphere r 0).point (pointIndex r b) = gradingPoint (![0, 2] b) ∧
      (gradingSphere r 0).sign (pointIndex r b) = decide (b = 0) ∧
      (gradingSphere r 0).colour (pointIndex r b) = colour r := by
  have h : (gradingSlots 0).get (pointIndex r b) = ![(0 : Fin 3), 2] b := by
    fin_cases b <;> rfl
  show gradingPoint ((gradingSlots 0).get (pointIndex r b)) = _ ∧
    ![true, true, false] ((gradingSlots 0).get (pointIndex r b)) = _ ∧
    DecoratedSurface.gradingColour r 0 ((gradingSlots 0).get (pointIndex r b)) = _
  rw [h]
  fin_cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- The free ends as the marked points of the sphere. -/
def endEquiv :
    Fin 2 ≃ Fin (DecoratedSurface.empty r).numPoints ⊕ Fin (gradingSphere r 0).numPoints :=
  (pointIndex r).trans (Equiv.emptySum (Fin 0) _).symm

theorem isMarkedEnd_pointIndex (b : Fin 2) {p : TangentBundle (𝓡 2) (UnitSphere 2)} {pos : Bool}
    {c : UnrolledWeightModule r} (h1 : p = gradingPoint (![0, 2] b)) (h2 : pos = decide (b = 0))
    (h3 : c = colour r) : IsMarkedEnd (graph r) bordism.outFace p pos c 0 b := by
  subst h1 h2 h3
  have := halfAngle_pos
  fin_cases b
  · refine isMarkedEnd_band r (j := 0) (a := 5 / 6) (by norm_num) (by simpa using band_zero_proj)
      ?_ ?_
    · rw [sphereIncl_gradingPoint]
      ext k
      fin_cases k <;> norm_num [normal, angle, sin_halfAngle, cos_halfAngle,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [point, tangent, angle, sin_halfAngle, cos_halfAngle, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      linarith
  · refine isMarkedEnd_band r (j := 2) (a := 5 / 6) (by norm_num) (by simpa using band_one_proj)
      ?_ ?_
    · rw [sphereIncl_gradingPoint]
      ext k
      fin_cases k <;> norm_num [normal, angle, sin_halfAngle, cos_halfAngle,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [point, tangent, angle, sin_halfAngle, cos_halfAngle, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      linarith

/-- The ball with the arc, of weight zero. -/
@[reducible]
def cobordism : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0) where
  bordism := bordism
  weight := 0
  graph := graph r
  endEquiv := endEquiv r
  isMarkedEnd i b e h := by
    obtain rfl : b = e := Sum.inr.inj h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨h1, h2, h3⟩ := gradingSphere_pointIndex r b
    exact ⟨isMarkedEnd_pointIndex r b h1 h2 h3, h2.symm⟩
  image_inter_boundary := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rw [domain.boundary_eq] at hb
      obtain ⟨⟨y, a⟩, ha, rfl⟩ := hb
      obtain rfl : a = 0 := ha
      obtain ⟨t, ht, e⟩ := (mem_image r).1 hz
      have hn : ‖point t‖ = 1 := by
        rw [e]
        exact (congrArg norm (val_collar_zero y)).trans (norm_eq_of_mem_sphere y)
      refine Or.inr ?_
      have hz' : domain.collar (y, 0) = (band t).proj :=
        domain.val_injective (e.symm.trans (val_band ht).symm)
      rw [hz']
      rcases norm_point_eq_one ht hn with rfl | rfl
      · exact ⟨_, ⟨pointIndex r 0, congrArg Bundle.TotalSpace.proj
          (gradingSphere_pointIndex r 0).1⟩, band_zero_proj.symm⟩
      · exact ⟨_, ⟨pointIndex r 1, congrArg Bundle.TotalSpace.proj
          (gradingSphere_pointIndex r 1).1⟩, band_one_proj.symm⟩
    · rintro (⟨x, -, -⟩ | ⟨x, ⟨i, rfl⟩, rfl⟩)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
      refine ⟨(mem_image r).2 ?_, bordism.outFace_mem_boundary _⟩
      obtain ⟨b, rfl⟩ := (pointIndex r).surjective i
      have h := congrArg (fun q ↦ domain.val (bordism.outFace (Bundle.TotalSpace.proj q)))
        (gradingSphere_pointIndex r b).1
      fin_cases b
      · exact ⟨0, by simp, ((val_band (by simp)).symm.trans
          (congrArg domain.val band_zero_proj)).trans h.symm⟩
      · exact ⟨1, by simp, ((val_band (by simp)).symm.trans
          (congrArg domain.val band_one_proj)).trans h.symm⟩
  omega := omega r
  omega_inFace f h _ := by
    have : IsEmpty (DecoratedSurface.empty r).Punctured :=
      ⟨fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x.1⟩
    obtain ⟨c, hc⟩ := RelativeCohomologyOne.mk_surjective (omega r)
    rw [← hc]
    refine (congrArg RelativeCohomologyOne.mk
      (Subtype.ext (funext fun τ ↦ isEmptyElim (τ (stdSimplex.vertex 0))) :
        (⟨_, RelativeCohomologyOne.cochainPullback_mem_cocycles h c⟩ :
          relativeCocycles _ _ _) = 0)).trans (map_zero _)
  omega_outFace := omega_outFace r
  omega_meridian e γ hγ := by
    rcases e with e | e
    · exact e.elim0
    obtain rfl : e = 0 := Subsingleton.elim _ _
    exact omega_meridian r γ hγ
  admissible x _ := by
    refine Or.inl ⟨Sum.inr 0, ?_, ?_⟩
    · have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
      rw [Int.cast_zero, zero_mul] at h
      exact h
    · have : PreconnectedSpace domain.Space :=
        Subtype.preconnectedSpace
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial

/-- The class vanishes on paths between base points in the lower half. -/
theorem pathValue_eq_zero (p q : (cobordism r).Complement) (γ : Path p q)
    (hp : p.1 ∈ (cobordism r).basePoints) (hq : q.1 ∈ (cobordism r).basePoints)
    (h : ∀ t, domain.val (γ t).1 2 ≤ 0) :
    RelativeCohomologyOne.pathValue γ hp hq (cobordism r).omega = 0 := by
  obtain rfl : p = q := subsingleton_basePoints r hp hq
  set τ := Hurewicz.pathSimplex γ with hτ
  have hs : ∀ u, -(circleFunction (domain.val (τ u).1)) ∈ Complex.slitPlane := fun u ↦
    Or.inl (by rw [Complex.neg_re]; exact neg_pos.2 (circleFunction_re_neg (h _)))
  have hL := logIncrement_eq (unit r) τ
    ⟨fun u ↦ Complex.log (-(circleFunction (domain.val (τ u).1))) + π * Complex.I,
      ((((contDiff_circleFunction.continuous.comp
        (domain.continuous_val.comp continuous_subtype_val)).comp τ.continuous).neg).clog hs).add
        continuous_const⟩ (fun u ↦ by
      have hne : circleFunction (domain.val (τ u).1) ≠ 0 := (unit r (τ u)).2
      show Complex.exp (_ + _) = circleFunction (domain.val (τ u).1)
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hne), Complex.exp_pi_mul_I]
      ring) 0 1
  show turnDegree r (logIncrement (unit r) τ 0 1) = 0
  rw [hL]
  have hv : ∀ i : Fin 2, τ (simplexVertex i) = p := fun i ↦ by
    fin_cases i <;> simp [hτ, Hurewicz.pathSimplex, simplexVertex]
  simp [hv]

/-- The band is parallel to the plane, to the left of the arc. -/
theorem band_planar (e : (graph r).Strand) (t : ℝ) (ht : t ∈ (graph r).domain e) :
    ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) domain.val ((graph r).curve e t) ((graph r).band e t).2 =
        a • planeFraming
          (differential (collarModel 2) (𝓡 3) domain.val ((graph r).curve e t)
            ((graph r).velocity e t)) := by
  rcases e with e | e
  · exact e.elim0
  have := halfAngle_pos
  refine ⟨(2 * halfAngle)⁻¹, by positivity, ?_⟩
  refine (differential_val_band ht).trans ?_
  show _ = _ • planeFraming (differential (collarModel 2) (𝓡 3) domain.val (band t).proj
    (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band s).proj) (Icc 0 1) t (1 : ℝ)))
  rw [differential_val_velocity ht, planeFraming_tangent, inv_smul_smul₀ (by positivity)]

/-- The graph lies in the upper half of the plane. -/
theorem val_image {x : domain.Space} (hx : x ∈ (graph r).image) :
    domain.val x 1 = 0 ∧ 0 < domain.val x 2 := by
  obtain ⟨t, ht, e⟩ := (mem_image r).1 hx
  rw [← e]
  refine ⟨by simp [point], ?_⟩
  simp [point]
  linarith [Real.cos_le_one (angle t)]

end Canon.BallArc
