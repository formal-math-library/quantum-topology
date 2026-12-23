import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridianNear
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PolePair

/-!
# Winding about two points of a great circle of the sphere

For two real numbers `a ≠ b` an affine function on the sphere vanishes exactly at the points of
the stereographic coordinates `a` and `b`. Its winding on a meridian of the first is one, on a
meridian of the second minus one and on a meridian of any other point zero.

## Main definitions

* `Canon.SpherePlane.pairFunction a b`.

## Main results

* `Canon.SpherePlane.pairFunction_eq_zero_iff`;
* `Canon.IsPointMeridian.increment_pairFunction_left`,
  `Canon.IsPointMeridian.increment_pairFunction_right`,
  `Canon.IsPointMeridian.increment_pairFunction_eq_zero`.
-/

noncomputable section

open Set Metric Module Filter
open scoped Manifold ContDiff Real Topology ComplexConjugate

namespace Canon

open SphereCurves (sphere₂)

namespace SpherePlane

/-- The point of the great circle in the plane `y = 0` with stereographic coordinate `a`. -/
def axisPoint (a : ℝ) : UnitSphere 2 := point !₂[a, 0]

/-- An affine function on space whose zeros on the sphere are the points `a` and `b` of the great
circle, minus the height `y` off that circle as imaginary part. -/
def pairFunction (a b : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨((a + b) * X 0 - (1 - X 2) - a * b * (1 + X 2)) / (b - a), X 1⟩

lemma continuous_pairFunction (a b : ℝ) : Continuous (pairFunction a b) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun X : EuclideanSpace ℝ (Fin 3) ↦
      (((a + b) * X 0 - (1 - X 2) - a * b * (1 + X 2)) / (b - a), X 1))

lemma pairFunction_symm (a b : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    pairFunction b a X = -1 * conj (pairFunction a b X) := by
  refine Complex.ext ?_ ?_
  · simp [pairFunction]
    rw [← neg_sub b a, div_neg]
    ring_nf
  · simp [pairFunction]

lemma axisPoint_injective : Function.Injective axisPoint := fun a b h ↦ by
  have := congrArg (fun X : UnitSphere 2 ↦ projection X) h
  simp only [axisPoint, point, projection_embedding] at this
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) this

lemma coe_axisPoint (a : ℝ) : (axisPoint a : EuclideanSpace ℝ (Fin 3)) =
    !₂[2 * a / (1 + a ^ 2), 0, (1 - a ^ 2) / (1 + a ^ 2)] := by
  ext i
  fin_cases i <;> simp [axisPoint, point, embedding]

lemma axisPoint_ne_southPole (a : ℝ) : axisPoint a ≠ SphereCurves.southPole := fun h ↦ by
  have h' := congrArg (fun X : UnitSphere 2 ↦ (X : EuclideanSpace ℝ (Fin 3)) 2) h
  have hd : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  simp [coe_axisPoint, SphereCurves.southPole] at h'
  field_simp at h'
  linarith

/-- A point of the great circle off the south pole is the point of its coordinate. -/
lemma eq_axisPoint {X : UnitSphere 2} (h1 : (X : EuclideanSpace ℝ (Fin 3)) 1 = 0)
    (h2 : 1 + (X : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0) :
    X = axisPoint ((X : EuclideanSpace ℝ (Fin 3)) 0 / (1 + (X : EuclideanSpace ℝ (Fin 3)) 2)) := by
  refine Subtype.ext ?_
  refine (embedding_projection (mem_sphere_zero_iff_norm.1 X.2)
    fun e ↦ h2 (by linarith)).symm.trans ?_
  show embedding _ = embedding _
  refine congrArg embedding ?_
  ext i
  fin_cases i <;> simp [projection, h1]

/-- At the point of the coordinate `w` the real part is a multiple of `(w - a) (b - w)`. -/
lemma pairFunction_axisPoint (a b w : ℝ) : pairFunction a b (axisPoint w) =
    ((2 * (w - a) * (b - w) / ((1 + w ^ 2) * (b - a)) : ℝ) : ℂ) := by
  rcases eq_or_ne b a with rfl | hab
  · exact Complex.ext (by rw [Complex.ofReal_re]; simp [pairFunction])
      (by rw [Complex.ofReal_im]; simp [pairFunction, coe_axisPoint])
  have hd : (1 : ℝ) + w ^ 2 ≠ 0 := by positivity
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
    simp [pairFunction, coe_axisPoint]
    have : b - a ≠ 0 := sub_ne_zero.2 hab
    field_simp
    ring
  · rw [Complex.ofReal_im]
    simp [pairFunction, coe_axisPoint]

/-- The zeros on the sphere are the two points. -/
theorem pairFunction_eq_zero_iff {a b : ℝ} (hab : a ≠ b) (X : UnitSphere 2) :
    pairFunction a b X = 0 ↔ X = axisPoint a ∨ X = axisPoint b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : (X : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa [pairFunction] using congrArg Complex.im h
    have hs := SphereCurves.sum_sq X
    have h2 : 1 + (X : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun e ↦ by
      have h0 : (X : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
        rw [h1, show (X : EuclideanSpace ℝ (Fin 3)) 2 = -1 by linarith] at hs
        nlinarith
      have hre := congrArg Complex.re h
      simp [pairFunction, h0, show (X : EuclideanSpace ℝ (Fin 3)) 2 = -1 by linarith,
        sub_ne_zero.2 (Ne.symm hab)] at hre
    have e := eq_axisPoint h1 h2
    set w := (X : EuclideanSpace ℝ (Fin 3)) 0 / (1 + (X : EuclideanSpace ℝ (Fin 3)) 2)
    rw [e, pairFunction_axisPoint] at h
    have hd : (1 : ℝ) + w ^ 2 ≠ 0 := by positivity
    have hz : (w - a) * (b - w) = 0 := by
      have h' := Complex.ofReal_eq_zero.1 h
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · linarith
      · exact absurd h'' (mul_ne_zero hd (sub_ne_zero.2 (Ne.symm hab)))
    rcases mul_eq_zero.1 hz with e' | e'
    · exact .inl (e.trans (congrArg axisPoint (sub_eq_zero.1 e')))
    · exact .inr (e.trans (congrArg axisPoint (sub_eq_zero.1 e').symm))
  · rintro (rfl | rfl) <;> simp [pairFunction_axisPoint]

/-- The frame at the point `a`: the point, the direction of increasing coordinate and `y`. -/
def axisFrameVector (a : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[2 * a / (1 + a ^ 2), 0, (1 - a ^ 2) / (1 + a ^ 2)],
    !₂[(1 - a ^ 2) / (1 + a ^ 2), 0, -(2 * a / (1 + a ^ 2))], !₂[0, 1, 0]]

lemma orthonormal_axisFrameVector (a : ℝ) : Orthonormal ℝ (axisFrameVector a) := by
  have hd : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [axisFrameVector, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;>
    (try field_simp) <;> (try ring)

/-- The frame as an orthonormal basis. -/
def axisFrame (a : ℝ) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (orthonormal_axisFrameVector a) (le_of_eq
    (Eq.symm ((orthonormal_axisFrameVector a).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp))))

lemma axisFrame_apply (a : ℝ) (i : Fin 3) : axisFrame a i = axisFrameVector a i := by
  simp [axisFrame]

lemma det_axisFrame_pos (a : ℝ) : 0 < (Matrix.of fun i ↦ (axisFrame a i).ofLp).det := by
  have hd : (0 : ℝ) < 1 + a ^ 2 := by positivity
  simp [axisFrame_apply, axisFrameVector, Matrix.det_fin_three]
  field_simp
  nlinarith

lemma axisCoordinate_axisFrame (a : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    axisCoordinate (axisFrame a) X =
      ⟨((1 - a ^ 2) * X 0 - 2 * a * X 2) / (1 + a ^ 2), X 1⟩ := by
  have h : ∀ i, (axisFrame a).repr X i = inner ℝ (axisFrameVector a i) X := fun i ↦ by
    rw [OrthonormalBasis.repr_apply_apply, axisFrame_apply]
  refine Complex.ext ?_ ?_ <;>
    simp only [axisCoordinate, h, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    simp [axisFrameVector, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma axisCoordinate_axisPoint (a w : ℝ) : axisCoordinate (axisFrame a) (axisPoint w) =
    ((2 * (w - a) * (1 + a * w) / ((1 + w ^ 2) * (1 + a ^ 2)) : ℝ) : ℂ) := by
  have h1 : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + w ^ 2 ≠ 0 := by positivity
  rw [axisCoordinate_axisFrame]
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
    simp [coe_axisPoint]
    field_simp
    ring
  · rw [Complex.ofReal_im]
    simp [coe_axisPoint]

end SpherePlane

open SpherePlane CircleWinding

variable {P : Set (UnitSphere 2)} {a b : ℝ}

/-- The winding of a function on a loop off a set is that on a homologous loop. -/
private lemma increment_comp_eq (g : C(↥Pᶜ, {z : ℂ // z ≠ 0})) {γ γ' : C(Circle, ↥Pᶜ)}
    (h : loopHomologyClass γ = loopHomologyClass γ') :
    increment (g.comp γ) = increment (g.comp γ') := by
  simpa [toHomologyHom_logClass] using congrArg (RelativeCohomologyOne.toHomologyHom
    (logClass g subsingleton_empty (AddMonoidHom.id ℂ))) h

/-- The function about `a` and `b` winds once on the meridians of `a`. -/
theorem IsPointMeridian.increment_pairFunction_left {γ : C(Circle, ↥Pᶜ)}
    (hγ : IsPointMeridian sphere₂ P (axisPoint a) γ) (hab : a ≠ b)
    (g : C(↥Pᶜ, {z : ℂ // z ≠ 0})) (hg : ∀ X, (g X : ℂ) = pairFunction a b X.1) :
    increment (g.comp γ) = 2 * π * Complex.I := by
  have hd : (0 : ℝ) < 1 + a ^ 2 := by positivity
  set U : Set (UnitSphere 2) := {X | 0 < 1 + (X : EuclideanSpace ℝ (Fin 3)) 2} ∩
    {X | 0 < (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) + a * (X : EuclideanSpace ℝ (Fin 3)) 0} ∩
    {X | 0 < (b * (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) -
      (X : EuclideanSpace ℝ (Fin 3)) 0) / (b - a)} with hU
  have hUo : IsOpen U := ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt continuous_const (by fun_prop))
  have haU : axisPoint a ∈ U := by
    have e : (1 : ℝ) + (1 - a ^ 2) / (1 + a ^ 2) = 2 / (1 + a ^ 2) := by field_simp; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq, coe_axisPoint]
    · simp [e]; positivity
    · simp [e]; field_simp; nlinarith
    · simp [e]
      have : b - a ≠ 0 := sub_ne_zero.2 hab.symm
      rw [show (b * (2 / (1 + a ^ 2)) - 2 * a / (1 + a ^ 2)) / (b - a) = 2 / (1 + a ^ 2) by
        field_simp]
      positivity
  obtain ⟨φ, hφ, hinj, hor, hP, h0, hrange, γ', hγ', hcl⟩ :=
    hγ.exists_near (hUo.mem_nhds haU)
  rw [increment_comp_eq g hcl]
  -- the meridian also avoids the other zero of the axis coordinate
  set Z : Set (UnitSphere 2) := P ∪ {X | axisCoordinate (axisFrame a) X = 0}
  have hcompare : ∀ X ∈ U, X ≠ axisPoint a → pairFunction a b X ≠ 0 →
      axisCoordinate (axisFrame a) X ≠ 0 ∧
        pairFunction a b X / axisCoordinate (axisFrame a) X ∈ Complex.slitPlane := by
    rintro X ⟨⟨hz, hx⟩, hy⟩ hXa hG
    simp only [mem_ofPred_eq] at hz hx hy
    rcases eq_or_ne ((X : EuclideanSpace ℝ (Fin 3)) 1) 0 with h1 | h1
    · have e := eq_axisPoint h1 hz.ne'
      set w := (X : EuclideanSpace ℝ (Fin 3)) 0 / (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) with hw
      have hwd : (0 : ℝ) < 1 + w ^ 2 := by positivity
      have hX0 : (X : EuclideanSpace ℝ (Fin 3)) 0 = w * (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) :=
        (div_mul_cancel₀ _ hz.ne').symm
      have hwa : w ≠ a := fun h ↦ hXa (h ▸ e)
      have hw1 : 0 < 1 + a * w := by rw [hX0] at hx; nlinarith
      have hwb : 0 < (b - w) / (b - a) := by
        rw [hX0, show b * (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) -
          w * (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) =
            (b - w) * (1 + (X : EuclideanSpace ℝ (Fin 3)) 2) by ring, mul_div_right_comm] at hy
        exact pos_of_mul_pos_left hy hz.le
      have hA : axisCoordinate (axisFrame a) (axisPoint w) ≠ 0 := by
        rw [axisCoordinate_axisPoint, Complex.ofReal_ne_zero]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hwa)) hw1.ne')
          (by positivity)
      rw [e]
      refine ⟨hA, ?_⟩
      rw [pairFunction_axisPoint, axisCoordinate_axisPoint, ← Complex.ofReal_div,
        Complex.ofReal_mem_slitPlane]
      have hk : 2 * (w - a) * (b - w) / ((1 + w ^ 2) * (b - a)) /
          (2 * (w - a) * (1 + a * w) / ((1 + w ^ 2) * (1 + a ^ 2))) =
            (b - w) / (b - a) * ((1 + a ^ 2) / (1 + a * w)) := by
        have h₂ : b - a ≠ 0 := sub_ne_zero.2 hab.symm
        have h₃ : w - a ≠ 0 := sub_ne_zero.2 hwa
        field_simp
      rw [hk]
      exact mul_pos hwb (div_pos hd hw1)
    · have hA : axisCoordinate (axisFrame a) (X : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun e ↦ h1 (by
        simpa [axisCoordinate_axisFrame] using congrArg Complex.im e)
      refine ⟨hA, ?_⟩
      by_contra hs
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      have him := congrArg Complex.im (div_mul_cancel₀ (pairFunction a b X) hA)
      rw [Complex.mul_im, hs.2, zero_mul, add_zero] at him
      simp [axisCoordinate_axisFrame, pairFunction] at him hs
      linarith [hs.1, (mul_eq_right₀ h1).1 him]
  have hne : ∀ x, x ≠ 0 → φ x ≠ axisPoint a := fun x hx e ↦ hx (hinj (e.trans h0.symm))
  have hG : ∀ x, x ≠ 0 → pairFunction a b (φ x) ≠ 0 := fun x hx ↦ by
    rw [← hg ⟨φ x, fun h ↦ hx ((hP x).1 h)⟩]
    exact (g _).2
  have hAφ : ∀ x, x ≠ 0 → axisCoordinate (axisFrame a) (φ x) ≠ 0 := fun x hx ↦
    (hcompare _ (hrange (mem_range_self x)) (hne x hx) (hG x hx)).1
  have hPZ : ∀ x, φ x ∈ Z ↔ x = 0 := fun x ↦
    ⟨fun h ↦ by_contra fun hx ↦ h.elim (fun h' ↦ hx ((hP x).1 h')) (hAφ x hx),
      fun h ↦ .inl ((hP x).2 h)⟩
  let γ'' : C(Circle, ↥Zᶜ) :=
    ⟨fun w ↦ ⟨(γ' w).1, fun h ↦ SegmentMeridian.circleVector_ne_zero w
      ((hPZ _).1 (hγ' w ▸ h))⟩, (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
  have hm : IsPointMeridian sphere₂ Z (axisPoint a) γ'' :=
    ⟨φ, hφ, hinj, hor, hPZ, h0, fun w ↦ hγ' w⟩
  have hs := hm.hasLogShift_axis (axisFrame a) (det_axisFrame_pos a)
    (by rw [axisFrame_apply, coe_axisPoint]; rfl) fun X hX ↦ .inr hX
  have hmem : ∀ w : Circle, pairFunction a b (γ' w).1 /
      axisCoordinate (axisFrame a) (γ' w).1 ∈ Complex.slitPlane ∧
        axisCoordinate (axisFrame a) (γ' w).1 ≠ 0 := fun w ↦ by
    rw [hγ' w]
    have hx := SegmentMeridian.circleVector_ne_zero w
    exact (hcompare _ (hrange (mem_range_self _)) (hne _ hx) (hG _ hx)).symm
  set q : ℝ → ℂ := fun t ↦ pairFunction a b (γ' (Circle.exp (2 * π * t))).1 /
    axisCoordinate (axisFrame a) (γ' (Circle.exp (2 * π * t))).1
  have hqc : Continuous q := by
    refine Continuous.div ((continuous_pairFunction a b).comp (by fun_prop))
      ((continuous_axisCoordinate _).comp (by fun_prop)) fun t ↦ (hmem _).2
  have hqp : Function.Periodic q 1 := fun t ↦ by
    simp only [q, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have h := hs.mul_slitPlane hqc hqp fun t ↦ (hmem _).1
  rw [increment_eq_of_hasLogShift (g.comp γ') (k := 1) ?_]
  · simp
  · refine (congrArg (HasLogShift · 1) (funext fun t ↦ ?_)).mp h
    show q t * _ = (g (γ' _) : ℂ)
    rw [hg]
    exact div_mul_cancel₀ _ (hmem _).2

/-- The function about `a` and `b` winds minus once on the meridians of `b`. -/
theorem IsPointMeridian.increment_pairFunction_right {γ : C(Circle, ↥Pᶜ)}
    (hγ : IsPointMeridian sphere₂ P (axisPoint b) γ) (hab : a ≠ b)
    (g : C(↥Pᶜ, {z : ℂ // z ≠ 0})) (hg : ∀ X, (g X : ℂ) = pairFunction a b X.1) :
    increment (g.comp γ) = -(2 * π * Complex.I) := by
  have hne : ∀ X : ↥Pᶜ, pairFunction b a X.1 ≠ 0 := fun X ↦ by
    rw [pairFunction_symm a b, ← hg X]
    simpa using (g X).2
  let g' : C(↥Pᶜ, {z : ℂ // z ≠ 0}) :=
    ⟨fun X ↦ ⟨pairFunction b a X.1, hne X⟩,
      ((continuous_pairFunction b a).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hne⟩
  have h := hγ.increment_pairFunction_left hab.symm g' fun X ↦ rfl
  obtain ⟨j, hj⟩ := exists_hasLogShift (f := fun t ↦ ((g'.comp γ) (Circle.exp (2 * π * t)) : ℂ))
    (by fun_prop) (fun t ↦ by simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi])
    fun t ↦ ((g'.comp γ) (Circle.exp (2 * π * t))).2
  have hj1 : j = 1 := by
    have := (increment_eq_of_hasLogShift _ hj).symm.trans h
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    exact_mod_cast (mul_eq_right₀ h2).1 this
  subst hj1
  rw [increment_eq_of_hasLogShift (g.comp γ) (k := -1) ?_]
  · simp
  · refine (congrArg (HasLogShift · (-1)) (funext fun t ↦ ?_)).mp
      (hj.conjugate.const_mul (c := -1) (by norm_num))
    show -1 * conj (pairFunction b a _) = (g (γ _) : ℂ)
    rw [← pairFunction_symm b a, hg]

/-- The function about `a` and `b` does not wind on the meridians of the other points. -/
theorem IsPointMeridian.increment_pairFunction_eq_zero {p : UnitSphere 2} {γ : C(Circle, ↥Pᶜ)}
    (hγ : IsPointMeridian sphere₂ P p γ) (hp : pairFunction a b p ≠ 0)
    (g : C(↥Pᶜ, {z : ℂ // z ≠ 0})) (hg : ∀ X, (g X : ℂ) = pairFunction a b X.1) :
    increment (g.comp γ) = 0 := by
  obtain ⟨φ, hφ, -, -, hP, h0, hw⟩ := hγ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hne : ∀ x, pairFunction a b (φ x) ≠ 0 := fun x ↦ by
    by_cases hx : x = 0
    · rwa [hx, h0]
    · rw [← hg ⟨φ x, fun h ↦ hx ((hP x).1 h)⟩]
      exact (g _).2
  have hf : Continuous fun x ↦ pairFunction a b (φ x) :=
    (continuous_pairFunction a b).comp (continuous_subtype_val.comp hc)
  have H : (g.comp γ).Homotopic (ContinuousMap.const Circle ⟨_, hne 0⟩) := ⟨{
    toFun := fun q ↦ ⟨pairFunction a b (φ ((1 - (q.1 : ℝ)) • unitVector q.2)), hne _⟩
    continuous_toFun := (hf.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z ↦ Subtype.ext (by simp [hg, hw, unitVector])
    map_one_left := fun z ↦ Subtype.ext (by simp) }⟩
  rw [increment_eq_of_homotopic H, increment_const]

end Canon

end
