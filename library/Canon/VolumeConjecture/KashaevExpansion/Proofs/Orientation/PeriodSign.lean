/-
The sign of the periods of an equivariant map near an end.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The sign of the periods of an equivariant map near an end

Let `F` be a map of a slab `ℝ² × (α, β)` to space with positive Jacobian that turns the two unit
translations of the plane into horizontal translations by `v` and `w`, and whose height passes a
level between two planes of the slab. Then `v` and `w` are positively oriented: Stokes's theorem
on a period box makes the determinant of `v` and `w` the integral of a non-negative density times
the Jacobian.

## Main results

* `VolumeConjecture.Expansion.Orientation.det_periods_pos`
-/

noncomputable section

open Set MeasureTheory

namespace VolumeConjecture.Expansion.Orientation

/-- Triples of real numbers, with the supremum norm. -/
abbrev E3 : Type := Fin 3 → ℝ

/-- The unit vector along an axis. -/
abbrev ax (i : Fin 3) : E3 := Pi.single i (1 : ℝ)

variable {F : E3 → E3} {α β : ℝ}

/-- A partial derivative of a coordinate of `F`. -/
def partialDeriv (F : E3 → E3) (i j : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ F x (ax j) i

/-- The slab is open. -/
theorem isOpen_slab (α β : ℝ) : IsOpen {x : E3 | x 2 ∈ Ioo α β} :=
  isOpen_Ioo.preimage (continuous_apply 2)

/-- The derivative of a partial derivative on the slab, symmetric in the two directions. -/
theorem hasFDerivAt_partialDeriv (hF : ContDiffOn ℝ 2 F {x | x 2 ∈ Ioo α β}) {x : E3}
    (hx : x 2 ∈ Ioo α β) :
    (∀ i j, HasFDerivAt (partialDeriv F i j) (fderiv ℝ (partialDeriv F i j) x) x) ∧
      ∀ i j l, fderiv ℝ (partialDeriv F i j) x (ax l) = fderiv ℝ (partialDeriv F i l) x (ax j) := by
  have hat : ContDiffAt ℝ 2 F x := hF.contDiffAt ((isOpen_slab α β).mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hat.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : ∀ i j, HasFDerivAt (partialDeriv F i j)
      (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ E3 (ax j))).comp
        (fderiv ℝ (fderiv ℝ F) x)) x := fun i j =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ E3 (ax j))).hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨fun i j => (h i j).differentiableAt.hasFDerivAt, fun i j l => ?_⟩
  rw [(h i j).fderiv, (h i l).fderiv]
  exact congrFun ((hat.isSymmSndFDerivAt (by simp)) (ax l) (ax j)) i

/-- The partial derivatives are continuous on the slab. -/
theorem continuousOn_partialDeriv (hF : ContDiffOn ℝ 2 F {x | x 2 ∈ Ioo α β}) (i j : Fin 3) :
    ContinuousOn (partialDeriv F i j) {x | x 2 ∈ Ioo α β} :=
  (continuous_apply i).comp_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen (isOpen_slab α β) (by norm_num)).clm_apply
      continuousOn_const)

/-- Translating by a horizontal unit vector does not change the derivative. -/
theorem partialDeriv_add {v : E3} {a : Fin 3}
    (hv : ∀ x, x 2 ∈ Ioo α β → F (x + ax a) = F x + v) {x : E3} (hx : x 2 ∈ Ioo α β)
    (i j : Fin 3) : partialDeriv F i j (x + ax a) = partialDeriv F i j x := by
  have h : fderiv ℝ F (x + ax a) = fderiv ℝ F x := by
    rw [← fderiv_comp_add_right (ax a), Filter.EventuallyEq.fderiv_eq
      (f₁ := fun y => F (y + ax a)) (f := fun y => F y + v)
      (Filter.eventuallyEq_of_mem ((isOpen_slab α β).mem_nhds hx) fun y hy => hv y hy),
      fderiv_add_const]
  rw [partialDeriv, h, partialDeriv]

/-- The area form of the two horizontal coordinates on a horizontal plane. -/
def planeArea (F : E3 → E3) (x : E3) : ℝ :=
  partialDeriv F 0 0 x * partialDeriv F 1 1 x - partialDeriv F 0 1 x * partialDeriv F 1 0 x

/-- The integral of the area form over a period square is the determinant of the periods. -/
theorem integral_planeArea (hF : ContDiffOn ℝ 2 F {x | x 2 ∈ Ioo α β}) {v w : E3}
    (ha : ∀ x, x 2 ∈ Ioo α β → F (x + ax 0) = F x + v)
    (hb : ∀ x, x 2 ∈ Ioo α β → F (x + ax 1) = F x + w) {c : ℝ} (hc : c ∈ Ioo α β) :
    ∫ p in (0 : ℝ)..1, ∫ q in (0 : ℝ)..1, planeArea F ![p, q, c] = v 0 * w 1 - v 1 * w 0 := by
  have hmem : ∀ p : ℝ × ℝ, (![p.1, p.2, c] : E3) 2 ∈ Ioo α β := fun p => hc
  set ι : ℝ × ℝ → E3 := fun p => ![p.1, p.2, c] with hι
  set L : ℝ × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ax 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ax 1) with hL
  have hιd : ∀ p, HasFDerivAt ι L p := fun p => by
    have e : ι = fun p => L p + c • ax 2 := by
      funext p i
      fin_cases i <;> simp [hι, hL]
    rw [e]
    exact L.hasFDerivAt.add_const _
  have hιc : Continuous ι := continuous_iff_continuousAt.2 fun p => (hιd p).continuousAt
  have hM : ∀ i j, Continuous fun p : ℝ × ℝ => partialDeriv F i j (ι p) := fun i j =>
    (continuousOn_partialDeriv hF i j).comp_continuous hιc hmem
  have hFι : ∀ i, Continuous fun p : ℝ × ℝ => F (ι p) i := fun i =>
    (continuous_apply i).comp (hF.continuousOn.comp_continuous hιc hmem)
  have hdF : ∀ i p, HasFDerivAt (fun p => F (ι p) i)
      (((ContinuousLinearMap.proj i).comp (fderiv ℝ F (ι p))).comp L) p := fun i p =>
    HasFDerivAt.comp (g := fun x => F x i) p
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _
        ((hF.contDiffAt ((isOpen_slab α β).mem_nhds (hmem p))).differentiableAt
          (by norm_num)).hasFDerivAt) (hιd p)
  have hdM : ∀ j p, HasFDerivAt (fun p => partialDeriv F 1 j (ι p))
      ((fderiv ℝ (partialDeriv F 1 j) (ι p)).comp L) p := fun j p =>
    HasFDerivAt.comp (g := partialDeriv F 1 j) p
      ((hasFDerivAt_partialDeriv hF (hmem p)).1 1 j) (hιd p)
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (fun p => F (ι p) 0 * partialDeriv F 1 1 (ι p))
    (fun p => -(F (ι p) 0 * partialDeriv F 1 0 (ι p))) _ _ 0 0 1 1 ∅ countable_empty
    ((hFι 0).mul (hM 1 1)).continuousOn ((hFι 0).mul (hM 1 0)).neg.continuousOn
    (fun p _ => (hdF 0 p).mul (hdM 1 p)) (fun p _ => ((hdF 0 p).mul (hdM 0 p)).neg) ?_
  · have hval : ∀ p : ℝ × ℝ, L (1, 0) = ax 0 ∧ L (0, 1) = ax 1 := fun p => by simp [hL]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, (hval 0).1, (hval 0).2,
      ContinuousLinearMap.proj_apply] at key
    have hint : ∀ p q : ℝ, planeArea F ![p, q, c] =
        F (ι (p, q)) 0 * fderiv ℝ (partialDeriv F 1 1) (ι (p, q)) (ax 0) +
          partialDeriv F 1 1 (ι (p, q)) * fderiv ℝ F (ι (p, q)) (ax 0) 0 +
          -(F (ι (p, q)) 0 * fderiv ℝ (partialDeriv F 1 0) (ι (p, q)) (ax 1) +
            partialDeriv F 1 0 (ι (p, q)) * fderiv ℝ F (ι (p, q)) (ax 1) 0) := fun p q => by
      rw [(hasFDerivAt_partialDeriv hF (hmem (p, q))).2 1 1 0, planeArea]
      simp only [partialDeriv, hι]
      ring
    simp only [hint]
    rw [key]
    have h0 : ∀ t, F (ι (1, t)) = F (ι (0, t)) + v := fun t => by
      rw [← ha _ (hmem (0, t))]
      congr 1; funext i; fin_cases i <;> simp [hι]
    have h1 : ∀ t, F (ι (t, 1)) = F (ι (t, 0)) + w := fun t => by
      rw [← hb _ (hmem (t, 0))]
      congr 1; funext i; fin_cases i <;> simp [hι]
    have hP0 : ∀ t, partialDeriv F 1 1 (ι (1, t)) = partialDeriv F 1 1 (ι (0, t)) := fun t => by
      rw [← partialDeriv_add ha (hmem (0, t)) 1 1]
      congr 1; funext i; fin_cases i <;> simp [hι]
    have hP1 : ∀ t, partialDeriv F 1 0 (ι (t, 1)) = partialDeriv F 1 0 (ι (t, 0)) := fun t => by
      rw [← partialDeriv_add hb (hmem (t, 0)) 1 0]
      congr 1; funext i; fin_cases i <;> simp [hι]
    have hline0' : Continuous fun t : ℝ => partialDeriv F 1 1 (ι (0, t)) :=
      (hM 1 1).comp (continuous_const.prodMk continuous_id)
    have hline1' : Continuous fun t : ℝ => partialDeriv F 1 0 (ι (t, 0)) :=
      (hM 1 0).comp (continuous_id.prodMk continuous_const)
    have hline0 : ∫ t in (0 : ℝ)..1, partialDeriv F 1 1 (ι (0, t)) = w 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (ι (0, t)) 1)
        (fun t _ => ?_) (hline0'.intervalIntegrable _ _), h1 0]
      · simp
      · have h := (hdF 1 (0, t)).comp_hasDerivAt
          (f := ContinuousLinearMap.inr ℝ ℝ ℝ) t (ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt
        simpa [partialDeriv, hL, Function.comp_def] using h
    have hline1 : ∫ t in (0 : ℝ)..1, partialDeriv F 1 0 (ι (t, 0)) = v 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (ι (t, 0)) 1)
        (fun t _ => ?_) (hline1'.intervalIntegrable _ _), h0 0]
      · simp
      · have h := (hdF 1 (t, 0)).comp_hasDerivAt
          (f := ContinuousLinearMap.inl ℝ ℝ ℝ) t (ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt
        simpa [partialDeriv, hL, Function.comp_def] using h
    have hi : ∀ (i : Fin 3) (g : ℝ → ℝ × ℝ), Continuous g → ∀ j,
        IntervalIntegrable (fun t => F (ι (g t)) i * partialDeriv F 1 j (ι (g t))) volume 0 1 :=
      fun i g hg j => (((hFι i).comp hg).mul ((hM 1 j).comp hg)).intervalIntegrable _ _
    have e0 : ((∫ t in (0 : ℝ)..1, F (ι (1, t)) 0 * partialDeriv F 1 1 (ι (1, t))) -
        ∫ t in (0 : ℝ)..1, F (ι (0, t)) 0 * partialDeriv F 1 1 (ι (0, t))) = v 0 * w 1 := by
      rw [← intervalIntegral.integral_sub (hi 0 _ (by fun_prop) 1) (hi 0 _ (by fun_prop) 1),
        ← hline0, ← intervalIntegral.integral_const_mul]
      simp only [h0, hP0, Pi.add_apply, add_mul, add_sub_cancel_left]
    have e1 : ((∫ t in (0 : ℝ)..1, -(F (ι (t, 1)) 0 * partialDeriv F 1 0 (ι (t, 1)))) -
        ∫ t in (0 : ℝ)..1, -(F (ι (t, 0)) 0 * partialDeriv F 1 0 (ι (t, 0)))) =
          -(v 1 * w 0) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg, neg_sub_neg,
        ← neg_sub, ← intervalIntegral.integral_sub (hi 0 _ (by fun_prop) 0)
          (hi 0 _ (by fun_prop) 0),
        ← hline1, ← intervalIntegral.integral_mul_const]
      simp only [h1, hP1, Pi.add_apply, add_mul, add_sub_cancel_left, mul_comm]
    linear_combination e0 + e1
  · refine (ContinuousOn.congr (f := fun p => planeArea F (ι p)) ?_ fun p _ => ?_)
      |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    · exact (((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))).continuousOn
    · simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hL,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero, zero_add]
      rw [(hasFDerivAt_partialDeriv hF (x := ι p) (hmem p)).2 1 1 0]
      simp only [planeArea, partialDeriv]
      ring

/-- **The sign of the periods.** A map of a slab with positive Jacobian that turns the unit
translations into horizontal translations by `v` and `w`, and passes a level in height between
two planes, has positively oriented periods. -/
theorem det_periods_pos (hF : ContDiffOn ℝ 2 F {x | x 2 ∈ Ioo α β})
    (hdet : ∀ x, x 2 ∈ Ioo α β → 0 < (Matrix.of fun i j => partialDeriv F i j x).det)
    {v w : E3} (hv : v 2 = 0) (hw : w 2 = 0)
    (ha : ∀ x, x 2 ∈ Ioo α β → F (x + ax 0) = F x + v)
    (hb : ∀ x, x 2 ∈ Ioo α β → F (x + ax 1) = F x + w)
    {c₀ c₁ h : ℝ} (hc₀ : c₀ ∈ Ioo α β) (hc₁ : c₁ ∈ Ioo α β) (hc : c₀ ≤ c₁)
    (hlow : ∀ x, x 2 = c₀ → F x 2 ≤ h) (hhigh : ∀ x, x 2 = c₁ → h + 1 ≤ F x 2) :
    0 < v 0 * w 1 - v 1 * w 0 := by
  set S := fun t : ℝ => Real.smoothTransition (t - h) with hS
  have hSd : ContDiff ℝ 2 S := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hS' : ∀ t, 0 ≤ deriv S t :=
    fun t => Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by linarith)
  set U := {x : E3 | x 2 ∈ Ioo α β}
  set a : E3 := ![0, 0, c₀] with hadef
  set b : E3 := ![1, 1, c₁] with hbdef
  have hab : a ≤ b := fun i => by fin_cases i <;> simp [hadef, hbdef, hc]
  have hsub : Icc a b ⊆ U := fun x hx =>
    ⟨hc₀.1.trans_le (hx.1 2), (hx.2 2).trans_lt hc₁.2⟩
  have hbox : ∀ y : E3, y ∈ (Set.pi univ fun i => Ioo (a i) (b i)) → y ∈ U := fun y hy =>
    hsub ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
  let M := fun i j => partialDeriv F i j
  let C : Fin 3 → E3 → ℝ := ![fun x => M 0 1 x * M 1 2 x - M 0 2 x * M 1 1 x,
    fun x => M 0 2 x * M 1 0 x - M 0 0 x * M 1 2 x, planeArea F]
  let V : Fin 3 → E3 → ℝ := fun i x => S (F x 2) * C i x
  have hCc : ∀ i, ContinuousOn (C i) U := fun i => by
    have hM := continuousOn_partialDeriv hF
    fin_cases i
    · exact ((hM 0 1).mul (hM 1 2)).sub ((hM 0 2).mul (hM 1 1))
    · exact ((hM 0 2).mul (hM 1 0)).sub ((hM 0 0).mul (hM 1 2))
    · exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  have hFc : ∀ i, ContinuousOn (fun x => F x i) U := fun i =>
    (continuous_apply i).comp_continuousOn hF.continuousOn
  have hVc : ∀ i, ContinuousOn (V i) U := fun i =>
    (hSd.continuous.comp_continuousOn (hFc 2)).mul (hCc i)
  -- the field has divergence the density times the Jacobian
  set D := fun x => deriv S (F x 2) * (Matrix.of fun i j => M i j x).det with hD
  have hdiv : ∀ x ∈ U, (∀ i, DifferentiableAt ℝ (V i) x) ∧
      ∑ i, fderiv ℝ (V i) x (ax i) = D x := by
    intro x hx
    obtain ⟨h1, hsym⟩ := hasFDerivAt_partialDeriv hF hx
    have hFd : HasFDerivAt (fun y => F y 2)
        ((ContinuousLinearMap.proj 2).comp (fderiv ℝ F x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp x
        ((hF.contDiffAt ((isOpen_slab α β).mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hSF := ((hSd.differentiable (by norm_num)) (F x 2)).hasDerivAt.comp_hasFDerivAt x hFd
    have hCd : ∀ i, HasFDerivAt (C i) (fderiv ℝ (C i) x) x := fun i => by
      refine DifferentiableAt.hasFDerivAt ?_
      have d := fun i j => (h1 i j).differentiableAt
      fin_cases i
      · exact ((d 0 1).mul (d 1 2)).sub ((d 0 2).mul (d 1 1))
      · exact ((d 0 2).mul (d 1 0)).sub ((d 0 0).mul (d 1 2))
      · exact ((d 0 0).mul (d 1 1)).sub ((d 0 1).mul (d 1 0))
    have hV : ∀ i, HasFDerivAt (V i) _ x := fun i => hSF.mul (hCd i)
    refine ⟨fun i => (hV i).differentiableAt, ?_⟩
    simp only [Fin.sum_univ_three, (hV _).fderiv]
    have c0 : fderiv ℝ (C 0) x = _ := ((h1 0 1).mul (h1 1 2)).sub ((h1 0 2).mul (h1 1 1)) |>.fderiv
    have c1 : fderiv ℝ (C 1) x = _ := ((h1 0 2).mul (h1 1 0)).sub ((h1 0 0).mul (h1 1 2)) |>.fderiv
    have c2 : fderiv ℝ (C 2) x = _ := ((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).mul (h1 1 0)) |>.fderiv
    rw [c0, c1, c2]
    simp only [hD, Matrix.det_fin_three, Matrix.of_apply, M, C, planeArea,
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hsym 1 2 1, hsym 1 2 0, hsym 0 2 0, hsym 0 2 1, hsym 0 1 0, hsym 1 1 0]
    simp only [partialDeriv]
    ring
  have hDc : ContinuousOn D U := by
    refine ((hSd.continuous_deriv (by norm_num)).comp_continuousOn (hFc 2)).mul ?_
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    have hM := continuousOn_partialDeriv hF
    fun_prop
  have key := integral_divergence_of_hasFDerivAt_off_countable' a b hab V
    (fun i => fderiv ℝ (V i)) ∅ countable_empty (fun i => (hVc i).mono hsub)
    (fun x hx i => ((hdiv x (hbox x hx.1)).1 i).hasFDerivAt)
    (((hDc.mono hsub).congr fun x hx => (hdiv x (hsub hx)).2).integrableOn_compact isCompact_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc fun x hx => (hdiv x (hsub hx)).2] at key
  -- the side faces cancel and the bottom face is zero
  have hper : ∀ i : Fin 3, i ≠ 2 → ∀ x, x 2 ∈ Ioo α β → V i (x + ax i) = V i x := by
    intro i hi x hx
    have hP : ∀ a : Fin 3, a ≠ 2 → ∀ p q, M p q (x + ax a) = M p q x := by
      intro a ha2 p q
      fin_cases a
      · exact partialDeriv_add ha hx p q
      · exact partialDeriv_add hb hx p q
      · exact absurd rfl ha2
    have hz : F (x + ax i) 2 = F x 2 := by
      fin_cases i
      · exact (congrFun (ha x hx) 2).trans (by simp [hv])
      · exact (congrFun (hb x hx) 2).trans (by simp [hw])
      · exact absurd rfl hi
    fin_cases i
    · simp only [Fin.zero_eta] at hz ⊢
      simp [V, C, hP 0 (by decide), hz]
    · simp only [Fin.mk_one] at hz ⊢
      simp [V, C, hP 1 (by decide), hz]
    · exact absurd rfl hi
  have hface : ∀ i : Fin 3, i ≠ 2 →
      ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), V i (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), V i (i.insertNth (a i) y)) = 0 := by
    intro i hi
    rw [sub_eq_zero]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have e : (i.insertNth (b i) y : E3) = i.insertNth (a i) y + ax i := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.single_eq_same]
        fin_cases j <;> simp_all [a, b]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [hj]
    rw [e]
    refine hper i hi _ ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi.symm
    rw [← hk, Fin.insertNth_apply_succAbove]
    exact ⟨hc₀.1.trans_le (by simpa [hk, hadef] using hy.1 k),
      (show y k ≤ b 2 by simpa [hk] using hy.2 k).trans_lt hc₁.2⟩
  have hins : ∀ (c : ℝ) (y : Fin 2 → ℝ), ((2 : Fin 3).insertNth c y : E3) = ![y 0, y 1, c] :=
    fun c y => by funext j; fin_cases j <;> rfl
  have hV2 : ∀ (c : ℝ) (r : ℝ), c ∈ Ioo α β → (∀ x : E3, x 2 = c → S (F x 2) = r) →
      ∫ y in Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove),
        V 2 ((2 : Fin 3).insertNth c y) = r * (v 0 * w 1 - v 1 * w 0) := by
    intro c r hcm hr
    have hcont : Continuous fun p : ℝ × ℝ => planeArea F ![p.1, p.2, c] :=
      (hCc 2).comp_continuous (by fun_prop) fun p => hcm
    rw [← integral_planeArea hF ha hb hcm,
      setIntegral_congr_fun (g := fun y => r * planeArea F ![y 0, y 1, c]) measurableSet_Icc
        (fun y _ => by simp [V, C, hins, hr _ (rfl : (![y 0, y 1, c] : E3) 2 = c)]),
      integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    rw [← setIntegral_prod (fun p : ℝ × ℝ => planeArea F ![p.1, p.2, c])
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    rw [← Measure.volume_eq_prod, ← (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.finTwoArrow.measurableEmbedding)]
    refine setIntegral_congr_set (Filter.EventuallyEq.of_eq (Set.ext fun y => ?_))
    have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
    have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
    simp [Pi.le_def, Fin.forall_fin_two, hadef, hbdef, MeasurableEquiv.finTwoArrow, h20, h21,
      and_assoc, and_left_comm]
  have hbot : ∀ x : E3, x 2 = c₀ → S (F x 2) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith [hlow x hx])
  have htop : ∀ x : E3, x 2 = c₁ → S (F x 2) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith [hhigh x hx])
  rw [Fin.sum_univ_three, hface 0 (by decide), hface 1 (by decide), zero_add, zero_add,
    hV2 _ 1 (by simpa [hbdef] using hc₁) (fun x hx => htop x (by simpa [hbdef] using hx)),
    hV2 _ 0 (by simpa [hadef] using hc₀) (fun x hx => hbot x (by simpa [hadef] using hx)),
    one_mul, zero_mul, sub_zero] at key
  rw [← key]
  -- the density is positive somewhere
  have hD0 : ∀ x ∈ Icc a b, 0 ≤ D x := fun x hx => mul_nonneg (hS' _) (hdet x (hsub hx)).le
  refine (setIntegral_nonneg measurableSet_Icc hD0).lt_of_ne fun h0 => ?_
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hD0)
    ((hDc.mono hsub).integrableOn_compact isCompact_Icc)).1 h0.symm
  have hz : ∀ x ∈ Icc a b, D x = 0 := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae (hDc.mono hsub) continuousOn_const ?_
    rw [← pi_univ_Icc, interior_pi_set finite_univ, closure_pi_set]
    refine Set.pi_mono fun i _ => ?_
    rw [interior_Icc, closure_Ioo]
    fin_cases i <;> simp [hadef, hbdef]
    exact fun he => by linarith [hlow ![0, 0, c₀] rfl, hhigh ![0, 0, c₀] (by simp [he])]
  set γ := fun s : ℝ => (![0, 0, s] : E3) with hγ
  have hγmem : ∀ s ∈ Icc c₀ c₁, γ s ∈ Icc a b := fun s hs => by
    constructor <;> intro i <;> fin_cases i <;> simp [hγ, hadef, hbdef, hs.1, hs.2]
  have hg : ∀ s ∈ Icc c₀ c₁, HasDerivAt (fun s => S (F (γ s) 2)) 0 s := fun s hs => by
    have hsU : γ s ∈ U := hsub (hγmem s hs)
    have hγd : HasDerivAt γ (ax 2) s := by
      have e : γ = fun s => s • ax 2 := by
        funext s i
        fin_cases i <;> simp [hγ]
      rw [e]
      simpa using (hasDerivAt_id' s).smul_const (ax 2)
    have hFd : HasDerivAt (fun s => F (γ s) 2) (fderiv ℝ F (γ s) (ax 2) 2) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp_hasDerivAt s
        (((hF.contDiffAt ((isOpen_slab α β).mem_nhds hsU)).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s hγd)
    refine (((hSd.differentiable (by norm_num)) (F (γ s) 2)).hasDerivAt.comp s hFd).congr_deriv ?_
    rcases mul_eq_zero.1 (hz _ (hγmem s hs)) with h | h
    · rw [h, zero_mul]
    · exact absurd h (hdet _ hsU).ne'
  have := constant_of_has_deriv_right_zero
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt) c₁ (right_mem_Icc.2 hc)
  rw [htop (γ c₁) rfl, hbot (γ c₀) rfl] at this
  exact one_ne_zero this

end VolumeConjecture.Expansion.Orientation

end
