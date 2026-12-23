import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A level function on the surgery along a circle of its level surface

In a box whose first coordinate is a function of the sphere the unit circle of the middle slice
lies in the zero level. After surgery along the tube of the box round this circle the function,
multiplied by a positive weight, extends over the new solid torus with the value
`sin (2 π t)` times a positive function: the zero level gets two meridian discs.

## Main definitions

* `Canon.SphereHandle.handleValue`: the function on the new solid torus.

## Main results

* `Canon.SphereHandle.exists_handleFunction`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The squared distance from the unit circle of the slice `x₀ = 0`. -/
def circleDistSq (y : E3) : ℝ := (√(y 1 ^ 2 + y 2 ^ 2) - 1) ^ 2 + y 0 ^ 2

/-- A positive smooth function which is the square root from `1 / 8` on. -/
def smoothRoot (s : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (16 * s - 1) * (√s - 1 / 4)

/-- The weight: one away from the circle, and such that weight times the distance is smooth. -/
def weight (y : E3) : ℝ := smoothRoot (circleDistSq y) / √(circleDistSq y)

/-- The function on the new solid torus. -/
def handleValue (p : ℝ × ℂ) : ℝ :=
  Real.sin (2 * Real.pi * p.1) * smoothRoot (‖p.2‖ ^ 2 / (4 * (1 + ‖p.2‖ ^ 2)))

lemma continuous_circleDistSq : Continuous circleDistSq := by unfold circleDistSq; fun_prop

lemma contDiff_smoothRoot : ContDiff ℝ ∞ smoothRoot := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (1 / 16) with h | h
  · refine (contDiffAt_const (c := (1 / 4 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with t ht
    rw [smoothRoot, Real.smoothTransition.zero_of_nonpos (by linarith [show t < 1 / 16 from ht]),
      zero_mul, add_zero]
  · have hs : s ≠ 0 := by linarith
    unfold smoothRoot
    exact contDiffAt_const.add
      ((Real.smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)).mul
        ((Real.contDiffAt_sqrt hs).sub contDiffAt_const))

lemma smoothRoot_pos (s : ℝ) : 0 < smoothRoot s := by
  have h1 := Real.smoothTransition.le_one (16 * s - 1)
  have h2 := Real.smoothTransition.nonneg (16 * s - 1)
  rcases lt_or_ge s (1 / 16) with h | h
  · rw [smoothRoot, Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · have : (1 : ℝ) / 4 ≤ √s := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    rw [smoothRoot]
    nlinarith

lemma smoothRoot_of_le {s : ℝ} (h : 1 / 8 ≤ s) : smoothRoot s = √s := by
  rw [smoothRoot, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma circleDistSq_pos {y : E3} (h : ¬(y 0 = 0 ∧ y 1 ^ 2 + y 2 ^ 2 = 1)) :
    0 < circleDistSq y := by
  unfold circleDistSq
  rcases em (y 0 = 0) with h0 | h0
  · have : √(y 1 ^ 2 + y 2 ^ 2) - 1 ≠ 0 := fun e ↦ h ⟨h0, Real.sqrt_eq_one.1 (sub_eq_zero.1 e)⟩
    positivity
  · positivity

lemma weight_pos {y : E3} (h : 0 < circleDistSq y) : 0 < weight y :=
  div_pos (smoothRoot_pos _) (Real.sqrt_pos.2 h)

lemma weight_of_le {y : E3} (h : 1 / 8 ≤ circleDistSq y) : weight y = 1 := by
  rw [weight, smoothRoot_of_le h, div_self (Real.sqrt_ne_zero'.2 (by linarith))]

lemma contDiffAt_weight {y : E3} (h : 0 < circleDistSq y) : ContDiffAt ℝ ∞ weight y := by
  rcases lt_or_ge (1 / 8) (circleDistSq y) with h' | h'
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_circleDistSq).mem_nhds h'] with z hz
    exact weight_of_le (le_of_lt hz)
  · have hr : y 1 ^ 2 + y 2 ^ 2 ≠ 0 := fun e ↦ by
      simp only [circleDistSq, e, Real.sqrt_zero] at h'
      nlinarith [sq_nonneg (y 0)]
    have hd : ContDiffAt ℝ ∞ circleDistSq y := by
      unfold circleDistSq
      exact (((by fun_prop : ContDiff ℝ ∞ fun z : E3 ↦ z 1 ^ 2 + z 2 ^ 2).contDiffAt.sqrt hr).sub
        contDiffAt_const).pow 2 |>.add (by fun_prop : ContDiff ℝ ∞ fun z : E3 ↦ z 0 ^ 2).contDiffAt
    exact (contDiff_smoothRoot.contDiffAt.comp y hd).div (hd.sqrt h.ne') (Real.sqrt_ne_zero'.2 h)

lemma circleDistSq_cylinder {p : ℝ × ℂ} (hp : -1 < p.2.re) :
    circleDistSq (SliceBox.cylinder p) = ‖p.2‖ ^ 2 := by
  rw [circleDistSq, SliceBox.sq_add_sq_cylinder, Real.sqrt_sq (by linarith),
    show SliceBox.cylinder p 0 = p.2.im by simp [SliceBox.cylinder], ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- The weighted height on the tube is the function on the new solid torus. -/
lemma weight_mul_tube (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    SliceBox.tube (u, r * unitPoint t) 0 * weight (SliceBox.tube (u, r * unitPoint t)) =
      handleValue (t, r * unitPoint u) := by
  have hn : ∀ v, ‖(r : ℂ) * unitPoint v‖ = r := fun v ↦ by
    rw [norm_mul, Complex.norm_real, unitPoint, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr.le]
  set k := 1 / 2 * (√(1 + r ^ 2))⁻¹ with hk
  have hs : squeeze (1 / 2) ((r : ℂ) * unitPoint t) = k • ((r : ℂ) * unitPoint t) := by
    rw [squeeze_eq (by norm_num), hn]
  have hk0 : 0 < k * r := by positivity
  have hd : circleDistSq (SliceBox.tube (u, r * unitPoint t)) = (k * r) ^ 2 := by
    rw [SliceBox.tube, circleDistSq_cylinder
      (by linarith [(abs_lt.1 (SliceBox.squeeze_re_abs_lt ((r : ℂ) * unitPoint t)).1).1]), hs,
      norm_smul, hn, Real.norm_of_nonneg (by positivity)]
  have h0 : SliceBox.tube (u, r * unitPoint t) 0 = k * r * Real.sin (2 * Real.pi * t) := by
    simp only [SliceBox.tube, SliceBox.cylinder, hs, Matrix.cons_val]
    simp [unitPoint, Complex.exp_im]
    ring
  rw [weight, hd, h0, Real.sqrt_sq hk0.le, handleValue]
  have : (k * r) ^ 2 = r ^ 2 / (4 * (1 + r ^ 2)) := by
    rw [hk, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  simp only [hn, this]
  have : k ≠ 0 := (pos_of_mul_pos_left hk0 hr.le).ne'
  field_simp

lemma norm_tube_le (p : ℝ × ℂ) : ‖SliceBox.tube p‖ ≤ 2 := by
  obtain ⟨hre, him⟩ := SliceBox.squeeze_re_abs_lt p.2
  obtain ⟨h1, h2⟩ := abs_lt.1 hre
  obtain ⟨h3, h4⟩ := abs_lt.1 him
  have h := SliceBox.sq_add_sq_cylinder (p.1, squeeze (1 / 2) p.2)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, SliceBox.tube]
  simp only [show SliceBox.cylinder (p.1, squeeze (1 / 2) p.2) 0 = (squeeze (1 / 2) p.2).im by
    simp [SliceBox.cylinder]]
  nlinarith

lemma contDiff_handleValue : ContDiff ℝ ∞ handleValue := by
  unfold handleValue
  refine (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ Real.sin (2 * Real.pi * p.1)).mul
    (contDiff_smoothRoot.comp ?_)
  exact (contDiff_norm_sq ℝ).comp contDiff_snd |>.div
    (contDiff_const.mul (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)))
      fun p ↦ by positivity

/-- In a box `Φ` in which the function `f` is the first coordinate about the tube, the surgery along
the tube of
the box carries a smooth function which is `f` times a positive function off the new core and
`handleValue` on the new solid torus. -/
theorem exists_handleFunction {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {o' : ManifoldOrientation (𝓡 3) N} {Φ : E3 → SphereThree}
    (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ)
    {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfΦ : ∀ y, ‖y‖ ≤ 2 → f (Φ y) = y 0)
    {σ : Fin 1 → ℝ × ℂ → N} {ψ : SphereThree → N}
    (h : IsSurgeryExchange (ManifoldOrientation.sphere 3) o' (fun _ p ↦ Φ (SliceBox.tube p)) σ ψ) :
    ∃ (g : N → ℝ) (W : SphereThree → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ q ∉ tubeCores fun (_ : Fin 1) p ↦ Φ (SliceBox.tube p),
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ W q ∧ 0 < W q ∧ g (ψ q) = W q * f q) ∧
      ∀ p, g (σ 0 p) = handleValue p := by
  set τ : Fin 1 → ℝ × ℂ → SphereThree := fun _ p ↦ Φ (SliceBox.tube p) with hτ
  let W : SphereThree → ℝ := extend Φ weight 1
  have hWΦ : ∀ y, W (Φ y) = weight y := hinj.extend_apply _ _
  have hcore : ∀ {y : E3}, Φ y ∉ tubeCores τ → 0 < circleDistSq y := fun {y} hy ↦ by
    refine circleDistSq_pos fun ⟨h0, h1⟩ ↦ hy (mem_iUnion.2 ⟨0, ?_⟩)
    obtain ⟨z, hz⟩ := Circle.exp_surjective ⟨⟨y 1, y 2⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]; linear_combination h1)⟩
    refine ⟨z / (2 * Real.pi), congrArg Φ ?_⟩
    have hz' := congrArg (fun c : Circle ↦ (c : ℂ)) hz
    simp only [Circle.coe_exp] at hz'
    have hc := congrArg Complex.re hz'
    have hs := congrArg Complex.im hz'
    rw [Complex.exp_ofReal_mul_I_re] at hc
    rw [Complex.exp_ofReal_mul_I_im] at hs
    ext i
    fin_cases i <;> simp [SliceBox.tube, SliceBox.cylinder, squeeze_zero, h0, hc, hs,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hWsm : ∀ q ∉ tubeCores τ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ W q ∧ 0 < W q := fun q hq ↦ by
    by_cases hr : q ∈ range Φ
    · obtain ⟨y, rfl⟩ := hr
      refine ⟨?_, by rw [hWΦ]; exact weight_pos (hcore hq)⟩
      have hl := hΦ y
      refine ((contDiffAt_weight (hcore hq)).contMDiffAt.comp_of_eq hl.localInverse_contMDiffAt
        (hl.localInverse_eventuallyEq_left.self_of_nhds)).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
      exact (congrArg W hz).symm.trans (hWΦ _)
    · refine ⟨?_, by show 0 < extend Φ weight 1 q; rw [extend_apply' _ _ _ hr]; exact one_pos⟩
      have hK : IsCompact {y | circleDistSq y ≤ 1 / 8} := by
        refine Metric.isCompact_of_isClosed_isBounded
          (isClosed_le continuous_circleDistSq continuous_const)
          ((Metric.isBounded_closedBall (x := (0 : E3)) (r := 3)).subset fun y hy ↦ ?_)
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
          Fin.sum_univ_three]
        simp only [mem_ofPred_eq, circleDistSq] at hy
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2))),
          Real.sqrt_nonneg (y 1 ^ 2 + y 2 ^ 2), sq_nonneg (√(y 1 ^ 2 + y 2 ^ 2) - 1),
          sq_nonneg (y 0), sq_nonneg (√(y 1 ^ 2 + y 2 ^ 2) - 2)]
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hK.image hΦ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, e⟩ ↦ hr ⟨y, e⟩] with z hz
      show extend Φ weight 1 z = 1
      by_cases hz' : z ∈ range Φ
      · obtain ⟨y, rfl⟩ := hz'
        rw [hinj.extend_apply]
        exact weight_of_le (not_le.1 fun e ↦ hz ⟨y, e, rfl⟩).le
      · exact extend_apply' _ _ _ hz'
  have hex : ∀ i t u, ∀ r : ℝ, 0 < r → True →
      (W * f) (τ i (u, r * unitPoint t)) = handleValue (t, r * unitPoint u) :=
    fun i t u r hr _ ↦ by
      simp only [Pi.mul_apply, hτ, hWΦ, hfΦ _ (norm_tube_le _), mul_comm (weight _)]
      exact weight_mul_tube t u hr
  have : Nonempty SphereThree := ⟨Φ 0⟩
  obtain ⟨g, hg, hgσ⟩ := h.exists_map (W * f) (fun _ ↦ handleValue) (P := fun _ ↦ True)
    (fun i t z ↦ by simp [handleValue, mul_add, Real.sin_add_two_pi]) hex
  refine ⟨g, W, fun x ↦ ?_, fun q hq ↦ ⟨(hWsm q hq).1, (hWsm q hq).2, hg q hq⟩,
    fun p ↦ hgσ 0 p trivial⟩
  rcases h.exists_preimage_or_core x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · have hl := h.isLocalDiffeomorphAt q hq
    refine ((contDiff_mul.contMDiff.contMDiffAt.comp q
      ((hWsm q hq).1.prodMk_space (hf q))).comp_of_eq hl.localInverse_contMDiffAt
      (hl.localInverse_eventuallyEq_left.self_of_nhds)).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right, hl.localInverse_contMDiffAt.continuousAt
      |>.preimage_mem_nhds (h.source_tubes.isOpen_compl_tubeCores.mem_nhds
        (by
          show hl.localInverse (ψ q) ∉ tubeCores _
          rw [show hl.localInverse (ψ q) = q from hl.localInverse_eventuallyEq_left.self_of_nhds]
          exact hq))] with z hz hz'
    exact (congrArg g hz).symm.trans (hg _ hz')
  · have hl := h.target_tubes.isLocalDiffeomorph i (t, 0)
    refine ((contDiff_handleValue.contMDiff _).comp_of_eq hl.localInverse_contMDiffAt
      (hl.localInverse_eventuallyEq_left.self_of_nhds)).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (congrArg g hz).symm.trans (hgσ 0 _ trivial)

end Canon.SphereHandle

end
