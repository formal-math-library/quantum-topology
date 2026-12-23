import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartLevelLines
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ShellChart
import Canon.Other.Proofs.Lemmas.Skein.Encircling.Stack
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Window
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Windows in a shell of a three-manifold

A shell chart of a three-manifold carries the shell `1 / 2 < ‖y‖ < 2` of space onto the points
where a function is between these values, the function becoming the norm. Windows of the shell
then give positive charts in which the function is affine in one coordinate. A loop round such a
window in one sphere bounds a disc on the other side of the sphere, so it is a trivial circle when
the link meets the nearby spheres only in the middle of the window.

## Main definitions

* `Canon.Skein.Shell.IsShellChart`, `Canon.Skein.Shell.shellChart`

## Main results

* `Canon.Skein.Shell.IsShellChart.mk_axisMeridian`
* `Canon.Skein.Shell.crossings_of_lines`
-/

noncomputable section

open Set Function Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Shell

open LineKink (Space framed)
open Level (Plane join across)
open Encircling

/-- The open shell of space between the radii a half and two. -/
def shell : Set Space := {y | ‖y‖ ∈ Ioo (1 / 2 : ℝ) 2}

lemma isOpen_shell : IsOpen shell := isOpen_Ioo.preimage continuous_norm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The map `Ψ` carries the shell onto the points where `Lev` is between a half and two, keeping
the orientation, and `Lev` becomes the norm. -/
structure IsShellChart (o : ManifoldOrientation (𝓡 3) M) (Lev : M → ℝ) (Ψ : Space → M) :
    Prop where
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Lev
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ shell
  injOn : InjOn Ψ shell
  preservesOrientationAt : ∀ y ∈ shell, PreservesOrientationAt (standardOrientation 3) o Ψ y
  level_eq : ∀ y ∈ shell, Lev (Ψ y) = ‖y‖
  mem_image : ∀ x, Lev x ∈ Ioo (1 / 2 : ℝ) 2 → x ∈ Ψ '' shell

variable {Lev : M → ℝ} {Ψ : Space → M}

/-- A positive embedding into the shell, moved by a shell chart, is a positive embedding. -/
lemma IsShellChart.isPositiveEmbedding_comp (h : IsShellChart o Lev Ψ) {f : Space → Space}
    (hf : IsPositiveEmbedding (standardOrientation 3) f) (hr : ∀ p, f p ∈ shell) :
    IsPositiveEmbedding o (Ψ ∘ f) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (h.contMDiffOn.comp_contMDiff hf.2.1 hr)
    (fun p q e => hf.1.injective (h.injOn (hr p) (hr q) e)) fun p => ?_
  exact (h.preservesOrientationAt _ (hr p)).comp (hf.isOrientationPreserving p)
    ((h.contMDiffOn.contMDiffAt (isOpen_shell.mem_nhds (hr p))).mdifferentiableAt (by simp))
    (hf.2.1.mdifferentiableAt (by simp))

/-- The linear map of space that puts the second axis first, scaled by `d`, and the first one
last, scaled by `l`. -/
def boxScale (d l : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[d * p 1, p 2, l * p 0]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp <;> ring }

variable {d d' l : ℝ}

@[simp] lemma boxScale_apply (d l : ℝ) (p : Space) : boxScale d l p = !₂[d * p 1, p 2, l * p 0] :=
  rfl

lemma isPositiveEmbedding_boxScale (hd : 0 < d) (hl : 0 < l) :
    IsPositiveEmbedding (standardOrientation 3) (boxScale d l) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (boxScale d l).contDiff.contMDiff
    (fun p q e => ?_) fun p => ?_
  · ext i
    have h0 := congrArg (fun y : Space => y 0) e
    have h1 := congrArg (fun y : Space => y 1) e
    have h2 := congrArg (fun y : Space => y 2) e
    simp [hd.ne', hl.ne'] at h0 h1 h2
    fin_cases i <;> assumption
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, e]
    positivity

lemma boxScale_mem_modelBox (hd : 0 < d) (hd1 : d ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) {p : Space}
    (hp : p ∈ modelBox) : boxScale d l p ∈ modelBox := by
  intro i
  fin_cases i
  · show |d * p 1| < 1
    rw [abs_mul, abs_of_pos hd]
    nlinarith [hp 1, abs_nonneg (p 1)]
  · exact hp 2
  · show |l * p 0| < 1
    rw [abs_mul, abs_of_pos hl]
    nlinarith [hp 0, abs_nonneg (p 0)]

lemma boxScale_comp_windowMap (d l w : ℝ) :
    boxScale d l ∘ windowMap 0 w = boxScale (d * w) l := by
  funext p
  ext i
  fin_cases i <;> simp [windowMap, Encircling.planeMap, mul_assoc]

variable {O : Space ≃ₗᵢ[ℝ] Space} {c s ε : ℝ}

/-- The chart of a window of the shell in which the first coordinate moves along the radius. -/
def shellChart (Ψ : Space → M) (O : Space ≃ₗᵢ[ℝ] Space) (c s ε : ℝ) : Space → M :=
  Ψ ∘ shellMap O c s ε ∘ boxScale 1 1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
lemma shellChart_of_mem {q : Space} (hq : q ∈ modelBox) :
    shellChart Ψ O c s ε q = Ψ ((s + ε * q 0) • O (capPoint c (q 1) (q 2))) := by
  show Ψ (shellMap O c s ε (boxScale 1 1 q)) = _
  rw [shellMap_of_mem (boxScale_mem_modelBox one_pos le_rfl one_pos le_rfl hq)]
  simp

lemma shellMap_mem_shell (hc : 0 < c) (hε : 0 < ε) (hlo : 1 / 2 ≤ s - 3 * ε)
    (hhi : s + 3 * ε ≤ 2) (p : Space) : shellMap O c s ε p ∈ shell := by
  have h := abs_lt.1 (Torus.squash_abs_lt (p 2))
  show ‖shellMap O c s ε p‖ ∈ Ioo (1 / 2 : ℝ) 2
  rw [norm_shellMap hc hε (by linarith)]
  constructor <;> nlinarith

/-- A window of the shell is a positive chart. -/
lemma IsShellChart.isPositiveEmbedding_window (h : IsShellChart o Lev Ψ)
    (hO : LinearMap.det O.toLinearEquiv.toLinearMap = 1) (hc : 0 < c) (hε : 0 < ε)
    (hlo : 1 / 2 ≤ s - 3 * ε) (hhi : s + 3 * ε ≤ 2) :
    IsPositiveEmbedding o (Ψ ∘ shellMap O c s ε) :=
  h.isPositiveEmbedding_comp (isPositiveEmbedding_shellMap hc hε (by linarith) hO)
    (shellMap_mem_shell hc hε hlo hhi)

lemma IsShellChart.isPositiveEmbedding_shellChart (h : IsShellChart o Lev Ψ)
    (hO : LinearMap.det O.toLinearEquiv.toLinearMap = 1) (hc : 0 < c) (hε : 0 < ε)
    (hlo : 1 / 2 ≤ s - 3 * ε) (hhi : s + 3 * ε ≤ 2) :
    IsPositiveEmbedding o (shellChart Ψ O c s ε) :=
  have hw := h.isPositiveEmbedding_window hO hc hε hlo hhi
  (isPositiveEmbedding_boxScale one_pos one_pos).comp hw.2.1 hw.1.injective
    hw.isOrientationPreserving

/-- In a window the level is the radius. -/
lemma IsShellChart.level_window (h : IsShellChart o Lev Ψ) (hc : 0 < c) (hε : 0 < ε)
    (hlo : 1 / 2 ≤ s - 3 * ε) (hhi : s + 3 * ε ≤ 2) {p : Space} (hp : p ∈ modelBox) :
    Lev (Ψ (shellMap O c s ε p)) = s + ε * p 2 := by
  rw [h.level_eq _ (shellMap_mem_shell hc hε hlo hhi p), norm_shellMap hc hε (by linarith),
    Torus.squash_eq_self (hp 2).le]

lemma IsShellChart.level_shellChart (h : IsShellChart o Lev Ψ) (hc : 0 < c) (hε : 0 < ε)
    (hlo : 1 / 2 ≤ s - 3 * ε) (hhi : s + 3 * ε ≤ 2) {q : Space} (hq : q ∈ modelBox) :
    Lev (shellChart Ψ O c s ε q) = s + ε * q 0 := by
  show Lev (Ψ (shellMap O c s ε (boxScale 1 1 q))) = _
  rw [h.level_window hc hε hlo hhi (boxScale_mem_modelBox one_pos le_rfl one_pos le_rfl hq)]
  simp

section Framed

variable {T : Space → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A linear change of coordinates acts linearly on framed points. -/
lemma framed_comp_clm (hT : ContMDiff (𝓡 3) (𝓡 3) ∞ T) (D : Space →L[ℝ] Space)
    (q : Space × Space) : framed (𝓡 3) (T ∘ D) q = framed (𝓡 3) T (D q.1, D q.2) := by
  rw [framed, tangentMap_comp_at _ (hT.mdifferentiableAt (by simp))
    (D.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  exact congrArg (tangentMap (𝓡 3) (𝓡 3) T) (TotalSpace.ext rfl (heq_of_eq
    ((DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) q.2).trans
      (DFunLike.congr_fun D.fderiv q.2))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two maps that agree along a line carry its direction to the same framed point. -/
lemma framed_eq_of_line {f g : Space → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) {p v q w : Space}
    (h : ∀ᶠ u : ℝ in 𝓝 0, f (p + u • v) = g (q + u • w)) :
    framed (𝓡 3) f (p, v) = framed (𝓡 3) g (q, w) := by
  have key : ∀ (F : Space → M), ContMDiff (𝓡 3) (𝓡 3) ∞ F → ∀ a b : Space,
      framed (𝓡 3) F (a, b) = tangentMap 𝓘(ℝ) (𝓡 3) (fun u : ℝ => F (a + u • b)) ⟨0, (1 : ℝ)⟩ := by
    intro F hF a b
    have hl : HasFDerivAt (fun u : ℝ => a + u • b)
        (ContinuousLinearMap.toSpanSingleton ℝ b) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a |>.hasFDerivAt
    rw [show (fun u : ℝ => F (a + u • b)) = F ∘ fun u : ℝ => a + u • b from rfl,
      tangentMap_comp_at _ (hF.mdifferentiableAt (by simp))
        hl.differentiableAt.mdifferentiableAt, framed]
    refine congrArg (tangentMap (𝓡 3) (𝓡 3) F) (TotalSpace.ext (by simp [tangentMap]) ?_)
    refine heq_of_eq ?_
    show b = mfderiv 𝓘(ℝ) (𝓡 3) (fun u : ℝ => a + u • b) 0 (1 : ℝ)
    rw [mfderiv_eq_fderiv, hl.fderiv]
    exact (one_smul ℝ b).symm
  rw [key f hf, key g hg, tangentMap, tangentMap]
  have he : (fun u : ℝ => f (p + u • v)) =ᶠ[𝓝 0] fun u : ℝ => g (q + u • w) := h
  rw [he.mfderiv_eq]
  refine TotalSpace.ext ?_ HEq.rfl
  exact he.self_of_nhds

end Framed

/-- The swap of the first two axes with the reversal of the third, a rotation. -/
def polarSwap : Space ≃ₗᵢ[ℝ] Space where
  toFun p := !₂[p 1, p 0, -p 2]
  invFun p := !₂[p 1, p 0, -p 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    show ‖(!₂[p 1, p 0, -p 2] : Space)‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp
    ring

@[simp] lemma polarSwap_apply (p : Space) : polarSwap p = !₂[p 1, p 0, -p 2] := rfl

lemma det_polarSwap : LinearMap.det polarSwap.toLinearEquiv.toLinearMap = 1 := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, e]

variable [T2Space M] {R : Type*} [CommRing R] {A : Rˣ} {δ : ℝ} {n : ℕ} {x : Fin n → ℝ}
  {C : Set (TangentBundle (𝓡 3) M)} {L L₀ : FramedLink (𝓡 3) M}

omit [T2Space M] in
/-- **A loop in a sphere.** Where a link meets the spheres near one only in the middle of a
window, a loop there framed along the radius is a trivial circle. -/
theorem IsShellChart.mk_axisMeridian (h : IsShellChart o Lev Ψ)
    (hO : LinearMap.det O.toLinearEquiv.toLinearMap = 1) (hc : 0 < c) (hε : 0 < ε)
    (hlo : 1 / 2 ≤ s - 3 * ε) (hhi : s + 3 * ε ≤ 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : ∀ i, |x i| < 3 / 8) (hC : ∀ z ∈ C, ε * δ ≤ |Lev z.proj - s|)
    (h₀ : HoldsInBox (shellChart Ψ O c s ε ∘ boxScale δ 1) C (planarLift (rowLines x)) L₀)
    (ha : HoldsInBox (shellChart Ψ O c s ε ∘ boxScale δ 1) C
      (planarLift (rowLines x) ∪ axisMeridian 0) L) :
    SkeinModule.mk o R A L =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • SkeinModule.mk o R A L₀ := by
  set K : ℝ := 3 / 8 with hK
  set φ := shellChart Ψ O c s ε ∘ boxScale δ 1
  set ψ := Ψ ∘ shellMap (polarSwap.trans O) (K / c) s (ε * δ)
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hle : ε * δ ≤ ε := mul_le_of_le_one_right hε.le hδ1
  have hKc : 0 < K / c := div_pos (by norm_num [hK]) hc
  have hψ : IsPositiveEmbedding o ψ := h.isPositiveEmbedding_window (by
    rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans, LinearMap.det_comp, hO,
      det_polarSwap, one_mul]) hKc hεδ (by linarith) (by linarith)
  have hφ : IsPositiveEmbedding o φ :=
    have hT := h.isPositiveEmbedding_shellChart hO hc hε hlo hhi
    (isPositiveEmbedding_boxScale hδ one_pos).comp hT.2.1 hT.1.injective
      hT.isOrientationPreserving
  have hbox : ∀ p ∈ modelBox, φ p = Ψ ((s + ε * δ * p 1) • O (capPoint c (p 2) (p 0))) :=
    fun p hp => by
      show shellChart Ψ O c s ε (boxScale δ 1 p) = _
      rw [shellChart_of_mem (boxScale_mem_modelBox hδ hδ1 one_pos le_rfl hp)]
      simp [mul_assoc]
  -- the window from the other pole
  have hinv : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 ≠ 0 →
      capPoint (K / c) (K * b / (a ^ 2 + b ^ 2)) (K * a / (a ^ 2 + b ^ 2)) =
        polarSwap (capPoint c a b) := fun hab => by
    rw [capPoint_inversion hKc (by norm_num [hK]) hab, div_div_cancel₀ (by norm_num [hK])]
    rfl
  refine SkeinModule.mk_trivialCircleExtension ⟨ψ, hψ, disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    have hlev : Lev z.proj = s + ε * δ * p 2 :=
      (congrArg Lev e.symm).trans (h.level_window hKc hεδ (by linarith) (by linarith) hp)
    rcases h₀.2.subset hz with hzC | ⟨q, ⟨⟨⟨i, hi⟩, h2, -⟩, hb⟩, rfl⟩
    · have := hC z hzC
      rw [hlev, add_sub_cancel_left, abs_mul, abs_of_pos hεδ] at this
      nlinarith [hp 2]
    · change ψ p = φ q.1 at e
      change q.1 0 = x i at hi
      rw [hbox _ hb, h2] at e
      have hr : shellMap (polarSwap.trans O) (K / c) s (ε * δ) p ∈ shell :=
        shellMap_mem_shell hKc hεδ (by linarith) (by linarith) p
      have hr' : (s + ε * δ * q.1 1) • O (capPoint c 0 (q.1 0)) ∈ shell := by
        have := abs_lt.1 (hb 1)
        show ‖(s + ε * δ * q.1 1) • O (capPoint c 0 (q.1 0))‖ ∈ Ioo (1 / 2 : ℝ) 2
        rw [norm_smul, O.norm_map, norm_capPoint hc, mul_one, Real.norm_eq_abs,
          abs_of_pos (by nlinarith)]
        constructor <;> nlinarith
      have e₁ := h.injOn hr hr' e
      have e₂ := congrArg norm e₁
      rw [shellMap_of_mem hp, norm_smul, norm_smul, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map, norm_capPoint hKc, norm_capPoint hc, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at e₂
      have hp2 := abs_lt.1 (hp 2)
      have hq1 := abs_lt.1 (hb 1)
      rw [abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)] at e₂
      rw [shellMap_of_mem hp, e₂, LinearIsometryEquiv.trans_apply] at e₁
      have e₃ : polarSwap (capPoint (K / c) (p 0) (p 1)) = capPoint c 0 (q.1 0) :=
        O.injective (smul_right_injective _ (by nlinarith) e₁)
      have e₄ : capPoint (K / c) (p 0) (p 1) = polarSwap (capPoint c 0 (q.1 0)) := by
        rw [← e₃]; ext j; fin_cases j <;> simp
      by_cases h0 : q.1 0 = 0
      · have := one_add_capPoint_pos hKc (p 0) (p 1)
        rw [e₄, h0] at this
        simp [capPoint, hc.ne'] at this
      · rw [← hinv (by positivity)] at e₄
        have := congrArg (fun y : Space => K / c * y 0 / (1 + y 2)) e₄
        simp only [(capPoint_coord hKc _ _).1] at this
        have hlt := hp 0
        rw [this, hi] at hlt
        have hx0 : x i ≠ 0 := hi ▸ h0
        rw [zero_pow two_ne_zero, zero_add, sq, mul_div_mul_right _ _ hx0, abs_div,
          div_lt_one (abs_pos.2 hx0)] at hlt
        linarith [hx i, le_abs_self K]
  · -- the loop is the model circle of that window
    rw [ha.2, inBox_union, image_union, ← union_assoc, ← h₀.2]
    refine congrArg (L₀.support ∪ ·) ?_
    have hmem : ∀ t, graphPt (polarPt (3 / 4) t) 0 ∈ modelBox := fun t =>
      graphPt_polarPt_mem (by norm_num) t
    set P : ℝ → Space := fun t => !₂[1 / 2 * Real.cos t, -(1 / 2 * Real.sin t), 0]
    have hP : ∀ t, P t ∈ modelBox := fun t i => by
      have h1 := Real.abs_cos_le_one t
      have h2 := Real.abs_sin_le_one t
      fin_cases i <;> simp [P, abs_mul] <;> linarith
    have heq : ∀ t, framed (𝓡 3) φ (graphPt (polarPt (3 / 4) t) 0, graphPt 0 1) =
        framed (𝓡 3) ψ (P t, vertical) := fun t => by
      refine framed_eq_of_line hφ.2.1 hψ.2.1 ?_
      have h1 : ∀ᶠ u : ℝ in 𝓝 0, graphPt (polarPt (3 / 4) t) 0 + u • graphPt 0 1 ∈ modelBox :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_modelBox.mem_nhds (by simpa [Pi.add_apply] using hmem t))
      have h2 : ∀ᶠ u : ℝ in 𝓝 0, P t + u • vertical ∈ modelBox :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_modelBox.mem_nhds (by simpa [Pi.add_apply, P] using hP t))
      filter_upwards [h1, h2] with u hu hv
      rw [hbox _ hu]
      show _ = Ψ (shellMap _ _ _ _ (P t + u • vertical))
      rw [shellMap_of_mem hv]
      have hsc := Real.sin_sq_add_cos_sq t
      have hab : (-(3 / 4 * Real.sin t)) ^ 2 + (3 / 4 * Real.cos t) ^ 2 = 9 / 16 := by
        linear_combination (9 / 16 : ℝ) * hsc
      have hc' := hinv (a := -(3 / 4 * Real.sin t)) (b := 3 / 4 * Real.cos t)
        (by rw [hab]; norm_num)
      rw [hab] at hc'
      have e0 : K * (3 / 4 * Real.cos t) / (9 / 16) = 1 / 2 * Real.cos t := by rw [hK]; ring
      have e1 : K * -(3 / 4 * Real.sin t) / (9 / 16) = -(1 / 2 * Real.sin t) := by rw [hK]; ring
      rw [e0, e1] at hc'
      rw [LinearIsometryEquiv.trans_apply,
        show (P t + u • vertical) 0 = 1 / 2 * Real.cos t by simp [P, vertical],
        show (P t + u • vertical) 1 = -(1 / 2 * Real.sin t) by simp [P, vertical],
        show (P t + u • vertical) 2 = u by simp [P, vertical],
        show (graphPt (polarPt (3 / 4) t) 0 + u • graphPt 0 1) 0 = 3 / 4 * Real.cos t by
          simp [graphPt, polarPt],
        show (graphPt (polarPt (3 / 4) t) 0 + u • graphPt 0 1) 1 = u by simp [graphPt],
        show (graphPt (polarPt (3 / 4) t) 0 + u • graphPt 0 1) 2 = -(3 / 4 * Real.sin t) by
          simp [graphPt, polarPt], hc']
      congr 3
      ext j
      fin_cases j <;> simp
    rw [show inBox (axisMeridian 0) = axisMeridian 0 from sep_eq_self_iff_mem_true.2 (by
      rintro _ ⟨t, rfl⟩; exact hmem t), axisMeridian, ← range_comp]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨P t, ⟨⟨?_, rfl⟩, hP t⟩, ?_⟩
      · simp [P]
        linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq t
      · exact (heq t).symm
    · rintro ⟨p, ⟨⟨hp, hp2⟩, -⟩, rfl⟩
      obtain ⟨t, hc', hs'⟩ : ∃ t, Real.cos t = 2 * p 0 ∧ Real.sin t = -(2 * p 1) := by
        set w : ℂ := ⟨2 * p 0, -(2 * p 1)⟩
        have hw : ‖w‖ = 1 := by
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
          linarith
        exact ⟨w.arg, by simpa [hw] using Complex.norm_mul_cos_arg w,
          by simpa [hw] using Complex.norm_mul_sin_arg w⟩
      refine ⟨t, ?_⟩
      show framed (𝓡 3) φ _ = framed (𝓡 3) ψ (p, vertical)
      rw [heq t]
      congr 2
      ext j
      fin_cases j <;> simp [P, hc', hs', hp2]

omit [T2Space M] in
/-- A link that near a level of a chart consists of lines over the points `B` crosses the level
transversally, once in each of them. -/
theorem crossings_of_lines {T : Space → M} (hT : IsPositiveEmbedding o T)
    (haff : ∀ q ∈ modelBox, Lev (T q) = s + ε * q 0) (hLev : Continuous Lev) (hε : ε ≠ 0)
    {r₀ η : ℝ} (hr₀ : |r₀| < 1) (hη : 0 < η) {B : Finset Plane}
    (hB : ∀ b ∈ B, ∀ j, |b j| < 1)
    (honly : ∀ y ∈ L.image, |Lev y - (s + ε * r₀)| < η → ∃ b ∈ B, ∃ r : ℝ, |r| < 1 ∧ y = T (join r b))
    (hmem : ∀ b ∈ B, T (join r₀ b) ∈ L.image) :
    (L.image ∩ Lev ⁻¹' {s + ε * r₀}).encard = B.card ∧
      ∀ i t, Lev (L.curve i t) = s + ε * r₀ →
        deriv (fun u => Lev (L.curve i u)) t ≠ 0 := by
  have hjb : ∀ b ∈ B, ∀ r : ℝ, |r| < 1 → join r b ∈ modelBox := fun b hb r hr j => by
    fin_cases j
    exacts [by simpa [join] using hr, by simpa [join] using hB b hb 0,
      by simpa [join] using hB b hb 1]
  have hlev : ∀ b ∈ B, ∀ r : ℝ, |r| < 1 → Lev (T (join r b)) = s + ε * r := fun b hb r hr => by
    rw [haff _ (hjb b hb r hr), Level.join_zero]
  have hsol : ∀ y ∈ L.image, Lev y = s + ε * r₀ → ∃ b ∈ B, y = T (join r₀ b) :=
      fun y hy hys => by
    obtain ⟨b, hb, r, hr, rfl⟩ := honly y hy (by rw [hys, sub_self, abs_zero]; exact hη)
    rw [hlev b hb r hr] at hys
    exact ⟨b, hb, by rw [mul_left_cancel₀ hε (add_left_cancel hys)]⟩
  refine ⟨?_, fun i t ht => ?_⟩
  · rw [show L.image ∩ Lev ⁻¹' {s + ε * r₀} = (fun b => T (join r₀ b)) '' B from
        Subset.antisymm (fun y hy => by
            obtain ⟨b, hb, e⟩ := hsol y hy.1 hy.2
            exact ⟨b, hb, e.symm⟩)
          (image_subset_iff.2 fun b hb => ⟨hmem b hb, hlev b hb r₀ hr₀⟩),
      InjOn.encard_image (fun b _ b' _ e => by simpa using congrArg across (hT.1.injective e)),
      encard_coe_eq_coe_finsetCard]
  · obtain ⟨b, hb, hp⟩ := hsol (L.curve i t)
      (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)) ht
    replace hp : L.curve i t = T (join r₀ b) := hp
    have hcont : Continuous (L.curve i) := (L.contMDiff_curve i).continuous
    set γ : ℝ → Space := fun u => invFun T (L.curve i u)
    have hnear : ∀ᶠ u in 𝓝 t, T (γ u) = L.curve i u ∧ γ u ∈ modelBox ∧ across (γ u) ∈ B := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((hT.1.isOpenMap _ isOpen_modelBox).mem_nhds
          (hp ▸ mem_image_of_mem T (hjb b hb r₀ hr₀))),
        ((hLev.comp hcont).sub continuous_const).abs.continuousAt.eventually_lt
          (f := fun u => |Lev (L.curve i u) - (s + ε * r₀)|) continuousAt_const (show _ < η by
            simpa [ht] using hη)] with u hu hu'
      obtain ⟨q, hq, e⟩ := hu
      have hγ : γ u = q := by
        show invFun T _ = q
        rw [← e, leftInverse_invFun hT.1.injective q]
      obtain ⟨b', hb', r, -, e'⟩ :=
        honly _ (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_range_self u⟩)) hu'
      rw [hγ]
      refine ⟨e, hq, ?_⟩
      rw [hT.1.injective (e.trans e'), Level.across_join]
      exact hb'
    have hγc : ContinuousAt γ t :=
      (Level.contDiffAt_chart_band hT i (hp ▸ mem_range_self _)).1.continuousAt
    have hγt : γ t = join r₀ b := by
      show invFun T _ = _
      rw [hp, leftInverse_invFun hT.1.injective _]
    have hconst : ∀ᶠ u in 𝓝 t, across (γ u) = b := by
      have hfin : IsClosed ((B : Set Plane) \ {b}) := B.finite_toSet.sdiff.isClosed
      filter_upwards [hnear, (across.continuous.continuousAt.comp hγc).eventually
        (hfin.isOpen_compl.mem_nhds (by simp [hγt]))] with u hu hu'
      by_contra hne
      exact hu' ⟨hu.2.2, hne⟩
    intro hd
    have hγd : HasDerivAt γ (deriv γ t) t :=
      ((Level.contDiffAt_chart_band hT i (hp ▸ mem_range_self _)).1.differentiableAt
        (by simp)).hasDerivAt
    have h0 : deriv γ t 0 = 0 := by
      have h1 : HasDerivAt (fun u => s + ε * γ u 0) (ε * deriv γ t 0) t :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hγd).const_mul ε).const_add s
      have h2 : (fun u => Lev (L.curve i u)) =ᶠ[𝓝 t] fun u => s + ε * γ u 0 :=
        hnear.mono fun u hu => by
          show Lev (L.curve i u) = s + ε * γ u 0
          rw [← hu.1, haff _ hu.2.1]
      rw [h2.deriv_eq, h1.deriv] at hd
      exact (mul_eq_zero.1 hd).resolve_left hε
    have h12 : across (deriv γ t) = 0 :=
      (across.hasFDerivAt.comp_hasDerivAt t hγd).unique
        ((hasDerivAt_const t b).congr_of_eventuallyEq hconst)
    have hzero : deriv γ t = 0 := by
      rw [← Level.join_across (deriv γ t), h0, h12]
      ext j; fin_cases j <;> simp [join]
    refine (L.isFramedLinkBand.independent i t).ne_zero 0 ?_
    show curveVelocity (𝓡 3) (L.curve i) t = 0
    have he : L.curve i =ᶠ[𝓝 t] T ∘ γ := hnear.mono fun u hu => hu.1.symm
    rw [curveVelocity, he.mfderiv_eq, mfderiv_comp t (hT.2.1.mdifferentiableAt (by simp))
      hγd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    show mfderiv (𝓡 3) (𝓡 3) T (γ t) (fderiv ℝ γ t 1) = 0
    rw [← deriv, hzero]
    exact ContinuousLinearMap.map_zero _

end Canon.Skein.Shell
