import Canon.Other.Proofs.Lemmas.Skein.Bigon.Charts
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Corridors at the left edge of the bigon

The half plane is the part `x < 1` of the strip, by the arc tangent in the first coordinate. A
corridor with middle `m` and width function `w` consists of the points with `x < 1` and
`|y - m| < w x`; for a smooth positive `w` it is the range of a positive half plane chart.

## Main results

* `Canon.Skein.Bigon.isPositiveHalfPlaneChart_corridor`
* `Canon.Skein.Bigon.exists_corridor`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.Bigon

open SmoothDisc
open Real (arctan smoothTransition)

/-- The first strip coordinate of a point of the half plane in the whole chart of the left edge. -/
def arctanRamp (s : ℝ) : ℝ := 2 / π * arctan s

lemma contDiff_arctanRamp : ContDiff ℝ ∞ arctanRamp :=
  contDiff_const.mul Real.contDiff_arctan

lemma hasDerivAt_arctanRamp (s : ℝ) : HasDerivAt arctanRamp (2 / π * (1 / (1 + s ^ 2))) s :=
  (Real.hasDerivAt_arctan s).const_mul _

lemma arctanRamp_lt_one (s : ℝ) : arctanRamp s < 1 := by
  have := Real.arctan_lt_pi_div_two s
  rw [arctanRamp, div_mul_eq_mul_div, div_lt_one Real.pi_pos]
  linarith

lemma strictMono_arctanRamp : StrictMono arctanRamp :=
  fun _ _ h => mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)

lemma arctanRamp_zero : arctanRamp 0 = 0 := by simp [arctanRamp]

lemma arctanRamp_nonneg_iff {s : ℝ} : 0 ≤ arctanRamp s ↔ 0 ≤ s := by
  conv_lhs => rw [← arctanRamp_zero, strictMono_arctanRamp.le_iff_le]

lemma arctanRamp_mem {s : ℝ} (hs : 0 ≤ s) : arctanRamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨arctanRamp_nonneg_iff.2 hs, (arctanRamp_lt_one s).le⟩

/-- Every number between `0` and `1`, `1` excluded, is a value of the ramp. -/
lemma exists_arctanRamp_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ s, 0 ≤ s ∧ arctanRamp s = x := by
  refine ⟨Real.tan (π / 2 * x), Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2]), ?_⟩
  rw [arctanRamp, Real.arctan_tan (by nlinarith [Real.pi_pos, hx.1])
    (by nlinarith [Real.pi_pos, hx.2])]
  field_simp

/-- The whole chart of the left edge. -/
def leftChart (w : EuclideanHalfSpace 2) : bigon.punctured :=
  stripPoint (arctanRamp (w.1 0)) (w.1 1)

/-- The whole chart of the left edge in the plane of the disc. -/
def leftPlane (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stripPlane (arctanRamp (v 0)) (v 1)

lemma contDiff_leftPlane : ContDiff ℝ ∞ leftPlane := by
  have hx : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => arctanRamp (v 0) :=
    contDiff_arctanRamp.comp (contDiff_piLp_apply 2)
  have hy : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply 2
  exact contDiff_iff_contDiffAt.2 fun v => contDiffAt_planePoint
    (((contDiffAt_const.mul hx.contDiffAt).sub contDiffAt_const).mul
      (contDiff_stripScale.comp hy).contDiffAt)
    (hy.contDiffAt.mul (contDiff_stripScale.comp hy).contDiffAt)

/-- The chart keeps the orientation. -/
lemma cross_fderiv_leftPlane_pos (v : EuclideanSpace ℝ (Fin 2)) :
    0 < cross (fderiv ℝ leftPlane v (EuclideanSpace.single 0 1))
      (fderiv ℝ leftPlane v (EuclideanSpace.single 1 1)) := by
  have key : ∀ e : EuclideanSpace ℝ (Fin 2), fderiv ℝ leftPlane v e =
      stripVelocity (arctanRamp (v 0)) (v 1) (2 / π * (1 / (1 + v 0 ^ 2)) * e 0) (e 1) := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have h1 := (hasDerivAt_arctanRamp _).comp (0 : ℝ) (hi 0)
    have hP := (contDiff_leftPlane.differentiable (by simp) v).hasFDerivAt
    have h := hP.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact h.unique ((hasDerivAt_stripPlane h1 (hi 1)).congr_deriv (by simp))
  simp only [key, cross, stripVelocity, Canon.planePoint_zero, Canon.planePoint_one]
  have hs := stripScale_pos (v 1)
  simp
  positivity

/-- The part `x < 1` of the strip is the range of a positive half plane chart. -/
lemma isPositiveHalfPlaneChart_leftChart :
    IsPositiveHalfPlaneChart bigon.puncturedOrientation leftChart := by
  have hI : ∀ w : EuclideanHalfSpace 2, arctanRamp (w.1 0) ∈ Icc (0 : ℝ) 1 := fun w =>
    arctanRamp_mem w.2
  have hv : ∀ w : EuclideanHalfSpace 2, SmoothDisc.val (leftChart w).1 = leftPlane w.1 :=
    fun w => val_stripPoint (hI w) _
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ leftChart :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_halfPlane contDiff_leftPlane hv)
  refine ⟨?_, hsm, fun w => ?_⟩
  swap
  · refine isPositiveFrame_bigon hsm w (D := fderiv ℝ leftPlane w.1) (fun u => ?_)
      (cross_fderiv_leftPlane_pos w.1)
    exact differential_halfPlane (f := fun w => ((leftChart w).1 : SmoothDisc))
      contDiff_leftPlane hv w u
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun q => Canon.planePoint q.1 q.2
      left_inv := fun v => by refine Canon.plane_ext ?_ ?_ <;> simp
      right_inv := fun q => by refine Prod.ext ?_ ?_ <;> simp
      continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
      continuous_invFun := Canon.continuous_planePoint (by fun_prop) (by fun_prop) }
  have he : Topology.IsEmbedding fun w : EuclideanHalfSpace 2 => (arctanRamp (w.1 0), w.1 1) :=
    (((strictMono_arctanRamp.isEmbedding_of_ordConnected
      (isPreconnected_range contDiff_arctanRamp.continuous).ordConnected).prodMap
        Topology.IsEmbedding.id).comp e.isEmbedding).comp Topology.IsEmbedding.subtypeVal
  have hO : IsOpen {q : ℝ × ℝ | q.1 < 1} := isOpen_lt continuous_fst continuous_const
  refine isOpenEmbedding_stripPoint_comp
    (g := fun w : EuclideanHalfSpace 2 => (arctanRamp (w.1 0), w.1 1)) he hI hO
    fun q hq => ⟨?_, fun h => ?_⟩
  · rintro ⟨w, rfl⟩
    exact arctanRamp_lt_one _
  · obtain ⟨s, hs, e⟩ := exists_arctanRamp_eq ⟨hq.1, h⟩
    exact ⟨⟨!₂[s, q.2], by simpa using hs⟩, Prod.ext (by simpa using e) (by simp)⟩

/-- The map of the plane that folds the half plane into a corridor. -/
def corridorMap (m : ℝ) (w : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (v 0) (m + w (arctanRamp (v 0)) * (v 1 * stripScale (v 1)))

/-- The chart of the corridor with middle `m` and width function `w`. -/
def corridor (m : ℝ) (w : ℝ → ℝ) (p : EuclideanHalfSpace 2) : bigon.punctured :=
  leftChart (planeCoords (corridorMap m w p.1 0) (corridorMap m w p.1 1))

variable {m : ℝ} {w : ℝ → ℝ}

/-- A corridor is a positive half plane chart. -/
theorem isPositiveHalfPlaneChart_corridor (hw : ContDiff ℝ ∞ w) (hpos : ∀ x, 0 < w x) :
    IsPositiveHalfPlaneChart bigon.puncturedOrientation (corridor m w) := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 := contDiff_piLp_apply 2
  have hf : ContDiff ℝ ∞ (corridorMap m w) := contDiff_iff_contDiffAt.2 fun v =>
    contDiffAt_planePoint h0.contDiffAt
      (contDiffAt_const.add (((hw.comp contDiff_arctanRamp).comp h0).contDiffAt.mul
        (h1.mul (contDiff_stripScale.comp h1)).contDiffAt))
  refine isPositiveHalfPlaneChart_leftChart.comp
    (isPositiveHalfPlaneChart_planeCoords hf (fun v v' e => ?_)
      (fun v => by simp [corridorMap]) fun v => ?_)
  · have e0 : v 0 = v' 0 := by simpa [corridorMap] using congrArg (· 0) e
    have e1 : w (arctanRamp (v 0)) * (v 1 * stripScale (v 1)) =
        w (arctanRamp (v' 0)) * (v' 1 * stripScale (v' 1)) := by
      simpa [corridorMap] using congrArg (· 1) e
    rw [e0] at e1
    exact Canon.plane_ext e0 (mul_stripScale_injective (mul_left_cancel₀ (hpos _).ne' e1))
  · have key : ∀ e : EuclideanSpace ℝ (Fin 2), ∃ k : ℝ, fderiv ℝ (corridorMap m w) v e =
        Canon.planePoint (e 0) (k * e 0 + w (arctanRamp (v 0)) * stripScale (v 1) ^ 3 * e 1) := by
      intro e
      have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
      have hW := (((hw.differentiable (by simp)).comp
        (contDiff_arctanRamp.differentiable (by simp))) (v 0)).hasDerivAt
      have hσ : HasDerivAt (fun y => y * stripScale y) (stripScale (v 1) ^ 3) (v 1) :=
        ((hasDerivAt_id (v 1)).mul (hasDerivAt_stripScale (v 1))).congr_deriv (by
          simp only [id_eq]
          linear_combination (-(stripScale (v 1))) * stripScale_sq (v 1))
      have h2 := ((hW.comp_of_eq (0 : ℝ) (hi 0) (by simp)).mul
        (hσ.comp_of_eq (0 : ℝ) (hi 1) (by simp))).const_add m
      have hg : HasDerivAt (fun s : ℝ => corridorMap m w (v + s • e)) (Canon.planePoint (e 0)
          (deriv (w ∘ arctanRamp) (v 0) * (v 1 * stripScale (v 1)) * e 0 +
            w (arctanRamp (v 0)) * stripScale (v 1) ^ 3 * e 1)) 0 := by
        have e' : ∀ a b : ℝ, Canon.planePoint a b =
            a • Canon.planePoint 1 0 + b • Canon.planePoint 0 1 := fun a b => by
          refine Canon.plane_ext ?_ ?_ <;> simp
        rw [e', show (fun s : ℝ => corridorMap m w (v + s • e)) = _ from funext fun s => e' _ _]
        refine (((hi 0).smul_const _).add (h2.smul_const _)).congr_deriv ?_
        simp only [Function.comp_apply, zero_smul, add_zero]
        ring_nf
      have hP := (hf.differentiable (by simp) v).hasFDerivAt
      exact ⟨_, (hP.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique hg⟩
    obtain ⟨a, ha⟩ := key (EuclideanSpace.single 0 1)
    obtain ⟨b, hb⟩ := key (EuclideanSpace.single 1 1)
    simp [ha, hb, cross, hpos, stripScale_pos]

/-- The corridor in strip coordinates. -/
lemma stripInv_corridor (p : EuclideanHalfSpace 2) : stripInv (corridor m w p) =
    (arctanRamp (p.1 0), m + w (arctanRamp (p.1 0)) * (p.1 1 * stripScale (p.1 1))) := by
  have h0 : (0 : ℝ) ≤ corridorMap m w p.1 0 := by
    simp only [corridorMap, Canon.planePoint_zero]
    exact p.2
  rw [corridor, leftChart, val_planeCoords h0, stripInv_stripPoint (arctanRamp_mem h0)]
  simp [corridorMap]

/-- A point is in a corridor exactly when its strip coordinates satisfy the two inequalities. -/
lemma mem_range_corridor (hpos : ∀ x, 0 < w x) {q : bigon.punctured} :
    q ∈ range (corridor m w) ↔
      (stripInv q).1 < 1 ∧ |(stripInv q).2 - m| < w (stripInv q).1 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [stripInv_corridor]
    refine ⟨arctanRamp_lt_one _, ?_⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (hpos _)]
    refine mul_lt_of_lt_one_right (hpos _) ?_
    rw [← sq_lt_one_iff_abs_lt_one]
    exact sq_mul_stripScale_lt _
  · rintro ⟨hx, hy⟩
    obtain ⟨s, hs, es⟩ := exists_arctanRamp_eq ⟨(stripInv_mem q).1, hx⟩
    set a := ((stripInv q).2 - m) / w (stripInv q).1 with ha
    have ha1 : a ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, ha, abs_div, abs_of_pos (hpos _), div_lt_one (hpos _)]
      exact hy
    set t := a / √(1 - a ^ 2) with ht
    have hq : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hts : t * stripScale t = a := by
      have e : 1 + t ^ 2 = (√(1 - a ^ 2))⁻¹ ^ 2 := by
        rw [ht, div_pow, inv_pow, Real.sq_sqrt (by linarith)]
        field_simp [show (1 - a ^ 2) ≠ 0 by linarith]
        ring
      rw [stripScale, e, Real.sqrt_sq (by positivity), inv_inv, ht, div_mul_cancel₀ _ hq.ne']
    refine ⟨⟨!₂[s, t], by simpa using hs⟩, ?_⟩
    rw [← stripPoint_stripInv q, ← stripPoint_stripInv (corridor m w _), stripInv_corridor]
    simp [es, hts, ha, mul_div_cancel₀ _ (hpos _).ne']

/-- A corridor that is narrow up to `x = δ` and from `x = 2δ` on wide. -/
theorem exists_corridor (m : ℝ) {d δ L : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ f : EuclideanHalfSpace 2 → bigon.punctured,
      IsPositiveHalfPlaneChart bigon.puncturedOrientation f ∧
      (∀ q ∈ range f, (stripInv q).1 ≤ δ → |(stripInv q).2 - m| < d) ∧
      ∀ q, (stripInv q).1 < 1 →
        |(stripInv q).2 - m| < d ∨ (2 * δ ≤ (stripInv q).1 ∧ |(stripInv q).2 - m| < L) →
          q ∈ range f := by
  set w : ℝ → ℝ := fun x => d + L * smoothTransition ((x - δ) / δ) with hwdef
  have hw : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))
  have hge : ∀ x, d ≤ w x := fun x =>
    le_add_of_nonneg_right (mul_nonneg hL.le (smoothTransition.nonneg _))
  have hpos : ∀ x, 0 < w x := fun x => hd.trans_le (hge x)
  refine ⟨corridor m w, isPositiveHalfPlaneChart_corridor hw hpos,
    fun q hq hx => ?_, fun q hx h => (mem_range_corridor hpos).2 ⟨hx, ?_⟩⟩
  · refine ((mem_range_corridor hpos).1 hq).2.trans_eq ?_
    simp [hwdef, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hδ.le)]
  · rcases h with h | ⟨h2, h⟩
    · exact h.trans_le (hge _)
    · refine h.trans ?_
      rw [hwdef]
      simp only [smoothTransition.one_of_one_le (show 1 ≤ ((stripInv q).1 - δ) / δ by
        rw [le_div_iff₀ hδ]; linarith), mul_one]
      linarith

end Canon.Skein.Bigon

end
