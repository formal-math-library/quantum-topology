/-
A bigon of the crossed diagram of the shell as a class of Whitney disks.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Models.FloerAnalysis.SineBigon
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.Models.ShellDiagram

/-!
# The bigon of the crossed diagram

In the coordinates `u = log |w|`, `θ = arg w` of the annulus the lower circle of the crossed
diagram is `u = cos θ` and the upper one is `u = - cos θ`.  Over `-π / 2 ≤ θ ≤ π / 2` they bound a
bigon from `-i` to `i`.

## Main results

* `Sutured.Shell.hasMaslovIndex_bigonDisk`: the disk that sweeps the bigon has index one.
* `Sutured.Shell.exists_bigonClass`: a class between two generators of the crossed diagram of
  Maslov index one only, with multiplicity one at `1` and zero in every outer region.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

instance : Nonempty Equator := ⟨(⟨1, one_ne_zero⟩ : Equator)⟩

instance (a b : ℝ) (h : |a| ≠ |b|) : Nonempty (Shell.diagram a b h).Surface :=
  inferInstanceAs (Nonempty Equator)

/-! ### The disk -/

/-- The angle of the point of the bigon over a point of the disk. -/
def bigonAngle (z : ℂ) : ℝ := π / 2 * z.im

/-- The logarithm of the radius of the point of the bigon over a point of the disk. -/
def bigonLog (z : ℂ) : ℝ := Real.cos (bigonAngle z) - 2 * FloerAnalysis.SineBigon.height z

/-- The point of the bigon over a point of the disk. -/
def bigonPoint (z : ℂ) : ℂ := Complex.exp ((bigonLog z : ℂ) + (bigonAngle z : ℂ) * I)

theorem logRadius_bigonPoint (z : ℂ) : logRadius (bigonPoint z) = bigonLog z := by
  simp [bigonPoint, logRadius, Complex.norm_exp]

theorem cosArg_bigonPoint (z : ℂ) : cosArg (bigonPoint z) = Real.cos (bigonAngle z) := by
  simp [bigonPoint, cosArg, Complex.norm_exp, Complex.exp_re]

/-- The disk that sweeps the bigon. -/
def bigonDisk : C(closedBall (0 : ℂ) 1, Fin 1 → Equator) :=
  ⟨fun z _ => ⟨bigonPoint z, Complex.exp_ne_zero _⟩, by
    have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => FloerAnalysis.SineBigon.height (z : ℂ) :=
      FloerAnalysis.SineBigon.continuous_height.domRestrict
    refine continuous_pi fun _ => Continuous.subtype_mk ?_ _
    unfold bigonPoint bigonLog bigonAngle
    fun_prop⟩

theorem coe_bigonDisk (z : closedBall (0 : ℂ) 1) (k : Fin 1) :
    (bigonDisk z k : ℂ) = bigonPoint z :=
  rfl

/-- The corner at the argument `-π / 2`. -/
def bigonStart : Fin 1 → Equator := fun _ => ⟨-I, neg_ne_zero.2 I_ne_zero⟩

/-- The corner at the argument `π / 2`. -/
def bigonEnd : Fin 1 → Equator := fun _ => ⟨I, I_ne_zero⟩

/-- The point of a circle of the crossed diagram at an angle. -/
theorem coe_equatorCircle_exp (a θ : ℝ) :
    (equatorCircle a 0 (Circle.exp θ) : ℂ) =
      Complex.exp (((a * Real.cos θ : ℝ) : ℂ) + (θ : ℂ) * I) := by
  rw [coe_equatorCircle, graphCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_zero,
    Complex.exp_add, Complex.ofReal_exp]

/-- On the right half of the boundary circle the disk runs along the lower circle, on the left
half along the upper one. -/
theorem bigonDisk_boundary {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (k : Fin 1) :
    (0 ≤ (z : ℂ).re → bigonDisk z k = equatorCircle 1 0 (Circle.exp (bigonAngle z))) ∧
      ((z : ℂ).re ≤ 0 → bigonDisk z k = equatorCircle (-1) 0 (Circle.exp (bigonAngle z))) := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.SineBigon.height_of_norm_eq_one hz
  constructor <;> intro h <;> refine Subtype.ext ?_ <;>
    rw [coe_bigonDisk, coe_equatorCircle_exp, bigonPoint, bigonLog]
  · rw [h1 h]
    simp
  · rw [h2 h, FloerAnalysis.SineBigon.sin_angle]
    simp only [bigonAngle]
    push_cast
    ring_nf

/-- The disk is a Whitney disk from `-i` to `i`. -/
theorem isWhitneyDisk_bigonDisk :
    IsWhitneyDisk
      (torus.model (fun p : Fin 1 → Equator => p) fun _ => range (equatorCircle 1 0))
      (torus.model (fun p : Fin 1 → Equator => p) fun _ => range (equatorCircle (-1) 0))
      bigonStart bigonEnd bigonDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · funext k
    refine Subtype.ext ?_
    rw [coe_bigonDisk, hz]
    simp [bigonStart, bigonPoint, bigonLog, bigonAngle, FloerAnalysis.SineBigon.height,
      Complex.exp_neg]
  · funext k
    refine Subtype.ext ?_
    rw [coe_bigonDisk, hz]
    simp [bigonEnd, bigonPoint, bigonLog, bigonAngle, FloerAnalysis.SineBigon.height,
      Complex.exp_pi_div_two_mul_I]
  · exact ⟨bigonDisk z, fun k => ⟨_, ((bigonDisk_boundary h1 k).1 h2).symm⟩, rfl⟩
  · exact ⟨bigonDisk z, fun k => ⟨_, ((bigonDisk_boundary h1 k).2 h2).symm⟩, rfl⟩

/-! ### The Maslov index -/

/-- In a chart of the first power of the annulus the inverse chart has identity differential:
all charts are the coordinate of the plane. -/
theorem mfderiv_chartAt_symm_power (p : Fin 1 → Equator) {x : Fin 1 → Equator}
    (hx : x ∈ (chartAt (Fin 1 → ℂ) p).source) :
    mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p).symm
      (chartAt (Fin 1 → ℂ) p x) = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  have ht := (chartAt (Fin 1 → ℂ) p).map_source hx
  have h : HasMFDerivAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p).symm
      (chartAt (Fin 1 → ℂ) p x) (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
    refine ⟨(chartAt (Fin 1 → ℂ) p).continuousAt_symm ht, ?_⟩
    have hc : ∀ q y : Fin 1 → Equator,
        chartAt (Fin 1 → ℂ) q y = fun k => (y k : ℂ) := fun q y => by
      funext k
      show chartAt ℂ (q k) (y k) = _
      simp only [TopologicalSpace.Opens.chartAt_eq]
      rfl
    have hev : writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) p x)
        (chartAt (Fin 1 → ℂ) p).symm =ᶠ[𝓝 (chartAt (Fin 1 → ℂ) p x)] id := by
      filter_upwards [(chartAt (Fin 1 → ℂ) p).open_target.mem_nhds ht] with e he
      have h2 := (chartAt (Fin 1 → ℂ) p).right_inv he
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
      rw [hc] at h2 ⊢
      exact h2
    exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt
  exact h.mfderiv

/-- The identity is a trivialisation along every disk in the first power of the annulus. -/
theorem isTrivialization_id (u : C(closedBall (0 : ℂ) 1, Fin 1 → Equator)) :
    IsTrivialization u fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  intro z₀ hz₀
  refine ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, ?_⟩
  have hsrc : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀,
      diskExtension u z ∈ (chartAt (Fin 1 → ℂ) (diskExtension u z₀)).source :=
    (MaslovTransport.continuousOn_diskExtension u z₀ hz₀).eventually
      ((chartAt (Fin 1 → ℂ) (diskExtension u z₀)).open_source.mem_nhds (mem_chart_source _ _))
  refine (continuousWithinAt_const
    (b := ContinuousLinearMap.id ℂ (Fin 1 → ℂ))).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hsrc] with z hz
    rw [mfderiv_chartAt_symm_power _ hz]
    exact ContinuousLinearMap.comp_id _
  · rw [mfderiv_chartAt_symm_power _ (mem_chart_source _ _)]
    exact ContinuousLinearMap.comp_id _

/-- The velocity of a circle of the crossed diagram at an angle, in polar form. -/
theorem velocity_equatorCircle_exp (a θ : ℝ) :
    velocity (equatorCircle a 0) (Circle.exp θ) =
      ((Real.exp (a * Real.cos θ) * ‖(1 : ℂ) + ((a * Real.sin θ : ℝ) : ℂ) * I‖ : ℝ) : ℂ) *
        Complex.exp (((θ + π / 2 + Real.arctan (a * Real.sin θ) : ℝ) : ℂ) * I) := by
  have h := FloerAnalysis.SineBigon.one_add_mul_I (a * Real.sin θ)
  have hI : ((-(a * Real.sin θ) : ℝ) : ℂ) + I = I * (1 + ((a * Real.sin θ : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [velocity_equatorCircle, ← coe_equatorCircle, coe_equatorCircle_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, hI]
  conv_lhs => rw [h]
  rw [Complex.exp_add]
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

theorem velocity_equatorCircle_ne_zero (a : ℝ) (s : Circle) :
    velocity (equatorCircle a 0) s ≠ 0 := by
  rw [velocity_equatorCircle]
  exact mul_ne_zero (graphCircle_ne_zero _ _ _) fun h => by simpa using congrArg Complex.im h

/-- The square of a positive multiple of `exp (i ψ)`. -/
theorem sq_polar {R : ℝ} (hR : 0 ≤ R) (ψ : ℝ) :
    ((R : ℂ) * Complex.exp ((ψ : ℂ) * I)) ^ 2 =
      ((‖(R : ℂ) * Complex.exp ((ψ : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (((2 * ψ : ℝ) : ℂ) * I) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg hR, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The velocity is a tangent vector of its circle. -/
theorem isTangentVector_equatorCircle (a : ℝ) (ha : |a| ≠ |(0 : ℝ)|) (s : Circle) :
    IsTangentVector (range (equatorCircle a 0)) (equatorCircle a 0 s)
      (velocity (equatorCircle a 0) s) := by
  have h := CurveFamily.isTangentVector_range_real_mul
    ((Shell.diagram a 0 ha).isCurveFamily_lower.contMDiff (0 : Fin 1)) s 1
  change IsTangentVector (range (equatorCircle a 0)) (equatorCircle a 0 s)
    (((1 : ℝ) : ℂ) * velocity (equatorCircle a 0) s) at h
  rwa [Complex.ofReal_one, one_mul] at h

/-- The two circles cross at a right angle at both corners. -/
theorem lineAngle_corner {s : Circle} (hx : (s : ℂ).re = 0) :
    lineAngle (velocity (equatorCircle 1 0) s) (velocity (equatorCircle (-1) 0) s) = π / 2 := by
  have hy : (s : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe, hx]; norm_num
  have hg : graphCircle (-1) 0 s = graphCircle 1 0 s := by simp [graphCircle, hx]
  rw [velocity_equatorCircle, velocity_equatorCircle, hg,
    HeegaardFloer.lineAngle, mul_div_mul_left _ _ (graphCircle_ne_zero 1 0 s)]
  rcases sq_eq_one_iff.1 hy with h | h <;> rw [h]
  · have e : (((-(-1 * 1) : ℝ) : ℂ) + I) / (((-(1 * 1) : ℝ) : ℂ) + I) = -I := by
      rw [div_eq_iff (fun h0 => by simpa using congrArg Complex.im h0)]
      apply Complex.ext <;> simp
    rw [e]
    simp
  · have e : (((-(-1 * -1) : ℝ) : ℂ) + I) / (((-(1 * -1) : ℝ) : ℂ) + I) = I := by
      rw [div_eq_iff (fun h0 => by simpa using congrArg Complex.im h0)]
      apply Complex.ext <;> simp
    rw [e]
    simp

/-- The disk that sweeps the bigon has Maslov index one. -/
theorem hasMaslovIndex_bigonDisk :
    HasMaslovIndex (fun p : Fin 1 → Equator => p) (fun _ => range (equatorCircle 1 0))
      (fun _ => range (equatorCircle (-1) 0)) bigonStart bigonEnd bigonDisk 1 := by
  have h1 : |(1 : ℝ)| ≠ |(0 : ℝ)| := by simp
  have h2 : |(-1 : ℝ)| ≠ |(0 : ℝ)| := by simp
  have hcorner : ∀ θ : ℝ, Real.cos θ = 0 →
      IsCornerAngle (fun p : Fin 1 → Equator => p) (fun _ => range (equatorCircle 1 0))
        (fun _ => range (equatorCircle (-1) 0)) (fun _ => equatorCircle 1 0 (Circle.exp θ))
        (π / 2) := fun θ hθ => by
    have hs : ((Circle.exp θ : Circle) : ℂ).re = 0 := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hθ]
    have he : equatorCircle 1 0 (Circle.exp θ) = equatorCircle (-1) 0 (Circle.exp θ) :=
      Subtype.ext (by rw [coe_equatorCircle_exp, coe_equatorCircle_exp, hθ]; simp)
    refine ⟨_, fun _ => velocity (equatorCircle 1 0) (Circle.exp θ),
      fun _ => velocity (equatorCircle (-1) 0) (Circle.exp θ), rfl,
      fun k => ⟨mem_range_self _, isTangentVector_equatorCircle 1 h1 _,
        velocity_equatorCircle_ne_zero _ _, ?_, velocity_equatorCircle_ne_zero _ _⟩, ?_⟩
    · rw [iUnion_const, he]
      exact isTangentVector_equatorCircle (-1) h2 _
    · simp [lineAngle_corner hs]
  have hst : bigonStart = fun _ => equatorCircle 1 0 (Circle.exp (-(π / 2))) := by
    funext k
    refine Subtype.ext ?_
    rw [coe_equatorCircle_exp]
    simp [bigonStart, Complex.exp_neg]
  have hen : bigonEnd = fun _ => equatorCircle 1 0 (Circle.exp (π / 2)) := by
    funext k
    refine Subtype.ext ?_
    rw [coe_equatorCircle_exp]
    simp [bigonEnd]
  have hext : ∀ t : ℝ, diskExtension bigonDisk (Complex.exp (t * I)) = bigonDisk (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have hdet : ∀ (t : ℝ) (τ : ℂ),
      (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
          (fun p : Fin 1 → Equator => p) (bigonDisk (circlePt t)) (Pi.single k τ)) i).det = τ :=
    fun t τ => by
      rw [Matrix.det_fin_one, Matrix.of_apply, FirstPower.mfderiv_pi_id]
      exact Pi.single_eq_same (M := fun _ : Fin 1 => ℂ) 0 τ
  set θ : ℝ → ℝ := fun t => bigonAngle (Complex.exp (t * I)) with hθ
  set ψ : ℝ → ℝ → ℝ := fun a t => θ t + π / 2 + Real.arctan (a * Real.sin (θ t))
  have arc : ∀ (a : ℝ) (t : ℝ) (ha : |a| ≠ |(0 : ℝ)|),
      (∀ k, bigonDisk (circlePt t) k = equatorCircle a 0 (Circle.exp (θ t))) →
      (fun p : Fin 1 → Equator => p) (bigonDisk (circlePt t)) =
          diskExtension bigonDisk (Complex.exp (t * I)) ∧
        (∀ k : Fin 1, bigonDisk (circlePt t) k ∈ range (equatorCircle a 0) ∧
          IsTangentVector (range (equatorCircle a 0)) (bigonDisk (circlePt t) k)
            (velocity (equatorCircle a 0) (Circle.exp (θ t)))) ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) =
          (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
            (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
              (fun p : Fin 1 → Equator => p) (bigonDisk (circlePt t))
              (Pi.single k (velocity (equatorCircle a 0) (Circle.exp (θ t))))) i).det ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) ≠ 0 ∧
        velocity (equatorCircle a 0) (Circle.exp (θ t)) ^ 2 =
          (‖velocity (equatorCircle a 0) (Circle.exp (θ t))‖ ^ 2 : ℝ) *
            Complex.exp (((2 * ψ a t : ℝ) : ℂ) * I) := by
    intro a t ha he
    refine ⟨(hext t).symm, fun k => ⟨⟨_, (he k).symm⟩, ?_⟩, (hdet t _).symm,
      velocity_equatorCircle_ne_zero _ _, ?_⟩
    · rw [he k]
      exact isTangentVector_equatorCircle a ha _
    · rw [velocity_equatorCircle_exp]
      exact sq_polar (by positivity) _
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun t => 2 * ψ 1 t,
    fun t => 2 * ψ (-1) t, π / 2, π / 2, isTrivialization_id _,
    ⟨(by simp only [ψ, hθ]; unfold bigonAngle; fun_prop), fun t => bigonDisk (circlePt t),
      fun t _ => velocity (equatorCircle 1 0) (Circle.exp (θ t)),
      fun t => velocity (equatorCircle 1 0) (Circle.exp (θ t)), fun t ht => arc 1 t h1 fun k => ?_⟩,
    ⟨(by simp only [ψ, hθ]; unfold bigonAngle; fun_prop), fun t => bigonDisk (circlePt t),
      fun t _ => velocity (equatorCircle (-1) 0) (Circle.exp (θ t)),
      fun t => velocity (equatorCircle (-1) 0) (Circle.exp (θ t)),
      fun t ht => arc (-1) t h2 fun k => ?_⟩,
    hst ▸ hcorner _ (by simp), hen ▸ hcorner _ (by simp), ?_⟩
  · rw [(bigonDisk_boundary (norm_circlePt t) k).1
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)]
    rfl
  · rw [(bigonDisk_boundary (norm_circlePt t) k).2
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)]
    rfl
  · have e1 : θ (π / 2) = π / 2 := by
      simp [hθ, bigonAngle, Complex.exp_ofReal_mul_I_im]
    have e2 : θ (-(π / 2)) = -(π / 2) := by
      simp only [hθ, bigonAngle, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
      ring
    have e3 : θ (3 * π / 2) = -(π / 2) := by
      simp only [hθ, bigonAngle, Complex.exp_ofReal_mul_I_im]
      rw [show 3 * π / 2 = -(π / 2) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg,
        Real.sin_pi_div_two]
      ring
    simp only [ψ, e1, e2, e3, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_neg,
      Real.arctan_one, Real.arctan_neg]
    push_cast
    ring

/-! ### The multiplicities -/

/-- The bigon lies over `|u| ≤ cos θ`. -/
theorem abs_bigonLog_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |bigonLog z| ≤ Real.cos (bigonAngle z) := by
  obtain ⟨h0, h1⟩ := FloerAnalysis.SineBigon.height_mem hz
  rw [FloerAnalysis.SineBigon.sin_angle] at h1
  simp only [bigonLog, bigonAngle, abs_le] at *
  constructor <;> linarith

/-- The disk misses the points outside the closed bigon. -/
theorem hasMultiplicity_bigonDisk_zero {w : Equator}
    (hw : ¬ |logRadius (w : ℂ)| ≤ cosArg (w : ℂ)) :
    HasMultiplicity (fun p : Fin 1 → Equator => p) w bigonDisk 0 := by
  refine ⟨∅, 0, fun z hz => iff_of_false ?_ (by simp), fun z h => absurd h (by simp), by simp⟩
  rintro ⟨p, hp, k, hk⟩
  have he : diskExtension bigonDisk z = bigonDisk ⟨z, hz⟩ := by
    unfold diskExtension
    rw [dif_pos hz]
  rw [show p = _ from hp, he] at hk
  refine hw ?_
  rw [← hk, coe_bigonDisk, logRadius_bigonPoint, cosArg_bigonPoint]
  exact abs_bigonLog_le (mem_closedBall_zero_iff.1 hz)

/-- The disk passes once through `1`, positively. -/
theorem hasMultiplicity_bigonDisk_one :
    HasMultiplicity (fun p : Fin 1 → Equator => p) ⟨1, one_ne_zero⟩ bigonDisk 1 := by
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, (diskExtension bigonDisk z k : ℂ) = bigonPoint z :=
    fun z hz k => by
      unfold diskExtension
      rw [dif_pos hz]
      rfl
  have hone : bigonPoint 0 = 1 := by
    simp [bigonPoint, bigonLog, bigonAngle, FloerAnalysis.SineBigon.height]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine ⟨{0}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      have h : bigonPoint z = 1 := by
        rw [← hext z hz k, ← show p = _ from hp, hk]
      have hl : bigonLog z = 0 := by
        rw [← logRadius_bigonPoint, h]; simp [logRadius]
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      obtain ⟨him1, him2⟩ := FloerAnalysis.SineBigon.im_mem hzn
      have hcos : Real.cos (bigonAngle z) = 1 := by
        rw [← cosArg_bigonPoint, h]; simp [cosArg]
      have hang : bigonAngle z = 0 := by
        have hb : -(2 * π) < bigonAngle z ∧ bigonAngle z < 2 * π := by
          constructor <;> (unfold bigonAngle; nlinarith [Real.pi_pos])
        exact (Real.cos_eq_one_iff_of_lt_of_lt hb.1 hb.2).1 hcos
      have hi : z.im = 0 := by simpa [bigonAngle, Real.pi_ne_zero] using hang
      have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hzn
      rw [abs_le] at hre
      have : z.re = 0 := by
        simp [bigonLog, bigonAngle, FloerAnalysis.SineBigon.height, hi, min_eq_right hre.2,
          max_eq_right hre.1] at hl
        linarith
      exact Complex.ext this hi
    · rintro rfl
      exact ⟨_, rfl, 0, Subtype.ext ((hext 0 hz 0).trans hone)⟩
  · rw [Finset.mem_singleton] at hz
    subst hz
    refine ⟨by simp, fun p hp => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩, ?_⟩
    · rw [show p = _ from hp]
      exact Subtype.ext ((hext 0 h0 0).trans hone)
    set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM +
      (Complex.ofRealCLM.comp ((π / 2) • Complex.imCLM)).smulRight I with hL
    refine ⟨fun z => diskExtension bigonDisk z 0, L, Subtype.ext ((hext 0 h0 0).trans hone),
      ?_, Filter.Eventually.of_forall fun z => ⟨_, rfl, 0, rfl⟩, ?_, Or.inl rfl, ?_⟩
    · exact ((continuous_apply (0 : Fin 1)).continuousAt).comp
        ((MaslovTransport.continuousOn_diskExtension bigonDisk).continuousAt
          (closedBall_mem_nhds 0 one_pos))
    · have hev : (fun z : ℂ => chartAt ℂ (⟨1, one_ne_zero⟩ : Equator)
          (diskExtension bigonDisk z 0)) =ᶠ[𝓝 0] fun z =>
            Complex.exp (((z.re * (Real.cos (π / 2 * z.im) / Real.sqrt (1 - z.im ^ 2)) : ℝ) : ℂ) +
              ((π / 2 * z.im : ℝ) : ℂ) * I) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
        rw [mem_ball_zero_iff] at hz
        have hre := (Complex.abs_re_le_norm z).trans hz.le
        have him := (Complex.abs_im_le_norm z).trans hz.le
        rw [abs_le] at hre him
        have hs : 1 / 2 ≤ Real.sqrt (1 - z.im ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
        have hq : |z.re / Real.sqrt (1 - z.im ^ 2)| ≤ 1 := by
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by linarith)]
          exact (abs_le.2 hre).trans hs
        rw [abs_le] at hq
        have hval : bigonLog z =
            z.re * (Real.cos (π / 2 * z.im) / Real.sqrt (1 - z.im ^ 2)) := by
          rw [bigonLog, FloerAnalysis.SineBigon.height, min_eq_right hq.2, max_eq_right hq.1,
            bigonAngle]
          ring
        simp only [TopologicalSpace.Opens.chartAt_eq]
        show ((diskExtension bigonDisk z 0 : Equator) : ℂ) = _
        rw [hext z (mem_closedBall_zero_iff.2 (by linarith)) 0, bigonPoint, hval, bigonAngle]
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
      have hf : DifferentiableAt ℝ
          (fun z : ℂ => Real.cos (π / 2 * z.im) / Real.sqrt (1 - z.im ^ 2)) 0 := by
        have hne : Real.sqrt (1 - (0 : ℂ).im ^ 2) ≠ 0 := by simp
        have hne' : (1 : ℝ) - (0 : ℂ).im ^ 2 ≠ 0 := by simp
        have hi : DifferentiableAt ℝ (fun z : ℂ => z.im) 0 := Complex.imCLM.differentiableAt
        fun_prop (disch := assumption)
      have hu : HasFDerivAt
          (fun z : ℂ => z.re * (Real.cos (π / 2 * z.im) / Real.sqrt (1 - z.im ^ 2)))
          Complex.reCLM 0 :=
        (Complex.reCLM.hasFDerivAt.mul hf.hasFDerivAt).congr_fderiv (by simp)
      have ha : HasFDerivAt (fun z : ℂ => π / 2 * z.im) ((π / 2) • Complex.imCLM) 0 := by
        simpa using Complex.imCLM.hasFDerivAt.const_mul (π / 2)
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) hu).add
        ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) ha).mul_const I)).cexp
      refine h.congr_fderiv ?_
      ext v
      simp [hL, mul_comm]
    · have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ) =
          !![1, 0; 0, π / 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [LinearMap.toMatrix_apply, hL, Complex.coe_basisOneI_repr]
      have hd : L.det = π / 2 := by
        rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hm,
          Matrix.det_fin_two_of]
        ring
      rw [hd]
      push_cast
      positivity

/-! ### The class -/

/-- A point off the circles in the closed bigon is in no outer region. -/
theorem not_abs_logRadius_le_of_mem_outerRegions {h : |(1 : ℝ)| ≠ |(0 : ℝ)|} {w : Equator}
    (hw : w ∈ (Shell.diagram 1 0 h).outerRegions) : ¬ |logRadius (w : ℂ)| ≤ cosArg (w : ℂ) := by
  obtain ⟨hoff, hmeet⟩ := hw
  change w ∉ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∪
    Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0)) at hoff
  change (closure (equator ''
    connectedComponentIn (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0)))ᶜ w) ∩
        (𝓡∂ 3).boundary Shell).Nonempty at hmeet
  simp only [neg_zero, circleSet_equatorCircle] at hoff hmeet
  intro hle
  set C := connectedComponentIn (range (equatorCircle 1 0) ∪ range (equatorCircle (-1) 0))ᶜ w
  set g : Equator → ℝ := fun v => cosArg (v : ℂ) - |logRadius (v : ℂ)| with hg
  have hcl : Continuous fun v : Equator => logRadius (v : ℂ) :=
    continuousOn_logRadius.comp_continuous continuous_subtype_val fun v => (Equator.ne_zero v)
  have hcx : Continuous fun v : Equator => cosArg (v : ℂ) :=
    continuousOn_cosArg.comp_continuous continuous_subtype_val fun v => (Equator.ne_zero v)
  have hgc : Continuous g := hcx.sub hcl.abs
  have hne : ∀ v ∈ (range (equatorCircle 1 0) ∪ range (equatorCircle (-1) 0))ᶜ, g v ≠ 0 := by
    intro v hv h0
    simp only [mem_compl_iff, mem_union, mem_range_equatorCircle, not_or, one_mul, neg_mul,
      add_zero] at hv
    have h0' : |logRadius (v : ℂ)| = cosArg (v : ℂ) := by simp only [hg] at h0; linarith
    rcases abs_choice (logRadius (v : ℂ)) with e | e <;> rw [e] at h0'
    · exact hv.1 h0'
    · exact hv.2 (by linarith)
  have hwC : w ∈ C := mem_connectedComponentIn hoff
  have hC : ∀ v ∈ C, |logRadius (v : ℂ)| ≤ cosArg (v : ℂ) := by
    intro v hv
    by_contra hlt
    obtain ⟨v', hv', h0⟩ := (isPreconnected_connectedComponentIn.image _ hgc.continuousOn
      ).Icc_subset (mem_image_of_mem g hv) (mem_image_of_mem g hwC)
      (show (0 : ℝ) ∈ Icc (g v) (g w) from ⟨by simp only [hg]; linarith, by
        simp only [hg]; linarith⟩)
    exact hne v' (connectedComponentIn_subset _ _ hv') h0
  set K : Set Equator := {v | |logRadius (v : ℂ)| ≤ cosArg (v : ℂ)}
  have hKc : IsCompact K := by
    have hA : IsCompact ((Subtype.val : Equator → ℂ) ⁻¹'
        (closedBall (0 : ℂ) (Real.exp 1) \ ball 0 (Real.exp (-1)))) := by
      refine (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
        ((isCompact_closedBall _ _).diff isOpen_ball)
      rintro v ⟨-, hv⟩
      refine ⟨⟨v, fun h0 => hv ?_⟩, rfl⟩
      rw [show v = 0 from h0]
      exact mem_ball_self (Real.exp_pos _)
    refine hA.of_isClosed_subset (isClosed_le hcl.abs hcx) fun v hv => ?_
    have hb : |logRadius (v : ℂ)| ≤ 1 := hv.trans ((le_abs_self _).trans (abs_cosArg_le _))
    have hn : 0 < ‖(v : ℂ)‖ := norm_pos_iff.2 (Equator.ne_zero v)
    rw [logRadius, abs_le] at hb
    simp only [mem_preimage, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨(Real.log_le_iff_le_exp hn).1 hb.2, (Real.le_log_iff_exp_le hn).1 hb.1⟩
  obtain ⟨q, hq, hqb⟩ := hmeet
  obtain ⟨v, -, rfl⟩ := closure_minimal (image_mono (show C ⊆ K from hC))
    (hKc.image isEmbedding_equator.continuous).isClosed hq
  exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := Shell))
    (equator_mem_interior v) hqb

/-- The class of the disk in the first symmetric product of the annulus. -/
theorem exists_bigonClass_equator {c : Circle → Equator} (hc : c = equatorCircle (-1) 0) :
    ∃ φ : WhitneyClass (torus fun _ : Fin 1 => range (equatorCircle 1 0))
        (torus fun _ : Fin 1 => range c) (SymmetricProductSpace.mk bigonStart)
        (SymmetricProductSpace.mk bigonEnd),
      HasClassMultiplicity SymmetricProductSpace.mk (fun _ : Fin 1 => range (equatorCircle 1 0))
          (fun _ : Fin 1 => range c) (⟨1, one_ne_zero⟩ : Equator) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk
          (fun _ : Fin 1 => range (equatorCircle 1 0)) (fun _ : Fin 1 => range c) φ μ ↔ μ = 1) ∧
        ∀ p : Equator, p ∉ range (equatorCircle 1 0) → p ∉ range c →
          ¬ |logRadius (p : ℂ)| ≤ cosArg (p : ℂ) → ∀ n, HasClassMultiplicity
            SymmetricProductSpace.mk (fun _ : Fin 1 => range (equatorCircle 1 0))
              (fun _ : Fin 1 => range c) p φ n ↔ n = 0 := by
  subst hc
  set Φ : (Fin 1 → Equator) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace Equator 1 :=
    ⟨(FirstPower.symmDiffeomorph Equator).toEquiv,
      (FirstPower.symmDiffeomorph Equator).contMDiff.of_le le_top,
      (FirstPower.symmDiffeomorph Equator).symm.contMDiff.of_le le_top⟩
  let ψ : WhitneyClass
      (torus.model (fun p : Fin 1 → Equator => p) fun _ => range (equatorCircle 1 0))
      (torus.model (fun p : Fin 1 → Equator => p) fun _ => range (equatorCircle (-1) 0))
      bigonStart bigonEnd :=
    Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩
  set φ := MaslovTransport.classEquiv (q := fun p : Fin 1 → Equator => p)
    (q' := SymmetricProductSpace.mk) Φ.toHomeomorph (fun _ => rfl) _ _ _ _ ψ
  have hmult : ∀ (w : Equator) (n : ℤ),
      HasMultiplicity (fun p : Fin 1 → Equator => p) w bigonDisk n →
      HasClassMultiplicity SymmetricProductSpace.mk (fun _ : Fin 1 => range (equatorCircle 1 0))
        (fun _ : Fin 1 => range (equatorCircle (-1) 0)) w φ n := fun w n hn =>
    (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph (fun _ => rfl) _ _ w ψ
      n).2 ⟨bigonDisk, isWhitneyDisk_bigonDisk, rfl, hn⟩
  have hμ := (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ 1).2
    ⟨bigonDisk, isWhitneyDisk_bigonDisk, rfl, hasMaslovIndex_bigonDisk⟩
  refine ⟨φ, hmult _ _ hasMultiplicity_bigonDisk_one, fun μ => ⟨fun hm => ?_, fun e => e ▸ hμ⟩,
    fun p h₁ h₂ hout n => ?_⟩
  · have h : |(1 : ℝ)| ≠ |(0 : ℝ)| := by simp
    have hb := (Shell.diagram 1 0 h).isCurveFamily_upper
    change CurveFamily.IsCurveFamily (fun _ : Fin 1 => equatorCircle (-1) (-0)) at hb
    rw [neg_zero] at hb
    have ha := (Shell.diagram 1 0 h).isCurveFamily_lower
    change CurveFamily.IsCurveFamily (fun _ : Fin 1 => equatorCircle 1 0) at ha
    exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb
      (fun _ _ s t e => by
        have h' := transverse_equatorCircle (a := 1) (b := 0) h (s := s) (t := t)
        rw [neg_zero] at h'
        exact h' e) φ).unique hm hμ
  · have h0 := hmult p 0 (hasMultiplicity_bigonDisk_zero hout)
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun _ => h₁) (fun _ => h₂) hn h0,
      fun e => e ▸ h0⟩

/-- **The class of the bigon.**  Between two different generators of the crossed diagram there is
a class of Whitney disks whose only Maslov index is one, with multiplicity one at `1`, which is
off the circles, and only multiplicity zero at every point of an outer region. -/
theorem exists_bigonClass {h : |(1 : ℝ)| ≠ |(0 : ℝ)|} :
    (⟨1, one_ne_zero⟩ : Equator) ∉ Manifold3.circleSet (Shell.diagram 1 0 h).lower ∪
        Manifold3.circleSet (Shell.diagram 1 0 h).upper ∧
    ∃ x y : (Shell.diagram 1 0 h).Generator, x ≠ y ∧
      ∃ φ : WhitneyClass (torus (range ∘ (Shell.diagram 1 0 h).lower))
        (torus (range ∘ (Shell.diagram 1 0 h).upper)) (x : (Shell.diagram 1 0 h).SymProduct) y,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (Shell.diagram 1 0 h).lower)
            (range ∘ (Shell.diagram 1 0 h).upper) (⟨1, one_ne_zero⟩ : Equator) φ 1 ∧
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (Shell.diagram 1 0 h).lower)
            (range ∘ (Shell.diagram 1 0 h).upper) φ μ ↔ μ = 1) ∧
          ∀ p ∈ (Shell.diagram 1 0 h).outerRegions, ∀ n, HasClassMultiplicity
            SymmetricProductSpace.mk (range ∘ (Shell.diagram 1 0 h).lower)
              (range ∘ (Shell.diagram 1 0 h).upper) p φ n ↔ n = 0 := by
  constructor
  · change (⟨1, one_ne_zero⟩ : Equator) ∉
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∪
        Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0))
    rw [circleSet_equatorCircle, circleSet_equatorCircle, mem_union, mem_range_equatorCircle,
      mem_range_equatorCircle]
    simp [logRadius, cosArg]
  have hmem : ∀ θ : ℝ, Real.cos θ = 0 →
      SymmetricProductSpace.mk (fun _ : Fin 1 => equatorCircle 1 0 (Circle.exp θ)) ∈
        torus (fun _ : Fin 1 => range (equatorCircle 1 0)) ∩
          torus (fun _ : Fin 1 => range (equatorCircle (-1) (-0))) := fun θ hθ => by
    refine ⟨⟨_, fun k => mem_range_self _, rfl⟩, _, fun k => ⟨Circle.exp θ, Subtype.ext ?_⟩, rfl⟩
    rw [neg_zero, coe_equatorCircle_exp, coe_equatorCircle_exp, hθ]
    simp
  have hst : SymmetricProductSpace.mk bigonStart ∈ torus (range ∘ (Shell.diagram 1 0 h).lower) ∩
      torus (range ∘ (Shell.diagram 1 0 h).upper) := by
    rw [show bigonStart = fun _ => equatorCircle 1 0 (Circle.exp (-(π / 2))) from
      funext fun k => Subtype.ext
        (by rw [coe_equatorCircle_exp]; simp [bigonStart, Complex.exp_neg])]
    exact hmem _ (by simp)
  have hen : SymmetricProductSpace.mk bigonEnd ∈ torus (range ∘ (Shell.diagram 1 0 h).lower) ∩
      torus (range ∘ (Shell.diagram 1 0 h).upper) := by
    rw [show bigonEnd = fun _ => equatorCircle 1 0 (Circle.exp (π / 2)) from
      funext fun k => Subtype.ext (by rw [coe_equatorCircle_exp]; simp [bigonEnd])]
    exact hmem _ (by simp)
  obtain ⟨φ, h1, h2, h3⟩ := exists_bigonClass_equator (c := equatorCircle (-1) (-0))
    (by rw [neg_zero])
  refine ⟨⟨_, hst⟩, ⟨_, hen⟩, fun e => ?_, φ, h1, h2, fun p hp => ?_⟩
  · have e' : SymmetricProductSpace.mk bigonStart = SymmetricProductSpace.mk bigonEnd :=
      congrArg Subtype.val e
    have := congrArg (fun w : Equator => (w : ℂ).im) (congrFun (FirstPower.mk_injective e') 0)
    simp [bigonStart, bigonEnd] at this
    norm_num at this
  · exact h3 p (fun m => hp.1 (Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), m⟩)))
      (fun m => hp.1 (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), m⟩)))
      (not_abs_logRadius_le_of_mem_outerRegions hp)

end Sutured.Shell
