/-
The discs under the arches of the surface of handles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Trisection.Proofs.Flat.Planes
import Canon.Trisection.Proofs.Flat.Tube
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The disc under an arch

Round the lower half of the hole of a handle, take the angle from the bottom and the signed root
of the excess of the squared distance from the centre.  Where `x ^ 2 / 4 + (y - 1) ^ 2 < 1` these
are coordinates of an embedded plane of the surface, which holds the part of the handle over the
rectangle `|x| ≤ 5 / 8`, `1 / 16 ≤ y ≤ 1` in a closed disc.

## Main definitions

* `HandleCalculus.Flat.tubePoint`: the point with given coordinates.
* `HandleCalculus.Flat.hiddenBox`: the part over the rectangle.

## Main results

* `HandleCalculus.Flat.exists_handlePlane`: the plane.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The distance from the centre of the hole of the point with coordinate `v`. -/
def tubeRadius (v : ℝ) : ℝ := √(1 / 4 + v ^ 2)

/-- The level of the point with coordinates `φ`, `v`. -/
def tubeLevel (φ v : ℝ) : ℝ := 1 - tubeRadius v * Real.cos φ

/-- The handle coordinates of the point with the angle `φ` from the bottom of the hole and the
signed root `v` of the excess of the squared distance. -/
def tubePoint (φ v : ℝ) : ℝ × ℝ × ℝ :=
  (tubeRadius v * Real.sin φ, v * √(tubeLevel φ v * tubeFactor (v ^ 2)),
    tubeLevel φ v - (v * √(tubeLevel φ v * tubeFactor (v ^ 2))) ^ 2)

/-- The bound of `v` at the angle `φ`. -/
def tubeBound (φ : ℝ) : ℝ := √(1 / (Real.cos φ ^ 2 + Real.sin φ ^ 2 / 4) - 1 / 4)

theorem tubeBound_den_mem (φ : ℝ) :
    Real.cos φ ^ 2 + Real.sin φ ^ 2 / 4 ∈ Icc (1 / 4 : ℝ) 1 := by
  have := Real.sin_sq_add_cos_sq φ
  constructor <;> nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]

theorem sq_tubeBound (φ : ℝ) :
    tubeBound φ ^ 2 = 1 / (Real.cos φ ^ 2 + Real.sin φ ^ 2 / 4) - 1 / 4 := by
  obtain ⟨h0, h1⟩ := tubeBound_den_mem φ
  refine Real.sq_sqrt ?_
  rw [sub_nonneg, le_div_iff₀ (by linarith)]
  linarith

theorem tubeBound_pos (φ : ℝ) : 0 < tubeBound φ := by
  obtain ⟨h0, h1⟩ := tubeBound_den_mem φ
  refine Real.sqrt_pos.2 ?_
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  linarith

theorem tubeRadius_pos (v : ℝ) : 0 < tubeRadius v := Real.sqrt_pos.2 (by positivity)

theorem sq_tubeRadius (v : ℝ) : tubeRadius v ^ 2 = 1 / 4 + v ^ 2 := Real.sq_sqrt (by positivity)

section
variable {φ v : ℝ}

theorem tube_bounds (hv : v ^ 2 < tubeBound φ ^ 2) :
    tubeRadius v < 2 ∧ tubeLevel φ v ∈ Ioo (0 : ℝ) 2 ∧ |tubeRadius v * Real.sin φ| < 2 ∧
      v ^ 2 ∈ Icc (0 : ℝ) 4 := by
  obtain ⟨h0, -⟩ := tubeBound_den_mem φ
  rw [sq_tubeBound, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith),
    show v ^ 2 + 1 / 4 = tubeRadius v ^ 2 by rw [sq_tubeRadius]; ring] at hv
  have hr := tubeRadius_pos v
  have h4 : tubeRadius v ^ 2 < 4 := by nlinarith [sq_nonneg (tubeRadius v)]
  refine ⟨by nlinarith, ⟨?_, ?_⟩, abs_lt_of_sq_lt_sq ?_ two_pos.le,
    sq_nonneg v, by linarith [sq_tubeRadius v]⟩
  all_goals (try simp only [tubeLevel])
  all_goals nlinarith [mul_nonneg (sq_nonneg (tubeRadius v)) (sq_nonneg (Real.sin φ)),
    mul_nonneg (sq_nonneg (tubeRadius v)) (sq_nonneg (Real.cos φ))]

theorem sq_tubePoint (hv : v ^ 2 < tubeBound φ ^ 2) :
    (tubePoint φ v).2.1 ^ 2 = potential (tubePoint φ v).1 (tubeLevel φ v) := by
  obtain ⟨-, ⟨hy, -⟩, -, hI⟩ := tube_bounds hv
  have hd : holeDist (tubePoint φ v).1 (tubeLevel φ v) = 1 / 4 + v ^ 2 := by
    simp only [tubePoint, tubeLevel, holeDist]
    linear_combination tubeRadius v ^ 2 * Real.sin_sq_add_cos_sq φ + sq_tubeRadius v
  rw [potential, hd, weight_quarter_add hI, show (tubePoint φ v).2.1 =
    v * √(tubeLevel φ v * tubeFactor (v ^ 2)) from rfl, mul_pow,
    Real.sq_sqrt (mul_nonneg hy.le (tubeFactor_pos _).le)]
  ring

theorem tubePoint_level (φ v : ℝ) :
    (tubePoint φ v).2.2 + (tubePoint φ v).2.1 ^ 2 = tubeLevel φ v := by
  simp only [tubePoint]
  ring

theorem tubePoint_small (hv : v ^ 2 < tubeBound φ ^ 2) :
    bump (tubePoint φ v).1 (tubePoint φ v).2.1 (tubePoint φ v).2.2 = (tubePoint φ v).2.2 ∧
      |(tubePoint φ v).1| + |(tubePoint φ v).2.1| < 4 ∧ |(tubePoint φ v).2.2| < 5 := by
  obtain ⟨-, ⟨hy, hy2⟩, hx, -⟩ := tube_bounds hv
  have hh := tubePoint_level φ v
  have hw : (tubePoint φ v).2.1 ^ 2 ≤ tubeLevel φ v :=
    (sq_tubePoint hv).trans_le (mul_le_of_le_one_right hy.le (weight_le_one _))
  refine ⟨bump_eq_iff.2 (by rw [hh]; exact sq_tubePoint hv), ?_, abs_lt.2 ⟨?_, ?_⟩⟩
  · have : |(tubePoint φ v).2.1| < 2 := abs_lt_of_sq_lt_sq (by linarith) two_pos.le
    linarith [show |(tubePoint φ v).1| < 2 from hx]
  all_goals nlinarith [sq_nonneg (tubePoint φ v).2.1]

end

/-- The part of a handle over the rectangle about the lower half of the hole. -/
def hiddenBox : Set (ℝ × ℝ × ℝ) :=
  {q | bump q.1 q.2.1 q.2.2 = q.2.2 ∧ |q.1| ≤ 5 / 8 ∧
    q.2.2 + q.2.1 ^ 2 ∈ Icc (1 / 16 : ℝ) 1}

theorem hiddenBox_bounds {q : ℝ × ℝ × ℝ} (h : q ∈ hiddenBox) :
    |q.1| ≤ 5 / 8 ∧ |q.2.1| ≤ 1 ∧ |q.2.2| ≤ 2 := by
  obtain ⟨e, hx, h0, h1⟩ := h
  have hP := bump_eq_iff.1 e
  have hw : q.2.1 ^ 2 ≤ 1 := hP ▸
    (mul_le_of_le_one_right (by linarith) (weight_le_one _)).trans h1
  exact ⟨hx, abs_le_one_iff_mul_self_le_one.2 (by nlinarith),
    abs_le.2 ⟨by linarith, by linarith [sq_nonneg q.2.1]⟩⟩

theorem isCompact_hiddenBox : IsCompact hiddenBox := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
    (fun q hq => (?_ : q ∈ Icc (-(5 / 8) : ℝ) (5 / 8) ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2))
  · exact (isClosed_eq (g := fun q : ℝ × ℝ × ℝ => q.2.2) contDiff_bump.continuous
      (by fun_prop)).inter ((isClosed_le (f := fun q : ℝ × ℝ × ℝ => |q.1|) (by fun_prop)
        continuous_const).inter
          (isClosed_Icc.preimage (f := fun q : ℝ × ℝ × ℝ => q.2.2 + q.2.1 ^ 2) (by fun_prop)))
  · obtain ⟨h1, h2, h3⟩ := hiddenBox_bounds hq
    exact ⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3⟩

/-- The two coordinates of the plane. -/
def discCoords (z : E2) : ℝ × ℝ :=
  (4 / π * Real.arctan (z 0), tubeBound (4 / π * Real.arctan (z 0)) * (z 1 / √(1 + z 1 ^ 2)))

theorem contDiff_tubeBound : ContDiff ℝ ∞ tubeBound :=
  ((contDiff_const.div ((Real.contDiff_cos.pow 2).add ((Real.contDiff_sin.pow 2).div_const 4))
    fun φ => by linarith [(tubeBound_den_mem φ).1]).sub contDiff_const).sqrt fun φ => by
      have := tubeBound_pos φ
      rw [tubeBound, Real.sqrt_pos] at this
      exact this.ne'

theorem contDiff_discCoords : ContDiff ℝ ∞ discCoords := by
  have hφ : ContDiff ℝ ∞ fun z : E2 => 4 / π * Real.arctan (z 0) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))
  exact hφ.prodMk ((contDiff_tubeBound.comp hφ).mul (ContDiff.div (by fun_prop)
    ((contDiff_const.add (ContDiff.pow (by fun_prop) 2)).sqrt fun z => by positivity)
    fun z => by positivity))

theorem sq_discCoords_lt (z : E2) : (discCoords z).2 ^ 2 < tubeBound (discCoords z).1 ^ 2 := by
  simp only [discCoords]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  refine mul_lt_of_lt_one_right (pow_pos (tubeBound_pos _) 2) ?_
  rw [div_lt_one (by positivity)]
  linarith

theorem abs_discCoords_lt (z : E2) : |(discCoords z).1| < 2 := by
  simp only [discCoords]
  have h1 := Real.arctan_lt_pi_div_two (z 0)
  have h2 := Real.neg_pi_div_two_lt_arctan (z 0)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / π), div_mul_eq_mul_div,
    div_lt_iff₀ Real.pi_pos]
  have : |Real.arctan (z 0)| < π / 2 := abs_lt.2 ⟨by linarith, h1⟩
  linarith

/-- The offset of a point from the centre of the hole, downwards first. -/
def holeOffset (q : ℝ × ℝ × ℝ) : ℂ :=
  ((1 - (q.2.2 + q.2.1 ^ 2) : ℝ) : ℂ) + (q.1 : ℂ) * Complex.I

/-- The left inverse of the plane in handle coordinates. -/
def discInverse (q : ℝ × ℝ × ℝ) : E2 :=
  let φ := (Complex.log (holeOffset q)).im
  let β := q.2.1 / √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) / tubeBound φ
  !₂[Real.tan (π / 4 * φ), β / √(1 - β ^ 2)]

theorem norm_sq_holeOffset (q : ℝ × ℝ × ℝ) :
    ‖holeOffset q‖ ^ 2 = holeDist q.1 (q.2.2 + q.2.1 ^ 2) := by
  rw [Complex.sq_norm, holeOffset, Complex.normSq_add_mul_I, holeDist]
  ring

theorem holeOffset_tubePoint (φ v : ℝ) : holeOffset (tubePoint φ v) =
    (tubeRadius v : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
  rw [holeOffset, tubePoint_level]
  simp only [tubePoint, tubeLevel]
  push_cast
  ring

theorem discInverse_tubePoint (z : E2) :
    discInverse (tubePoint (discCoords z).1 (discCoords z).2) = z ∧
      DifferentiableAt ℝ discInverse (tubePoint (discCoords z).1 (discCoords z).2) := by
  obtain ⟨φ, v, hφv⟩ : ∃ φ v, discCoords z = (φ, v) := ⟨_, _, rfl⟩
  rw [hφv]
  dsimp only
  have hv : v ^ 2 < tubeBound φ ^ 2 := by simpa [hφv] using sq_discCoords_lt z
  have hφ : |φ| < 2 := by simpa [hφv] using abs_discCoords_lt z
  have hφπ : φ ∈ Ioo (-π) π := by
    rw [abs_lt] at hφ
    constructor <;> linarith [Real.pi_gt_three]
  obtain ⟨-, ⟨hy, -⟩, -, -⟩ := tube_bounds hv
  set q := tubePoint φ v with hq
  have hr := tubeRadius_pos v
  have hlevel : q.2.2 + q.2.1 ^ 2 = tubeLevel φ v := tubePoint_level φ v
  have harg : (Complex.log (holeOffset q)).im = φ := by
    rw [Complex.log_im, hq, holeOffset_tubePoint,
      Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφπ.1, hφπ.2.le⟩]
  have hnorm : ‖holeOffset q‖ ^ 2 - 1 / 4 = v ^ 2 := by
    rw [hq, holeOffset_tubePoint, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_tubeRadius]
    ring
  have hk : 0 < √(tubeLevel φ v * tubeFactor (v ^ 2)) :=
    Real.sqrt_pos.2 (mul_pos hy (tubeFactor_pos _))
  have hB := tubeBound_pos φ
  have hβ : q.2.1 / √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) /
      tubeBound φ = v / tubeBound φ := by
    rw [hlevel, hnorm, hq]
    simp only [tubePoint]
    rw [mul_div_assoc, div_self hk.ne', mul_one]
  have hβ1 : 0 < 1 - (v / tubeBound φ) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (pow_pos hB 2)]
    exact hv
  constructor
  · simp only [discInverse, harg, hβ]
    simp only [discCoords, Prod.mk.injEq] at hφv
    obtain ⟨e1, e2⟩ := hφv
    ext i
    fin_cases i
    · simp only [← e1]
      simp [show π / 4 * (4 / π * Real.arctan (z 0)) = Real.arctan (z 0) by
        field_simp, Real.tan_arctan]
    · have hz : (0 : ℝ) < 1 + z 1 ^ 2 := by positivity
      rw [← e2, e1, mul_div_cancel_left₀ _ hB.ne', show 1 - (z 1 / √(1 + z 1 ^ 2)) ^ 2 =
        (1 / √(1 + z 1 ^ 2)) ^ 2 by rw [div_pow, div_pow, Real.sq_sqrt hz.le]; field_simp; ring,
        Real.sqrt_sq (by positivity)]
      simp
      field_simp
  · have hoff : DifferentiableAt ℝ holeOffset q := by
      unfold holeOffset
      exact (Complex.ofRealCLM.differentiableAt.comp q
        (f := fun q : ℝ × ℝ × ℝ => 1 - (q.2.2 + q.2.1 ^ 2)) (by fun_prop)).add
        ((Complex.ofRealCLM.differentiableAt.comp q
          (f := fun q : ℝ × ℝ × ℝ => q.1) (by fun_prop)).mul_const _)
    have hslit : holeOffset q ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, harg]
      exact ⟨hφπ.2.ne, fun h => by
        have := congrArg (‖·‖ ^ 2) h
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        nlinarith [sq_nonneg v]⟩
    have hang : DifferentiableAt ℝ (fun q => (Complex.log (holeOffset q)).im) q :=
      Complex.imCLM.differentiableAt.comp q
        (((Complex.differentiableAt_log hslit).restrictScalars ℝ).comp q hoff)
    have hns : DifferentiableAt ℝ (fun q => ‖holeOffset q‖ ^ 2 - 1 / 4) q :=
      ((hoff.norm_sq ℝ).sub (differentiableAt_const _))
    have hsqrt : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ =>
        √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4))) q := by
      refine DifferentiableAt.sqrt (DifferentiableAt.mul (by fun_prop)
        ((contDiff_tubeFactor.differentiable (by simp) _).comp q hns)) ?_
      rw [hlevel, hnorm]
      exact (mul_pos hy (tubeFactor_pos _)).ne'
    have hsq0 : √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) ≠ 0 := by
      rw [hlevel, hnorm]
      exact hk.ne'
    have hb : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.1 /
        √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) /
          tubeBound (Complex.log (holeOffset q)).im) q := by
      have hfst : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.1) q := by fun_prop
      have hbound : DifferentiableAt ℝ
          (fun q : ℝ × ℝ × ℝ => tubeBound (Complex.log (holeOffset q)).im) q :=
        (contDiff_tubeBound.differentiable (by simp) _).comp q hang
      simp only [div_eq_mul_inv]
      exact (hfst.fun_mul (hsqrt.fun_inv hsq0)).fun_mul (hbound.fun_inv (tubeBound_pos _).ne')
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => (q.2.1 /
        √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) /
          tubeBound (Complex.log (holeOffset q)).im) / √(1 - (q.2.1 /
        √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) /
          tubeBound (Complex.log (holeOffset q)).im) ^ 2)) q := by
      have hden := ((differentiableAt_const (1 : ℝ)).fun_sub (hb.fun_pow 2)).sqrt (by
        simp only [harg, hβ]
        exact hβ1.ne')
      have hinv := hden.fun_inv (by
        simp only [harg, hβ]
        exact (Real.sqrt_pos.2 hβ1).ne')
      simpa only [div_eq_mul_inv] using hb.fun_mul hinv
    have h1 : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ => Real.tan (π / 4 * (Complex.log (holeOffset q)).im)) q := by
      refine (Real.differentiableAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne').comp q
        (hang.const_mul _)
      all_goals
        simp only [harg]
        nlinarith [abs_lt.1 hφ, Real.pi_pos]
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h1, h2]

theorem one_add_sq_div_sqrt {β : ℝ} (h : 0 < 1 - β ^ 2) :
    1 + (β / √(1 - β ^ 2)) ^ 2 = (1 / √(1 - β ^ 2)) ^ 2 := by
  rw [div_pow, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

variable {n : ℕ} (w : BraidWord (n + 1)) (k : Fin (codeWord w).length)

/-- An embedded plane of the surface within a window holds the part over the rectangle in a
closed disc. -/
theorem exists_handlePlane :
    ∃ c : E2 → (surfaceFunction w).ZeroSet, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c ∧ Injective c ∧
      range c ⊆ incl ⁻¹' handleWindow w k ∧
      ∃ r, incl ⁻¹' (handlePoint w k '' hiddenBox) ⊆ c '' closedBall 0 r := by
  have hsm : ContDiff ℝ ∞ fun z : E2 => tubePoint (discCoords z).1 (discCoords z).2 := by
    have hφ := contDiff_discCoords.fst
    have hv := contDiff_discCoords.snd
    have hr : ContDiff ℝ ∞ fun z : E2 => tubeRadius (discCoords z).2 :=
      (contDiff_const.add (hv.pow 2)).sqrt fun z => by positivity
    have hy : ContDiff ℝ ∞ fun z : E2 => tubeLevel (discCoords z).1 (discCoords z).2 :=
      contDiff_const.sub (hr.mul hφ.cos)
    have hW : ContDiff ℝ ∞ fun z : E2 => (discCoords z).2 *
        √(tubeLevel (discCoords z).1 (discCoords z).2 * tubeFactor ((discCoords z).2 ^ 2)) :=
      hv.mul ((hy.mul (contDiff_tubeFactor.comp (hv.pow 2))).sqrt fun z =>
        (mul_pos (tube_bounds (sq_discCoords_lt z)).2.1.1 (tubeFactor_pos _)).ne')
    exact (hr.mul hφ.sin).prodMk (hW.prodMk (hy.sub (hW.pow 2)))
  have h0 : ∀ z, (surfaceFunction w).toFun
      (handlePoint w k (tubePoint (discCoords z).1 (discCoords z).2)) = 0 := fun z => by
    obtain ⟨e, hs⟩ := tubePoint_small (sq_discCoords_lt z)
    show surfaceFun w _ = 0
    rw [surfaceFun_handlePoint w k hs, e, sub_self, mul_zero]
  have hback : ∀ z, 0 < alongRay w k (handlePoint w k (tubePoint (discCoords z).1
        (discCoords z).2)) ∧
      handleCoords w k (handlePoint w k (tubePoint (discCoords z).1 (discCoords z).2)) =
        tubePoint (discCoords z).1 (discCoords z).2 := fun z => by
    obtain ⟨-, hs, -⟩ := tubePoint_small (sq_discCoords_lt z)
    exact handleCoords_handlePoint w k ⟨by linarith [abs_nonneg (tubePoint (discCoords z).1
      (discCoords z).2).2.1], by linarith [abs_nonneg (tubePoint (discCoords z).1
      (discCoords z).2).1]⟩
  obtain ⟨c, hloc, hinj, hincl, hball⟩ := exists_plane ((contDiff_handlePoint w k).comp hsm) h0
    (fun p => discInverse (handleCoords w k p))
    (fun z => (show DifferentiableAt ℝ discInverse (handleCoords w k (handlePoint w k
        (tubePoint (discCoords z).1 (discCoords z).2))) by
      rw [(hback z).2]
      exact (discInverse_tubePoint z).2).comp _
      ((contDiffAt_handleCoords w k (hback z).1).differentiableAt (by simp)))
    (fun z => by simp only [comp_apply, (hback z).2, (discInverse_tubePoint z).1])
  refine ⟨c, hloc, hinj, ?_, hball _ ?_ fun p hp => ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [mem_preimage, hincl]
    exact handlePoint_mem_handleWindow w k (tubePoint_small (sq_discCoords_lt z)).2
  · exact ((isCompact_hiddenBox.image (contDiff_handlePoint w k).continuous).isClosed.preimage
      RegularFunction.isEmbedding_incl.continuous).isCompact
  obtain ⟨⟨x, W, h⟩, ⟨e, hx, hy0, hy1⟩, hqp⟩ := hp
  dsimp only at e hx hy0 hy1
  set y := h + W ^ 2 with hy_def
  set q : ℝ × ℝ × ℝ := (x, W, h)
  have hP := bump_eq_iff.1 e
  have hD := (potential_nonneg_iff.1 (hP ▸ sq_nonneg W)).2
  have hDle : holeDist x y < 4 := by
    rw [abs_le] at hx
    unfold holeDist
    nlinarith
  set τ := holeDist x y - 1 / 4
  have hτI : τ ∈ Icc (0 : ℝ) 4 := ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  have hG : 0 < y * tubeFactor τ := mul_pos (by linarith) (tubeFactor_pos _)
  set v := W / √(y * tubeFactor τ)
  have hv2 : v ^ 2 = τ := by
    simp only [v, div_pow, Real.sq_sqrt hG.le]
    rw [hP, potential, show holeDist x y = 1 / 4 + τ by simp [τ], weight_quarter_add hτI]
    field_simp [hG.ne', (tubeFactor_pos τ).ne']
    rw [← hy_def]
    ring
  set φ := Complex.arg (holeOffset q)
  have hre : 0 ≤ (holeOffset q).re := by
    simp only [holeOffset, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
    linarith
  have hφ : |φ| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hre
  have hrad : ‖holeOffset q‖ = tubeRadius v := by
    rw [tubeRadius, hv2, ← Real.sqrt_sq (norm_nonneg (holeOffset q)), norm_sq_holeOffset]
    simp [τ, q, y]
  have hc : tubeRadius v * Real.cos φ = 1 - y := by
    rw [← hrad, Complex.norm_mul_cos_arg]
    simp [holeOffset, q, y, -Complex.ofReal_pow]
  have hs : tubeRadius v * Real.sin φ = x := by
    rw [← hrad, Complex.norm_mul_sin_arg]
    simp [holeOffset, q, -Complex.ofReal_pow]
  have hlt : v ^ 2 < tubeBound φ ^ 2 := by
    have hd := (tubeBound_den_mem φ).1
    rw [sq_tubeBound, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith),
      show v ^ 2 + 1 / 4 = tubeRadius v ^ 2 by rw [sq_tubeRadius]; ring]
    rw [show tubeRadius v ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2 / 4) =
      (tubeRadius v * Real.cos φ) ^ 2 + (tubeRadius v * Real.sin φ) ^ 2 / 4 by ring, hc, hs]
    rw [abs_le] at hx
    nlinarith
  have hB := tubeBound_pos φ
  have hβ : 0 < 1 - (v / tubeBound φ) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (pow_pos hB 2)]
    exact hlt
  refine ⟨discInverse q, RegularFunction.isEmbedding_incl.injective ?_⟩
  rw [hincl, comp_apply, ← hqp]
  congr 1
  have hang : (Complex.log (holeOffset q)).im = φ := Complex.log_im _
  have hv' : q.2.1 / √((q.2.2 + q.2.1 ^ 2) * tubeFactor (‖holeOffset q‖ ^ 2 - 1 / 4)) = v := by
    rw [norm_sq_holeOffset]
  have hφ' : -(π / 2) < π / 4 * φ ∧ π / 4 * φ < π / 2 := by
    have := abs_le.1 hφ
    have := Real.pi_lt_four
    constructor <;> nlinarith [Real.pi_pos]
  have e : discCoords (discInverse q) = (φ, v) := by
    simp only [discCoords, discInverse, hang, hv']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.arctan_tan hφ'.1 hφ'.2, show 4 / π * (π / 4 * φ) = φ by field_simp]
    refine Prod.ext rfl ?_
    show tubeBound φ * _ = v
    rw [one_add_sq_div_sqrt hβ, Real.sqrt_sq (by positivity)]
    rw [div_div_div_cancel_right₀ (Real.sqrt_pos.2 hβ).ne', div_one, mul_div_cancel₀ _ hB.ne']
  rw [e]
  have hy : tubeLevel φ v = y := by rw [tubeLevel, hc]; ring
  have hW : v * √(y * tubeFactor (v ^ 2)) = W := by
    rw [hv2]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hG).ne'
  simp only [tubePoint, hy, hs, hW]
  exact Prod.ext rfl (Prod.ext rfl (by simp [hy_def, q]))

end HandleCalculus.Flat

end
