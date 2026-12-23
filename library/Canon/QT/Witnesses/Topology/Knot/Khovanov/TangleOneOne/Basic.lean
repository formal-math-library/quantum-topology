import Canon.Topology.Knot.Khovanov.TangleOneOne.Basic
import Canon.Topology.Knot.Khovanov.TangleOneOne.Basic.Sanity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log


noncomputable section

open Set Real CategoryTheory Khovanov
open scoped ContDiff
open scoped TensorProduct

namespace QT.Witnesses.Topology.Knot.Khovanov.TangleOneOne.Basic

def modA : GradedAModule.{0} := TangleOneOneSanity.frobeniusAModule

def baseIsoA : modA ≅ modA := Iso.refl _

theorem actionMul_deformedCoaction_one :
    actionMul (R := GroundRing) (DualNumber GroundRing)
        (deformedCoaction (DualNumber GroundRing) GroundRing.c 1) =
      (2 : GroundRing) • (DualNumber.eps : DualNumber GroundRing) := by
  rw [TangleOneOneSanity.actionMul_deformedCoaction, smul_eq_mul, mul_one]

theorem two_eps_ne_zero :
    (2 : GroundRing) • (DualNumber.eps : DualNumber GroundRing) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this



def ellipse (a t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((a + cos (2 * π * t), 1 / 2 + sin (2 * π * t) / 4), 0)

theorem contDiff_ellipse (a : ℝ) : ContDiff ℝ ∞ (ellipse a) := by
  unfold ellipse; fun_prop

theorem periodic_ellipse (a : ℝ) : Function.Periodic (ellipse a) 1 := fun t => by
  simp only [ellipse, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem hasDerivAt_ellipse_proj (a t : ℝ) :
    HasDerivAt (fun s => (ellipse a s).1)
      (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π) / 4) t := by
  have h := HasDerivAt.const_mul (2 * π) (hasDerivAt_id t)
  simp only [mul_one] at h
  exact HasDerivAt.prodMk (HasDerivAt.const_add a (HasDerivAt.cos h))
    (HasDerivAt.const_add (1 / 2) (HasDerivAt.div_const (HasDerivAt.sin h) 4))

theorem hasDerivAt_ellipse (a t : ℝ) :
    HasDerivAt (ellipse a)
      ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π) / 4), 0) t :=
  HasDerivAt.prodMk (hasDerivAt_ellipse_proj a t) (hasDerivAt_const t (0 : ℝ))

theorem ellipse_vel_ne_zero (t : ℝ) :
    ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π) / 4) : ℝ × ℝ) ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hπ : (2 * π) ≠ 0 := by positivity
  have hs : sin (2 * π * t) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact neg_eq_zero.1 h
    · exact absurd h hπ
  have hc : cos (2 * π * t) = 0 := by
    have : cos (2 * π * t) * (2 * π) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hπ
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [hs, hc] at this; norm_num at this

theorem ellipse_eq {a s t : ℝ} (h : ellipse a s = ellipse a t) : ∃ k : ℤ, t = s + k := by
  have hc : cos (2 * π * s) = cos (2 * π * t) := by
    have := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1) h; simpa [ellipse] using this
  have hs : sin (2 * π * s) = sin (2 * π * t) := by
    have := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.2) h; simpa [ellipse] using this
  have he : Complex.exp (↑(2 * π * s) * Complex.I) = Complex.exp (↑(2 * π * t) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have hπ : π ≠ 0 := pi_ne_zero
  push_cast
  have : 2 * π * s = 2 * π * (t + n) := by rw [this]; ring
  have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this
  linarith

theorem ellipse_height_mem (a t : ℝ) : (ellipse a t).1.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_one_le_sin (2 * π * t)
  have h2 := sin_le_one (2 * π * t)
  simp only [ellipse, mem_Ioo]
  constructor <;> linarith

theorem ellipse_fst_mem (a t : ℝ) : (ellipse a t).1.1 ∈ Icc (a - 1) (a + 1) := by
  have h1 := neg_one_le_cos (2 * π * t)
  have h2 := cos_le_one (2 * π * t)
  simp only [ellipse, mem_Icc]
  constructor <;> linarith

def markedUnlink : MarkedLink where
  n := 1
  marked := ellipse 0
  circle := fun _ => ellipse 3
  contDiff_marked := contDiff_ellipse 0
  contDiff_circle := fun _ => contDiff_ellipse 3
  periodic_marked := periodic_ellipse 0
  periodic := fun _ => periodic_ellipse 3
  deriv_marked_ne_zero := fun t => by
    rw [(hasDerivAt_ellipse 0 t).deriv]
    intro h
    exact ellipse_vel_ne_zero t (congrArg Prod.fst h)
  deriv_circle_ne_zero := fun _ t => by
    rw [(hasDerivAt_ellipse 3 t).deriv]
    intro h
    exact ellipse_vel_ne_zero t (congrArg Prod.fst h)
  marked_eq := fun _ _ h => ellipse_eq h
  circle_eq := fun i j _ _ h => ⟨Subsingleton.elim i j, ellipse_eq h⟩
  circle_ne_marked := fun _ s t h => by
    have h1 := (ellipse_fst_mem 3 s).1
    have h2 := (ellipse_fst_mem 0 t).2
    have h3 : (ellipse 3 s).1.1 = (ellipse 0 t).1.1 := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1) h
    linarith



end QT.Witnesses.Topology.Knot.Khovanov.TangleOneOne.Basic
