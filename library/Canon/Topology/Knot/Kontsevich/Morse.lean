import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.Kontsevich.KZ
import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.Algebra.Lie.BakerCampbellHausdorff
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Nilpotent
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.Topology.MappingClassGroup.Torelli
import Canon.Topology.ThreeManifold.HomologySphere.TwistSystem
import Canon.NumberTheory.HabiroRing.Basic
import Canon.Topology.ThreeManifold.HomologySphere.Vogel
import Mathlib.RingTheory.Nilpotent.Exp
import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot

noncomputable section

open Set MeasureTheory Real

local notation "Aʳ" => ReducedChordDiagramAlgebra ℂ

namespace ParametrizedKnot

variable (f : ParametrizedKnot)

structure DistinguishedTangle where
  region : Set ℂ
  isOpen_region : IsOpen region
  convex_region : Convex ℝ region
  bot : ℝ
  top : ℝ
  bot_lt_top : bot < top
  not_mem_frontier (θ : ℝ) : f.height θ ∈ Icc bot top → f.horizontal θ ∉ frontier region

def hump : ParametrizedKnot where
  toFun z := !₂[(z : ℂ).re, 0, (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2]
  injective' z w h := by
    have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      at h0 h2
    exact Circle.ext (Complex.ext h0 (by rw [h0] at h2; linarith))
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => ![cos t, 0, sin t + cos t * cos t - 1 / 2])
        ![-sin t, 0, cos t + (-sin t * cos t + cos t * -sin t)] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [hasDerivAt_cos t, hasDerivAt_const t (0 : ℝ),
          ((hasDerivAt_sin t).add ((hasDerivAt_cos t).mul (hasDerivAt_cos t))).sub_const _]
    have hd' : HasDerivAt (fun t => !₂[cos t, 0, sin t + cos t * cos t - 1 / 2])
        !₂[-sin t, 0, cos t + (-sin t * cos t + cos t * -sin t)] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h; have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_eq_zero] at h0 h2
    nlinarith [sin_sq_add_cos_sq t]

end ParametrizedKnot
