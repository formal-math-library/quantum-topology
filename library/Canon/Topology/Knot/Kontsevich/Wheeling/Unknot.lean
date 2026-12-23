import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Topology.Knot.Kontsevich.Morse
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Canon.Topology.Knot.Khovanov.Basic
import Canon.Topology.Knot.Polynomial.Homfly
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Algebra.Lie.Duflo
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Canon.Topology.Knot.Tangle.MorseBead
import Mathlib.NumberTheory.Bernoulli
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

noncomputable section

open Function Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace FramedTangle

/-- The zero-framed unknot `O` of CDM's Theorem 11.4.1, as a framed tangle on one circle and no
arcs: the hump `H` (`ParametrizedKnot.hump`, in the plane `y = 0`, two maxima and two minima of
the height) translated by `(2, 0, 2)` into the box of width `4` and height `3`, with the constant
frame `(0, 1, 0)` (homotopic to the blackboard framing of the hump seen from `y = -∞`).
This is a chosen representative of `O`: the hump, with four critical points of the height,
not the round circle with one maximum.
See more: cdm-vassiliev-book, Theorem 11.4.1.
Catalogue: qt-con-zero-framed-hump-as-a-framed-knot. -/
def zeroFramedHump : FramedTangle 𝕎 :=
  have hy : ∀ t, (deriv (fun t => ParametrizedKnot.hump (Circle.exp t) + !₂[2, 0, 2]) t : ℝ³) 1 =
      0 :=
    fun t => by
      have hf : ContDiff ℝ ∞ (fun t => ParametrizedKnot.hump (Circle.exp t) + !₂[2, 0, 2] :
          ℝ → ℝ³) := ParametrizedKnot.hump.contDiff'.add contDiff_const
      have d := (PiLp.hasFDerivAt_apply 2 _ 1).comp_hasDerivAt t
        (hf.differentiable (by simp) t).hasDerivAt
      have hc : ((fun x : ℝ³ => x 1) ∘ fun t => ParametrizedKnot.hump (Circle.exp t) +
          !₂[2, 0, 2]) = fun _ => (0 : ℝ) := by
        funext s
        simp only [comp_apply, PiLp.add_apply]
        show (0 : ℝ) + 0 = 0
        exact add_zero 0
      rw [hc] at d
      exact ((hasDerivAt_const t (0 : ℝ)).unique d).symm
  { width := 4
    height := 3
    width_pos := by norm_num
    height_pos := by norm_num
    circ := fun _ z => ParametrizedKnot.hump z + !₂[2, 0, 2]
    arc := fun j => j.elim0
    circ_contDiff := fun _ => ParametrizedKnot.hump.contDiff'.add contDiff_const
    arc_contDiff := fun j => j.elim0
    circ_deriv_ne_zero := fun _ t => by
      rw [deriv_add_const]
      exact ParametrizedKnot.hump.deriv_ne_zero' t
    arc_deriv_ne_zero := fun j => j.elim0
    injective := by
      rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
      · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
        simp only [Sum.elim_inl, add_left_inj] at h
        rw [ParametrizedKnot.hump.injective' h]
      · exact j'.elim0
      · exact j.elim0
      · exact j.elim0
    topX := fun k => k.elim0
    bottomX := fun k => k.elim0
    topX_strictMono := fun k => k.elim0
    bottomX_strictMono := fun k => k.elim0
    topX_mem := fun k => k.elim0
    bottomX_mem := fun k => k.elim0
    arc_end := fun j => j.elim0
    circ_mem := fun _ z => by
      have h := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h
      show (ParametrizedKnot.hump z + !₂[2, 0, 2] : ℝ³) 0 ∈ Ioo 0 4 ∧
        (ParametrizedKnot.hump z + !₂[2, 0, 2] : ℝ³) 1 ∈ Ioo (-1) 1 ∧
        (ParametrizedKnot.hump z + !₂[2, 0, 2] : ℝ³) 2 ∈ Ioo 0 3
      simp only [PiLp.add_apply]
      show (z : ℂ).re + 2 ∈ Ioo 0 4 ∧ (0 : ℝ) + 0 ∈ Ioo (-1) 1 ∧
        (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2 + 2 ∈ Ioo 0 3
      simp only [mem_Ioo]
      refine ⟨⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg ((z : ℂ).re + 1), sq_nonneg ((z : ℂ).re - 1),
          sq_nonneg ((z : ℂ).im + 1), sq_nonneg ((z : ℂ).im - 1 / 2), sq_nonneg (z : ℂ).re]
    arc_mem := fun j => j.elim0
    circFrame := fun _ _ => !₂[0, 1, 0]
    arcFrame := fun j => j.elim0
    circFrame_contDiff := fun _ => contDiff_const
    arcFrame_contDiff := fun j => j.elim0
    circFrame_ne := fun _ t c h => by
      have h1 := congrArg (fun v : ℝ³ => v 1) h
      simp only [PiLp.smul_apply, hy t] at h1
      simp at h1
    arcFrame_ne := fun j => j.elim0
    arcFrame_end := fun j => j.elim0 }

end FramedTangle
