import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Complex

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.Conformal.Basic

/-- The state space `ℂ²` of the Frobenius-algebra TQFT. -/
abbrev FrobH := EuclideanSpace ℂ (Fin 2)

/-- The field `a ∈ ℂ²` acts on `ℂ²` by componentwise multiplication. -/
def mulOp (a : Fin 2 → ℂ) : Module.End ℂ FrobH where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

/-- The unit `(1, 1)/√2` of `ℂ²`, normalised for the inner product of the counit. -/
def frobVacuum : FrobH := WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℝ)

theorem norm_frobVacuum : ‖frobVacuum‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [frobVacuum]

/-- **Inhabitant.** The 2d TQFT of the Frobenius algebra `ℂ²` in radial quantization: vacuum
`|0⟩ = 1`, the field `a ∈ ℂ²` at every point `z` the multiplication by `a`, correlators the
radially ordered vacuum expectation values. -/
def frobRQ : CFT.RadialQuantization (Fin 2 → ℂ) FrobH where
  vacuum := frobVacuum
  norm_vacuum := norm_frobVacuum
  op a _ := mulOp a
  corr l := inner ℂ frobVacuum
    (((l.mergeSort fun p q => decide (CFT.radialTime q.2 ≤ CFT.radialTime p.2)).map
      (fun p => mulOp p.1)).prod frobVacuum)
  corr_eq _ _ _ := rfl

/-- The one-point function of the field `a` is the counit `ε(a) = (a₀ + a₁)/2`. -/
theorem frobRQ_corr_single (a : Fin 2 → ℂ) (z : ℂ) :
    frobRQ.corr [(a, z)] = (a 0 + a 1) / 2 := by
  simp [frobRQ, mulOp, frobVacuum, PiLp.inner_apply, Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
  field_simp
  rw [h2]
  ring

end QT.Witnesses.Algebra.Vertex.Conformal.Basic

