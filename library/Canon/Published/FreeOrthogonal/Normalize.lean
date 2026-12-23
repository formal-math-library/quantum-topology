import Canon.Published.QuantumGroup.FreeOrthogonalCup
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The normalised parameter of a free orthogonal quantum group

Let `F ∈ GL_n(ℂ)` with `F F̄ = c`, for a real number `c`.  The vector `t_F = ∑ i, e_i ⊗ F e_i` has the
norm `√(Tr (F* F))`.  Division by this number gives a vector `t` of norm `1`, which belongs to the
multiple `F / √(Tr (F* F))` of `F` and solves the conjugate equation `(t* ⊗ 1) (1 ⊗ t) = β` with
`β = c / Tr (F* F)`.

## Main definitions

* `Published.FreeOrthogonal.normalize F`: the matrix `F / √(Tr (F* F))`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Published.FreeOrthogonal

variable {n : ℕ} [NeZero n]

theorem trace_conjTranspose_mul_self_pos (F : GL (Fin n) ℂ) : 0 < (F.1ᴴ * F.1).trace :=
  (posSemidef_conjTranspose_mul_self F.1).trace_nonneg.lt_of_ne' fun h =>
    F.ne_zero (trace_conjTranspose_mul_self_eq_zero_iff.1 h)

/-- The *normalised parameter* `F / √(Tr (F* F))` of the free orthogonal quantum group `O⁺(F)`.  Its
vector `∑ i, e_i ⊗ F e_i / √(Tr (F* F))` has norm `1`.

See more: bdv-ergodic-coactions-with p.20
Convention: the source divides the vector t_F by its norm; as t_F is linear in F, it is the same to divide F. -/
def normalize (F : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  Units.mk0 (((√(F.1ᴴ * F.1).trace.re)⁻¹ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2
      (Complex.pos_iff.1 (trace_conjTranspose_mul_self_pos F)).1))) • F

theorem coe_normalize (F : GL (Fin n) ℂ) :
    (normalize F).1 = (√(F.1ᴴ * F.1).trace.re)⁻¹ • F.1 :=
  Complex.coe_smul _ _

end Published.FreeOrthogonal
