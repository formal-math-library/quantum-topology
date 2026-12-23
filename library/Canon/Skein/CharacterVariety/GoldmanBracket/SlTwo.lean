import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

open Matrix

namespace LieAlgebra.SpecialLinear

variable (R : Type*) [CommRing R]

def sl2X : sl (Fin 2) R := single (0 : Fin 2) 1 (by decide) 1

def sl2H : sl (Fin 2) R := singleSubSingle (0 : Fin 2) 1 1

def sl2Y : sl (Fin 2) R := single (1 : Fin 2) 0 (by decide) 1

def sl2NegTraceForm : LinearMap.BilinForm R (sl (Fin 2) R) :=
  LinearMap.mk₂ R (fun Z W => -trace (Z.val * W.val))
    (fun Z Z' W => by
      change -trace ((Z.val + Z'.val) * W.val) = _; rw [add_mul, trace_add, neg_add])
    (fun c Z W => by
      change -trace ((c • Z.val) * W.val) = _; rw [smul_mul_assoc, trace_smul, smul_neg])
    (fun Z W W' => by
      change -trace (Z.val * (W.val + W'.val)) = _; rw [mul_add, trace_add, neg_add])
    (fun c Z W => by
      change -trace (Z.val * (c • W.val)) = _; rw [mul_smul_comm, trace_smul, smul_neg])

end LieAlgebra.SpecialLinear
