import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.RepresentationTheory.QuantumGroup.PBW
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis


noncomputable section

open scoped TensorProduct

open Module

namespace QuantumSlTwo

variable (K : Type*) [Field K]

abbrev WeightRep (n : ℕ) : Type _ := Fin n → K

def weightBasis (n : ℕ) : Basis (Fin n) K (WeightRep K n) := Pi.basisFun K (Fin n)

abbrev TensorRep {m : ℕ} (c : Fin m → ℕ) : Type _ := ⨂[K] j, WeightRep K (c j)

def tensorBasis {m : ℕ} (c : Fin m → ℕ) : Basis (∀ j, Fin (c j)) K (TensorRep K c) :=
  Basis.piTensorProduct fun j => weightBasis K (c j)

def matrixCoord {m : ℕ} {c c' : Fin m → ℕ} (A : TensorRep K c →ₗ[K] TensorRep K c')
    (a b : Fin m → ℕ) : K :=
  if h : (∀ j, a j < c j) ∧ ∀ j, b j < c' j then
    LinearMap.toMatrix (tensorBasis K c) (tensorBasis K c') A (fun j => ⟨b j, h.2 j⟩)
      (fun j => ⟨a j, h.1 j⟩)
  else 0

def qBracket (n : ℤ) : RatFunc ℚ := RatFunc.X ^ (2 * n) - RatFunc.X ^ (-(2 * n))

def qFalling (n k : ℤ) : RatFunc ℚ :=
  if 0 ≤ k then ∏ i ∈ Finset.range k.toNat, qBracket (n - i) else 0

def qBinom (n k : ℤ) : RatFunc ℚ := qFalling n k / qFalling k k

def fPlus (n₁ n₂ a b k : ℤ) : RatFunc ℚ :=
  (-1) ^ k * RatFunc.X ^ (-((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b) + k * (k - 1))) *
    qBinom (b + k) k * qFalling (n₁ - 1 + k - a) k

def fMinus (n₁ n₂ a b k : ℤ) : RatFunc ℚ :=
  RatFunc.X ^ ((n₁ - 1 - 2 * a - 2 * k) * (n₂ - 1 - 2 * b + 2 * k) + k * (k - 1)) *
    qBinom (a + k) k * qFalling (n₂ - 1 + k - b) k

def braidingCoeff (positive : Bool) (n₁ n₂ a b c d : ℕ) : RatFunc ℚ :=
  if a + b = c + d then
    if positive then fPlus n₁ n₂ a b ((c : ℤ) - b) else fMinus n₁ n₂ a b ((b : ℤ) - c)
  else 0

def braiding (positive : Bool) (n₁ n₂ : ℕ) :
    WeightRep (RatFunc ℚ) n₁ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₂ →ₗ[RatFunc ℚ]
      WeightRep (RatFunc ℚ) n₂ ⊗[RatFunc ℚ] WeightRep (RatFunc ℚ) n₁ :=
  Matrix.toLin ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂))
    ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁))
    (Matrix.of fun cd ab => braidingCoeff positive n₁ n₂ ab.1 ab.2 cd.1 cd.2)

def strandSwap {m : ℕ} (i : Fin (m - 1)) : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨i, by have := i.isLt; omega⟩ ⟨i + 1, by have := i.isLt; omega⟩

def braidWordColoring {m : ℕ} (c : Fin m → ℕ) : List (Fin (m - 1) × Bool) → Fin m → ℕ
  | [] => c
  | l :: w => braidWordColoring c w ∘ strandSwap l.1

def braidGenerator {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) (positive : Bool) :
    TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) (c ∘ strandSwap i) :=
  let l : Fin m := ⟨i, by have := i.isLt; omega⟩
  let r : Fin m := ⟨i + 1, by have := i.isLt; omega⟩
  Matrix.toLin (tensorBasis _ c) (tensorBasis _ _) (Matrix.of fun b a =>
    if ∀ j, j ≠ l → j ≠ r → (b j : ℕ) = a j then
      braidingCoeff positive (c l) (c r) (a l) (a r) (b l) (b r)
    else 0)

/-- The operator of a word in the letters `σ_i^{±1}` at the colours `c`: the composite of the
`braidGenerator`s of its letters, the last letter applied first, each at the colours produced by
the letters after it.

Convention: the part of `τ` defined here is its value on a word in the generators, computed by the two rules; invariance under the braid relations and `τ` on the braid group itself are `QuantumSlTwo.braidRep`, equal to it on the braid of every word. -/
def braidWordRep {m : ℕ} (c : Fin m → ℕ) : (w : List (Fin (m - 1) × Bool)) →
    TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) (braidWordColoring c w)
  | [] => LinearMap.id
  | l :: w => braidGenerator (braidWordColoring c w) l.1 l.2 ∘ₗ braidWordRep c w

end QuantumSlTwo

namespace ComplementaryLemmas.SlTwoBraiding

open QuantumSlTwo

/-- The diagonal operator `K` on `V(n_1) ⊗ ⋯ ⊗ V(n_m)`: it multiplies `e_{a_1} ⊗ ⋯ ⊗ e_{a_m}` by
`v^(n_1 + ⋯ + n_m - 2a_1 - ⋯ - 2a_m - m)`, where `v` is the square of the variable of
`ℚ(v^{1/2})`.  It is `K⁻¹`, the operator `QuantumSlTwo.enhancement`, with which the operators of
braids are composed.

See more: standard textbooks -/
def weightOperator {m : ℕ} (c : Fin m → ℕ) : Module.End (RatFunc ℚ) (TensorRep (RatFunc ℚ) c) :=
  Matrix.toLin (tensorBasis _ c) (tensorBasis _ c)
    (Matrix.diagonal fun a => RatFunc.X ^ (2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1)))

end ComplementaryLemmas.SlTwoBraiding

namespace QuantumSlTwo

/-- The enhancement of the braiding: the inverse `K⁻¹` of the diagonal operator
`K = ComplementaryLemmas.SlTwoBraiding.weightOperator`.  It multiplies `e_{a_1} ⊗ ⋯ ⊗ e_{a_m}` by
`v^(2a_1 + ⋯ + 2a_m + m - n_1 - ⋯ - n_m)`.

The enhanced map of a braid `β` is `τ̃(β) = τ(β) K⁻¹`, and the strands of a braid may be closed one
by one on the right with this operator: the partial trace of `B_±(n, n) ∘ (id ⊗ K⁻¹)` over the
second factor is a scalar, which it is not with `K` in the place of `K⁻¹`.

See more: standard textbooks
Convention: the name stands for `K⁻¹`, the factor of `τ̃(β)`, and not for `K`. -/
def enhancement {m : ℕ} (c : Fin m → ℕ) : Module.End (RatFunc ℚ) (TensorRep (RatFunc ℚ) c) :=
  Matrix.toLin (tensorBasis _ c) (tensorBasis _ c)
    (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1))))

end QuantumSlTwo
