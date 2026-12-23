import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Algebra.BigOperators.Finprod


noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup

def multiIndexNorm {m : ℕ} (n : Fin m → ℕ) : ℕ := ∑ j, n j

namespace DrinfeldJimbo

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

def simpleReflection (i : ι) (μ : ι → ℤ) : ι → ℤ := μ - (2 * (μ ᵥ* P) i / A i i) • C i

def braidExponent (i j : ι) : ℕ := (-(2 * A i j / A i i)).toNat

def pbwRoot (w : List ι) (r : Fin w.length) : ι → ℤ :=
  ((w.take r).map (simpleReflection A P C)).foldr (· ·) (C w[r])

def pbwWeight (w : List ι) (n : Fin w.length → ℕ) : ι → ℤ := ∑ r, (n r : ℤ) • pbwRoot A P C w r

local notation "𝕧" => ratParam k

def evenNegativePart : Subalgebra (RatFunc k) (DrinfeldJimbo k A P C) :=
  Algebra.adjoin _ (Set.range fun i => F i * K (C i))

end DrinfeldJimbo

namespace UqSimplyConnected

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

def evenTorusPart : Subalgebra (RatFunc k) (UqSimplyConnected k A) :=
  Algebra.adjoin _ (Set.range fun μ : ι → ℤ => DrinfeldJimbo.K (2 • μ))

end UqSimplyConnected

end QuantumGroup
