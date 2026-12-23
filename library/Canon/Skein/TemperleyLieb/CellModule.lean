import Canon.Skein.TemperleyLieb.Diagram
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open Finset

namespace TemperleyLieb

variable {n : ℕ}

structure CupCap {p : ℕ} (x y : LinkState n p) where
  diagram : NDiagram n
  pair_inl : ∀ i, x.1.pair i ≠ i → diagram.pair (.inl i) = .inl (x.1.pair i)
  pair_inr : ∀ j, y.1.pair j ≠ j → diagram.pair (.inr j) = .inr (y.1.pair j)
  isThroughLine : ∀ i, x.1.pair i = i → diagram.IsThroughLine (.inl i)

end TemperleyLieb
