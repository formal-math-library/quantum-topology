import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

universe u v

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]

/-- `U(𝔤)⟦h⟧` as a `k⟦h⟧`-algebra, `k⟦h⟧` acting coefficientwise through `k → U(𝔤)`; it is the
h-adic completion of `U(𝔤) ⊗ k⟦h⟧`, on which the source puts the ribbon structure.
See more: le-murakami-universal-vk, p. 60, prose (auxiliary; the printed notion is the ribbon Hopf
algebra, `RibbonQuantization`).
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
instance powerSeriesAlgebra :
    Algebra (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L)) :=
  (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k L))).toAlgebra' fun c x => by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, PowerSeries.coeff_map, Prod.snd_swap, Algebra.commutes]

end UniversalEnvelopingAlgebra
