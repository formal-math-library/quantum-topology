/-
The pairing of O_q(SL_n) with U_q(sl_n).
-/
import Canon.Lemmas.Links2.QuantumMatrix.SlPairing
import Canon.QuantumGroup.OqSL

/-!
# The pairing of `O_q(SL_n)` with `U_q(sl_n)`

## Main definition

* `Published2.QuantumMatrix.slPairing q n hq`: the pairing of `O_q(SL_n)` with `U_q(sl_n)`.
-/

noncomputable section

open QuantumGroup

universe u

namespace Published2.QuantumMatrix

/-- The **Hopf pairing** `⟨u, a⟩` of `U_q(sl_n)` with `O_q(SL_n)`, as the homomorphism `a ↦ ⟨·, a⟩`
from `O_q(SL_n)` to the convolution algebra of `U_q(sl_n)`: it sends the generator in row `i` and
column `j` to the matrix coefficient `t i j` of the vector representation, read on `U_q(sl_n)` along
its map to `U_q(gl_n)`.  For `n = 2` its values at `K`, `E` and `F` are the matrices
`(q, 0; 0, q⁻¹)`, `(0, 1; 0, 0)` and `(0, 0; 1, 0)`.

See more: costantino-le-stated-skein p.30
See more: standard textbooks
Convention: any `n` and any field replace `n = 2` and `ℚ(q^(1/2))`, and the parameter is named `q` instead of `q²`; `U_q(sl_n)` is the quantum group of the root lattice. -/
def slPairing {k : Type u} [Field k] (q : kˣ) (n : ℕ) (hq : q ^ 2 ≠ 1) :
    (OqSL k q n).1 →ₐ[k] WithConv (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k] k) :=
  OqSL.lift
    (fun i j => WithConv.toConv ((vectorCoefficient q hq i j).ofConv ∘ₗ
      (Uq.ofRootLattice q (glLattice n)).toLinearMap))
    (rel_vectorCoefficient_ofRootLattice hq)

end Published2.QuantumMatrix
