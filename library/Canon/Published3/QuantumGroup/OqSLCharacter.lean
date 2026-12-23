import Canon.Published3.Comodule.Character
import Canon.Published3.QuantumGroup.OqSLWeight

/-!
# Characters of comodules over `O_q(SL_n)` on the torus

The character of a finite-dimensional comodule over `O_q(SL_n)` is a function on quantum `SL_n`. Its
restriction to the torus of diagonal matrices lists the weights of the comodule.

## Main definition

* `Published3.OqSL.torusCharacter M`: the character of `M`, restricted to the torus.
-/

universe u

noncomputable section

namespace Published3.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The **character on the torus** of a finite-dimensional comodule `M` over `O_q(SL_n)`: the
restriction of its character, a function on quantum `SL_n`, to the torus of the diagonal matrices of
determinant one. A function on the torus is an element of the group algebra over `k` of the weight
lattice. Here the coefficient of `e^μ` is the dimension of the space of the vectors of weight `μ`,
read in `k`; so in characteristic zero this is the formal character of `M`.

Original citation: Parshall, Wang, Quantum linear groups.
See more: standard notion (Balagović, Chevalley restriction theorem for vector-valued functions on quantum
groups, arXiv:1004.0371, Section 1)
Convention: weights are in the coordinates of the fundamental weights. -/
def torusCharacter (M : FDComod k (QuantumGroup.OqSL k q n).1) :
    AddMonoidAlgebra k (Fin (n - 1) → ℤ) :=
  torusRestriction q n (comoduleCharacter M)

end Published3.OqSL

end
