/-
The invariants of Akutsu, Deguchi and Ohtsuki of coloured closed braids.
-/
import Canon.CGP.ModifiedDim
import Canon.Published3.YangBaxter.CloseStrands
import Canon.QuantumGroup.UnrolledRMatrix
import Canon.QuantumGroup.UnrolledSimple
import Canon.YangBaxter.BraidWord

/-!
# The invariants of Akutsu, Deguchi and Ohtsuki

At `q = exp (π i / r)` the unrolled quantum group of `sl(2)` has a module `V_α` of dimension `r`,
with a basis `v_0, …, v_(r-1)` of weight vectors, for every complex number `α`.  A strand of a braid
that is coloured by `α` carries this module, and the braid acts on the tensor product of the modules
of its strands through the R-matrix.  When all strands but the first are closed, an endomorphism of
the module of the first strand is left, which is a scalar when this module is simple.  The invariant
of the closed braid is this scalar times the modified dimension of the module.

Matrices act on columns: the entry in row `t` and column `s` is the coefficient of the basis vector
`t` in the image of the basis vector `s`.  On the tensor product of the modules of `m` strands the
basis vectors are the states `s : Fin m → Fin r`, the state `s` being `v_(s 0) ⊗ ⋯ ⊗ v_(s (m-1))`.
The letters of a braid word act from the last one to the first one, and the colours are those of the
lower ends, on which the last letter acts.

## Main definitions

* `Published3.ADO.rMatrix`: the R-matrix on two coloured strands.
* `Published3.ADO.letterMatrix`, `Published3.ADO.braidMatrix`: the action of a letter and of a word.
* `Published3.ADO.openTrace`: the endomorphism of the open strand.
* `Published3.ADO.invariant`: the invariant of a closed braid.
-/

noncomputable section

namespace Published3.ADO

open QuantumGroup QuantumGroup.UnrolledSl2

/-- The R-matrix on two strands with the colours `α` and `β`: the matrix of the braiding
`V_α ⊗ V_β → V_β ⊗ V_α`, which is the R-matrix of the unrolled quantum group followed by the flip,
in the bases `v_i ⊗ v_j`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the colours are any complex numbers and `r` any natural number; the source has `r ≥ 2` and colours outside `ℤ ∖ r ℤ`. -/
def rMatrix (r : ℕ) (α β : ℂ) : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
  LinearMap.toMatrix ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
    ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
    ((TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).toLinearMap ∘ₗ
      WeightModuleB.rMatrix (typicalModule r α) (typicalModule r β))

variable {n : ℕ}

/-- The action of a letter of a braid word on `n + 1` strands whose lower ends have the colours `α`.
The generator `(i, true)` acts on the factors `i` and `i + 1` by the R-matrix of their colours, and
its inverse `(i, false)` by the inverse of the R-matrix of the two colours in the other order; on
the other factors both are the identity.

See more: murakami-murakami-colored-jones-volume p.3
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: strands are numbered from `0`; the strands of the first source all carry the same space. -/
def letterMatrix (r : ℕ) (α : Fin (n + 1) → ℂ) (x : Fin n × Bool) :
    Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ :=
  _root_.YangBaxter.letterMatrix (rMatrix r (α x.1.castSucc) (α x.1.succ))
    (rMatrix r (α x.1.succ) (α x.1.castSucc))⁻¹ (n + 1) x

/-- The colours of the upper ends of a braid word whose lower ends have the colours `α`: every
letter exchanges the colours of two neighbouring strands. -/
def topColours (α : Fin (n + 1) → ℂ) : List (Fin n × Bool) → Fin (n + 1) → ℂ
  | [] => α
  | x :: w => topColours α w ∘ Equiv.swap x.1.castSucc x.1.succ

/-- The action of a braid word on `n + 1` strands whose lower ends have the colours `α`: the
product, in the order of the word, of the matrices of its letters, each for the colours that the
strands have below it.

See more: murakami-murakami-colored-jones-volume p.3
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the last letter of the word acts first; the strands of the first source all carry the same space. -/
def braidMatrix (r : ℕ) (α : Fin (n + 1) → ℂ) :
    List (Fin n × Bool) → Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ
  | [] => 1
  | x :: w => letterMatrix r (topColours α w) x * braidMatrix r α w

/-- The endomorphism of the module of the first strand that is left of a braid word when all other
strands are closed: the operator trace over their factors, weighted by the action of the pivotal
element `K ^ (1 - r)`.

See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: the value is the one of the source when the upper ends of the word have the colours `α` again. -/
def openTrace (r : ℕ) (α : Fin (n + 1) → ℂ) (w : List (Fin n × Bool)) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => YangBaxter.closeStrands
    (fun t : Fin n => LinearMap.toMatrix' ((typicalModule r (α t.succ)).obj.ρ (Kinv ^ (r - 1))))
    ((braidMatrix r α w).submatrix (· ∘ Fin.cast (Nat.add_comm n 1))
      (· ∘ Fin.cast (Nat.add_comm n 1)))
    (fun _ : Fin 1 => i) fun _ => j

/-- The invariant of Akutsu, Deguchi and Ohtsuki of the closure of a coloured braid word, as an
invariant of framed links: the modified dimension of the module of the first strand times the scalar
by which the braid word with all other strands closed acts on it, read off on the highest weight
vector `v_0`.

See more: costantino-geer-patureau-surgery-non-semisimple p.23
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the framing is that of the plane of the closed braid; the value is the one of the sources when `r ≥ 2`, the upper ends of the word have the colours `α` again, and no colour is in `ℤ ∖ r ℤ`. -/
def invariant (r : ℕ) [NeZero r] (α : Fin (n + 1) → ℂ) (w : List (Fin n × Bool)) : ℂ :=
  CGP.modifiedDim r (α 0) * openTrace r α w 0 0

end Published3.ADO
