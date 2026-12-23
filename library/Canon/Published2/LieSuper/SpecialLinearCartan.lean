/-
The simple coroots and the Cartan matrix of a special linear Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.SuperMatrix
import Canon.LieSuper.SuperCenter

/-!
# The Cartan matrix of a special linear Lie superalgebra

Let `V` be a super vector space with a homogeneous basis, whose vectors have the degrees `ε`. An
ordering `σ` of the basis gives the Lie superalgebra `sl(V)` the simple root vectors
`e i = E (σ i) (σ (i + 1))` and `f i = E (σ (i + 1)) (σ i)`. The simple coroots are the
supercommutators `h i = [e i, f i]`, and the Cartan matrix holds the eigenvalues of the coroots on
the root vectors. In the super case different orderings can give different Cartan matrices.

## Main definitions

* `Published2.LieSuper.slCoroot ε σ i`: the simple coroot `h i`.
* `Published2.LieSuper.slCartanMatrix ε σ`: the Cartan matrix.
-/

namespace Published2.LieSuper

open Matrix

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I] {n : ℕ}

/-- The **simple coroot** `h i` of the Lie superalgebra `sl(V)`, for the ordering `σ` of a
homogeneous basis of `V` whose vectors have the degrees `ε`: the supercommutator of the two matrix
units `E (σ i) (σ (i + 1))` and `E (σ (i + 1)) (σ i)`. It is a diagonal matrix.

See more: standard notion (Kac, Lie superalgebras, Adv. Math. 26, 1977) -/
noncomputable def slCoroot (ε : I → ZMod 2) (σ : Fin (n + 1) ≃ I) (i : Fin n) : Matrix I I K :=
  _root_.LieSuper.superCommutator (parityPart (R := K) ε)
    (single (σ i.castSucc) (σ i.succ) 1) (single (σ i.succ) (σ i.castSucc) 1)

/-- The **Cartan matrix** of the Lie superalgebra `sl(V)` for the ordering `σ` of a homogeneous
basis of `V` whose vectors have the degrees `ε`. Its entry at `i` and `j` is the value of the `j`-th
simple root on the `i`-th simple coroot, the difference of the diagonal entries of `h i` at `σ j`
and `σ (j + 1)`.

See more: standard notion (Kac, Lie superalgebras, Adv. Math. 26, 1977) -/
noncomputable def slCartanMatrix (K : Type*) [CommRing K] (ε : I → ZMod 2) (σ : Fin (n + 1) ≃ I) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (slCoroot ε σ i : Matrix I I K) (σ j.castSucc) (σ j.castSucc) -
    (slCoroot ε σ i : Matrix I I K) (σ j.succ) (σ j.succ)

end Published2.LieSuper
