/-
The Drinfeld–Jimbo quantum group of a Cartan datum at a unit `q`, by generators and relations.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The quantum group `U_q(g)` at a unit `q`

For a commutative ring `k`, an integer matrix `A = (a_ij)` indexed by `I`, integers `d_i` and a
unit `q` of `k`, the algebra `QuantumGroup.UqAt A d q` is the `k`-algebra on generators
`E_i, F_i, K_i, K_i⁻¹` (`i ∈ I`) with the Drinfeld–Jimbo relations, where `q_i = q ^ d_i`.

## Main definitions

* `QuantumGroup.Gen`: the letters `E_i, F_i, K_i, K_i⁻¹`.
* `QuantumGroup.serreSum`: the left side of a quantum Serre relation.
* `QuantumGroup.UqAt.Rel`: the defining relations, as a relation on the free algebra.
* `QuantumGroup.UqAt`: the quotient algebra, with `QuantumGroup.UqAt.gen` the classes of the
  letters and `QuantumGroup.UqAt.of` the quotient map.
* `QuantumGroup.Uqsl2`: the case of the Cartan matrix `(2)` of `sl₂`, with its quotient map
  `QuantumGroup.Uqsl2.of`.

The relations in the quotient, the universal property, matrix representations of `U_q(sl₂)` and
`U_q(sp₄)` and the values of the Serre sum are proved in
`Canon.RepresentationTheory.QuantumGroup.Forms.UqAt.Sanity`.
-/

noncomputable section
open FreeAlgebra
universe u

namespace QuantumGroup

/-- The letters that generate the quantum group of a Cartan datum with index set `I`: for each
`i : I` the four letters `E i`, `F i`, `K i` and `Kinv i`, the last standing for `K_i⁻¹`.

Of the source's presentation this is the list of generators `E_i, F_i, K_i^{±1}` (`i ∈ I`) and
nothing more: the relations are `UqAt.Rel`, the algebra `U_q(g)` is their quotient `UqAt`, with
`UqAt.gen` the class of a letter, and the forms over `k(v)` and `k[v, v⁻¹]` with their
specialisations are built on these letters in `Canon.RepresentationTheory.QuantumGroup.Forms`
(`Uvrat`, `deConciniKacForm`, `lusztigForm`, `specialize`).

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119 -/
inductive Gen (I : Type) | E (i : I) | F (i : I) | K (i : I) | Kinv (i : I)

/-- The left side of the quantum Serre relation for a Cartan entry `a` and a unit `v`: with
`n = 1 - a` it is `∑_{r = 0}^{n} (-1)^r [n choose r]_v x^{n - r} y x^r`, where `[n choose r]_v`
is the balanced (symmetric in `v`, `v⁻¹`) Gaussian binomial coefficient. The number of terms
is `(1 - a).toNat + 1`, so for an entry `a ≥ 1`, which no Cartan matrix has off the diagonal,
the sum is the single term `y`.

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119
Convention: the source's Serre relations have an off-diagonal Cartan entry `a ≤ 0`, where `n = 1 - a` is positive; outside that range, for an entry `a ≥ 1`, the number of factors `x` is `(1 - a).toNat = 0` and the value is the single term `y`. -/
def serreSum {k R : Type*} [CommRing k] [Ring R] [Algebra k R] (v : kˣ) (a : ℤ) (x y : R) : R :=
  ∑ r ∈ Finset.range ((1 - a).toNat + 1),
    ((-1) ^ r * balancedBinomial v ((1 - a).toNat : ℤ) r : k) •
      (x ^ ((1 - a).toNat - r) * y * x ^ r)

/-- The defining relations of the quantum group `U_q(g)`, as a relation on the free algebra on
the letters `E_i, F_i, K_i, K_i⁻¹`, for a matrix `A = (a_ij)`, integers `d_i` and a unit `q`,
with `q_i = q ^ d_i`: `K_i K_i⁻¹ = K_i⁻¹ K_i = 1`; `K_i K_j = K_j K_i`;
`K_i E_j = q_i^{a_ij} E_j K_i`; `K_i F_j = q_i^{-a_ij} F_j K_i`;
`(q_i - q_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`; `E_i F_j = F_j E_i` for `i ≠ j`; and the
quantum Serre relations `serreSum q_i a_ij E_i E_j = 0`, `serreSum q_i a_ij F_i F_j = 0` for
`i ≠ j`. The relation between `E_i` and `F_i` has its denominator cleared; for `q_i - q_i⁻¹`
invertible it is the relation `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`. The matrix
`A` may be any integer matrix and the `d_i` any natural numbers.

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119 -/
inductive UqAt.Rel {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ) :
    FreeAlgebra k (Gen I) → FreeAlgebra k (Gen I) → Prop
  | K_Kinv (i : I) : UqAt.Rel A d q (ι k (Gen.K i) * ι k (Gen.Kinv i)) 1
  | Kinv_K (i : I) : UqAt.Rel A d q (ι k (Gen.Kinv i) * ι k (Gen.K i)) 1
  | K_K (i j : I) : UqAt.Rel A d q (ι k (Gen.K i) * ι k (Gen.K j)) (ι k (Gen.K j) * ι k (Gen.K i))
  | K_E (i j : I) : UqAt.Rel A d q (ι k (Gen.K i) * ι k (Gen.E j))
      ((((q ^ d i) ^ A i j : kˣ) : k) • (ι k (Gen.E j) * ι k (Gen.K i)))
  | K_F (i j : I) : UqAt.Rel A d q (ι k (Gen.K i) * ι k (Gen.F j))
      ((((q ^ d i) ^ (-A i j) : kˣ) : k) • (ι k (Gen.F j) * ι k (Gen.K i)))
  | E_F (i : I) : UqAt.Rel A d q (((q ^ d i : kˣ) - ((q ^ d i)⁻¹ : kˣ) : k) •
      (ι k (Gen.E i) * ι k (Gen.F i) - ι k (Gen.F i) * ι k (Gen.E i)))
      (ι k (Gen.K i) - ι k (Gen.Kinv i))
  | E_F_ne (i j : I) (h : i ≠ j) :
      UqAt.Rel A d q (ι k (Gen.E i) * ι k (Gen.F j)) (ι k (Gen.F j) * ι k (Gen.E i))
  | serre_E (i j : I) (h : i ≠ j) :
      UqAt.Rel A d q (serreSum (q ^ d i) (A i j) (ι k (Gen.E i)) (ι k (Gen.E j))) 0
  | serre_F (i j : I) (h : i ≠ j) :
      UqAt.Rel A d q (serreSum (q ^ d i) (A i j) (ι k (Gen.F i)) (ι k (Gen.F j))) 0

/-- The quantum group `U_q(g)` of the datum `(A, d)` at the unit `q`: the `k`-algebra generated
by `E_i, F_i, K_i, K_i⁻¹` subject to the relations `UqAt.Rel A d q`, that is the quotient of the
free algebra on the letters by these relations.

The source takes a field `k`, the Cartan matrix `A` of a symmetrisable Kac–Moody algebra with
its symmetrising integers `d_i > 0`, and `q` with `q_i = q ^ d_i ≠ ±1`. Here `k` is any
commutative ring, `A` any integer matrix, the `d_i` any natural numbers and `q` any unit; where
`q_i = q_i⁻¹` the relation between `E_i` and `F_i` only says `K_i = K_i⁻¹`.

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119 -/
abbrev UqAt {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ) :
    Type u :=
  RingQuot (UqAt.Rel A d q)

/-- The class in `U_q(g)` of a letter `E_i`, `F_i`, `K_i` or `K_i⁻¹`. -/
def UqAt.gen {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
    (g : Gen I) : UqAt A d q :=
  RingQuot.mkAlgHom k (UqAt.Rel A d q) (ι k g)

/-- The class in `U_q(g)` of an element of the free algebra on the letters: the quotient map,
as a function. -/
def UqAt.of {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
    (x : FreeAlgebra k (Gen I)) : UqAt A d q :=
  RingQuot.mkAlgHom k _ x

/-- The quantum group `U_q(sl₂)` at a unit `q`: the case of `UqAt` with a single index, Cartan
matrix `(2)` and `d = 1`, so with generators `E, F, K, K⁻¹` and relations `K K⁻¹ = K⁻¹ K = 1`,
`K E = q² E K`, `K F = q⁻² F K` and `(q - q⁻¹) (E F - F E) = K - K⁻¹`.

The source takes a field `k` and `q ≠ ±1`, where the last relation is
`E F - F E = (K - K⁻¹) / (q - q⁻¹)`. Here `k` is any commutative ring and `q` any unit; for
`q = ±1` the last relation only says `K = K⁻¹`.

See more: egno-tensor-categories p.118 -/
abbrev Uqsl2 {k : Type u} [CommRing k] (q : kˣ) : Type u :=
  UqAt (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q

/-- The class in `U_q(sl₂)` of an element of the free algebra on the letters `E, F, K, K⁻¹`. -/
def Uqsl2.of {k : Type u} [CommRing k] (q : kˣ) (x : FreeAlgebra k (Gen Unit)) : Uqsl2 q :=
  UqAt.of _ _ q x

end QuantumGroup
