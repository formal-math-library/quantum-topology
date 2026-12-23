/-
The data of the T-system: iterated tensor products and the factors of the module `S`.
-/
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# The T-system of a quantum affine algebra

## Main definitions

* `QuantumAffine.IsTensorProductList l T`: `T` is the tensor product of the modules in the list
  `l`, bracketed from the right and ending with the trivial module.
* `QuantumAffine.tSystemFactors C q i k a S`: `S` is the module `S^{(i)}_{k,a}`, the tensor product
  of its Kirillov–Reshetikhin factors at all the nodes next to `i`.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- `T` is the tensor product `V_1 ⊗ (V_2 ⊗ ⋯ ⊗ (V_n ⊗ 1))` of the modules of a list, for the
Drinfeld–Jimbo coproduct; for the empty list it is the trivial module.  Its class is the product
of the classes in the Grothendieck ring.

See more: hernandez-kirillov-reshetikhin-conjecture p.11
Convention: the trivial factor at the end, a unit for the tensor product, makes the empty product the trivial module. -/
def IsTensorProductList : List (TypeOneModule C q) → TypeOneModule C q → Prop
  | [], T => IsTrivialModule C q T
  | V :: l, T => ∃ U, IsTensorProductList l U ∧ IsTensorProduct C q V U T

/-- The parameters at the node `j` of the factors of `S^{(i)}_{k,a}`, each a length `m` and a
point `b`.  With `C_{ji} = -1` they are `(k, a q_i)` for `d_j = d_i`, `(⌈k/2⌉, a q_i)`,
`(⌊k/2⌋, a q_i³)` for `d_j = 2 d_i`, and `(⌈k/3⌉, a q_i)`, `(⌊(k+1)/3⌋, a q_i³)`,
`(⌊k/3⌋, a q_i⁵)` for `d_j = 3 d_i`; with `C_{ji} = -s`, `s ≥ 2`, there is `(s k, a q_j)` alone. -/
noncomputable def tSystemParameters (i j : I) (k : ℕ) (a : ℂˣ) : List (ℕ × ℂˣ) :=
  if C.cartan j i = -1 then
    if C.d j = 3 * C.d i then
      [((k + 2) / 3, a * qPow C q i), ((k + 1) / 3, a * qPow C q i ^ 3),
        (k / 3, a * qPow C q i ^ 5)]
    else if C.d j = 2 * C.d i then
      [((k + 1) / 2, a * qPow C q i), (k / 2, a * qPow C q i ^ 3)]
    else [(k, a * qPow C q i)]
  else [((-C.cartan j i).toNat * k, a * qPow C q j)]

/-- `S` is the module `S^{(i)}_{k,a}` of the T-system: for some list `L` of all the `j ≠ i` with
`C_{ji} ≠ 0`, each once, it is the tensor product over `j` in `L` of Kirillov–Reshetikhin modules
`W^{(j)}_{m,b}`, one for each `(m, b)` of `tSystemParameters C q i j k a`.  It is the trivial
module when there is no such `j`.

See more: hernandez-kirillov-reshetikhin-conjecture p.11
Convention: the factors may be taken in the order of any such list; for adjacent nodes of a simple Lie algebra the cases of the parameters are all; otherwise `C_{ji} = -1` with `d_j` neither `2 d_i` nor `3 d_i` uses the formula of `d_j = d_i`, any other `C_{ji}` the last, with `s = -C_{ji}` cut off at 0. -/
def tSystemFactors (i : I) (k : ℕ) (a : ℂˣ) (S : TypeOneModule C q) : Prop :=
  ∃ (L : List I) (W : I → ℕ → ℂˣ → TypeOneModule C q),
    L.Nodup ∧ (∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0) ∧
      (∀ j ∈ L, ∀ p ∈ tSystemParameters C q i j k a,
        IsKirillovReshetikhin C q (W j p.1 p.2) j p.1 p.2) ∧
      IsTensorProductList C q
        (L.flatMap fun j => (tSystemParameters C q i j k a).map fun p => W j p.1 p.2) S

end QuantumAffine

end QuantumGroup
