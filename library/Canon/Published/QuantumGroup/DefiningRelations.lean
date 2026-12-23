import Canon.QuantumGroup.Basic

/-!
# The defining relations of a quantum group, for elements of an algebra

The quantum group `U_q(𝔤)` is given by generators `E i`, `F i`, `K μ` and the Drinfeld–Jimbo
relations. The same relations make sense for elements `e i`, `f i`, `t μ` of any algebra over the
ground field, such as the matrices of a representation.

## Main definitions

* `Published.QuantumGroup.SatisfiesRelations`: the Drinfeld–Jimbo relations for elements of an
  algebra.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {k : Type*} [Field k] {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {B : Type*} [Ring B] [Algebra k B]

/-- The elements `e i`, `f i`, for `i : I`, and `t μ`, for `μ : Λ`, of a `k`-algebra satisfy the
defining relations of the quantum group `U_q(𝔤)`, with `e i`, `f i` and `t μ` in the places of
`E i`, `F i` and `K μ`.

See more: khovanov-lauda-iii p.7
See more: egno-tensor-categories p.120
Convention: the inverse of `q_i - q_i⁻¹` is `0` where `q_i ^ 2 = 1`, a case that the sources exclude; the Serre relations are cleared of quantum factorials; both as in `QuantumGroup.Uq`. -/
structure SatisfiesRelations (q : kˣ) (R : LatticeDatum C Λ) (e f : I → B) (t : Λ → B) : Prop where
  /-- `t 0` is the unit. -/
  torus_zero : t 0 = 1
  /-- `t` is multiplicative. -/
  torus_add (μ ν : Λ) : t μ * t ν = t (μ + ν)
  /-- `e i` has the weight of the simple root `i`. -/
  torus_mul_e (μ : Λ) (i : I) : t μ * e i = ((q ^ R.pairing i μ : kˣ) : k) • (e i * t μ)
  /-- `f i` has the opposite weight. -/
  torus_mul_f (μ : Λ) (i : I) : t μ * f i = ((q ^ (-R.pairing i μ) : kˣ) : k) • (f i * t μ)
  /-- The commutator of `e i` and `f i`. -/
  commutator (i : I) : e i * f i - f i * e i =
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ • (t (R.root i) - t (-R.root i))
  /-- `e i` and `f j` commute for different `i` and `j`. -/
  commute (i j : I) (h : i ≠ j) : e i * f j = f j * e i
  /-- The quantum Serre relations between the `e i`. -/
  serre_e (i j : I) (h : i ≠ j) : qSerre k (q ^ C.d i) (C.serreExp i j) (e i) (e j) = 0
  /-- The quantum Serre relations between the `f i`. -/
  serre_f (i j : I) (h : i ≠ j) : qSerre k (q ^ C.d i) (C.serreExp i j) (f i) (f j) = 0

end Published.QuantumGroup
