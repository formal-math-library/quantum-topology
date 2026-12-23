import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Deformations of modules of a simple Lie algebra

A finite-dimensional module of a simple Lie algebra deforms to a module of the quantum group: both
are members of one family of modules, over a ring in which the parameter varies, at the parameter
`q` and at the parameter `1`.

## Main definitions

* `Canon.WeightRepresentation.IsFibre`: a family read through a change of scalars.
* `Canon.WeightRepresentation.IsQuantumDeformation`: a deformation of a module.
-/

noncomputable section

namespace Canon.WeightRepresentation

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V]

variable (V) in
/-- The vectors of weight `μ` in a module of the Lie algebra of `D`: `h_i` acts by `μ i`. -/
def lieWeightSpace (μ : I → ℤ) : Submodule ℂ V :=
  ⨅ i, Module.End.eigenspace (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V
    (D.lieH ℂ i)) (μ i : ℂ)

/-- The fibre of `F` along the change of scalars `ε` is the module `M` with the operators `e i`,
`f i` and the weight spaces `N`: some basis of `M` consists of vectors of the weights `wt` of the
basis `b` of `F`, and in it `e i`, `f i` have the matrices of `E i`, `F i` in `b` sent through
`ε`. -/
def IsFibre {A S M : Type*} [CommRing A] [CommRing S] [AddCommGroup M] [Module S M] {p : Aˣ}
    {n : ℕ} (F : WeightRepresentation D.weightLattice p) (b : Module.Basis (Fin n) A F.space)
    (wt : Fin n → I → ℤ) (ε : A →+* S) (e f : I → Module.End S M)
    (N : (I → ℤ) → Submodule S M) : Prop :=
  ∃ b' : Module.Basis (Fin n) S M, ∀ j, b' j ∈ N (wt j) ∧ ∀ i,
    e i (b' j) = ∑ l, ε (b.repr (F.E i (b j)) l) • b' l ∧
    f i (b' j) = ∑ l, ε (b.repr (F.F i (b j)) l) • b' l

variable (V) in
/-- `W` is a quantum deformation of the module `V` of the semisimple Lie algebra of the datum `D`
of finite type, at a parameter `q` that is no root of unity: `W` and `V` are fibres of one family.
That is, some weight representation over a domain `A` at a parameter `p`, with a basis of weight
vectors, becomes `W` under a ring map that sends `p` to `q`, and becomes `V` under a ring map to
`ℂ` that sends `p` to `1`, the operators `E i`, `F i` becoming those of `e_i`, `f_i`.


-/
def IsQuantumDeformation {S : Type*} [CommRing S] [IsDomain S] {q : Sˣ}
    (W : WeightRepresentation D.weightLattice q) : Prop :=
  D.IsFiniteType ∧ (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) ∧
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (p : Aˣ)
    (F : WeightRepresentation D.weightLattice p) (n : ℕ) (b : Module.Basis (Fin n) A F.space)
    (wt : Fin n → I → ℤ),
    (∀ j, b j ∈ F.weightSpace (wt j)) ∧
    (∃ ε : A →+* ℂ, ε p = 1 ∧
      F.IsFibre b wt ε (fun i => LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (D.lieE ℂ i))
        (fun i => LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (D.lieF ℂ i))
        (lieWeightSpace (D := D) V)) ∧
    ∃ ε : A →+* S, ε p = q ∧ F.IsFibre b wt ε W.E W.F W.weightSpace

end Canon.WeightRepresentation

end
