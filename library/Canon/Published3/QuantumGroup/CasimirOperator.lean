/-
The Casimir operator of a representation of a reductive Lie algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraFinite
import Canon.Lie.Casimir
import Canon.Published3.QuantumGroup.WeightRepLieAction
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Casimir operator of a weight representation

At the parameter `1` the weight representations of a quantum group are representations of its Lie
algebra `𝔤`.  A nondegenerate invariant symmetric form on `𝔤` has a Casimir tensor
`t = ∑ x_a ⊗ x^a`, the sum over a basis and its dual basis, and a quadratic Casimir element
`Ω = ∑ x_a x^a`, which commutes with `𝔤`.

## Main definitions

* `Published3.QuantumGroup.casimirValue C α B μ`: the number `(μ, μ + 2ρ)` by which `Ω` acts on a
  highest weight vector of weight `μ`.
* `Published3.QuantumGroup.IsCasimirOperator κ M T`: `T` is the action of `Ω` on `M`.
-/

universe u

namespace Published3.QuantumGroup

open _root_.QuantumGroup TensorProduct

section

variable {I : Type*} [Fintype I] {X : Type*} [AddCommGroup X] {k : Type u} [CommRing k]

/-- The number **`(μ, μ + 2ρ)`** of a weight `μ`: the eigenvalue of the quadratic Casimir element on
the highest weight vectors of weight `μ`.  Here `B` is the form `(·, ·)` on the weights that the
invariant form of the Lie algebra induces, `α i` are the simple roots and `2ρ` is the sum of the
positive roots.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Lemma 26.6; Kirillov,
Introduction to Lie Groups and Lie Algebras)
Convention: the Lie algebra is of finite type, with the Cartan datum `C`; the form has values in any commutative ring. -/
noncomputable def casimirValue (C : CartanDatum I) (α : I → X) (B : X →+ X →+ k) (μ : X) : k :=
  B μ (μ + C.twoRho.sum fun i n => n • α i)

end

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k] {S : Type u} [CommRing S]

/-- The operator `T` is the action of the **quadratic Casimir element** `Ω` on the representation
`M` of the Lie algebra `𝔤` of `G`.  The element `Ω = ∑ x_a x^a` belongs to a nondegenerate invariant
symmetric form `κ` on `𝔤`; the sum is over a basis `x_a` of `𝔤` and its dual basis `x^a` with
respect to `κ`.  So `T` is the sum of the products of the operators of `x_a` and of `x^a` on `M`:
the value of the multiplication of operators at the image of the Casimir tensor `∑ x_a ⊗ x^a`.

See more: kirillov-jr-lie-groups-lie-algebras p.79
See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, §18.3; Lemma 26.6; Kirillov,
Introduction to Lie Groups and Lie Algebras; Isaev, Lectures on quantum groups and Yang-Baxter
equations, arXiv:2206.08902)
Convention: `𝔤` is the Lie algebra of a connected reductive group over a field `k` of characteristic zero, and a representation of `𝔤` is a weight representation at the parameter `1`, over any commutative `k`-algebra. -/
structure IsCasimirOperator [Algebra k S] (κ : LinearMap.BilinForm k (G.lieAlgebra k))
    (M : WeightRep G.coroot_root S 1) (T : Module.End S M.V) : Prop where
  /-- The form is symmetric. -/
  isSymm : κ.IsSymm
  /-- The form is nondegenerate. -/
  nondegenerate : κ.Nondegenerate
  /-- The form is invariant: `κ([x, y], z) = -κ(y, [x, z])`. -/
  lieInvariant : κ.lieInvariant (G.lieAlgebra k)
  /-- The operator is the action of the sum of the products of dual bases. -/
  eq_casimir : T = LinearMap.mul' S (Module.End S M.V)
    (TensorProduct.map (M.lieAction k) (M.lieAction k) (LieAlgebra.casimirTensor κ))

end Published3.QuantumGroup
