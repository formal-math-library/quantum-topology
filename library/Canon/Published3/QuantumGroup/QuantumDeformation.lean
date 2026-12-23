/-
Quantum deformations of the representations of a Lie algebra.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Quantum deformations of representations

At the parameter `1` the weight representations of a quantum group are the representations of its
Lie algebra `𝔤`.  A representation of `𝔤` may be the value at `p = 1` of a family of representations
of the quantum groups, one for each parameter `p`.

## Main definitions

* `Published3.QuantumGroup.WeightRep.IsSpecialization φ L M`: the weight representation `M` arises
  from `L` by the change of scalars along the ring homomorphism `φ`.
* `Published3.QuantumGroup.IsQuantumDeformation M V`: the representation `M` of the quantum group at
  `q` is a quantum deformation of the representation `V` of `𝔤`.
-/

universe u

namespace Published3.QuantumGroup

open _root_.QuantumGroup LaurentPolynomial

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j}

/-- The weight representation `M` over `k` is the **specialisation** of the weight representation
`L` over `A` along a surjective ring homomorphism `φ : A → k`: the quotient of `L` by the
combinations of the vectors `a • v` with `φ a = 0`.  That is, `φ` sends the parameter `p` of `L` to
the parameter `q` of `M`, and there is a surjective `φ`-semilinear map from `L` to `M` which has
this kernel, commutes with the operators `E_i` and `F_i`, and sends each weight space into the
weight space of the same weight.

See more: standard notion (Lusztig, Quantum deformations of certain simple modules over enveloping algebras) -/
def WeightRep.IsSpecialization {A k : Type u} [CommRing A] [CommRing k] {p : Aˣ} {q : kˣ}
    (φ : A →+* k) [RingHomSurjective φ] (L : WeightRep D A p) (M : WeightRep D k q) : Prop :=
  φ p = q ∧ ∃ π : L.V →ₛₗ[φ] M.V, Function.Surjective π ∧
    (∀ v, π v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule A L.V)) ∧
    (∀ i v, π (L.E i v) = M.E i (π v)) ∧ (∀ i v, π (L.F i v) = M.F i (π v)) ∧
    ∀ x, ∀ v ∈ L.weight x, π v ∈ M.weight x

/-- The value of Laurent polynomials at a unit is a surjective ring homomorphism. -/
instance {k : Type u} [CommRing k] (q : kˣ) : RingHomSurjective (eval₂ (RingHom.id k) q) :=
  ⟨fun a => ⟨LaurentPolynomial.C a, eval₂_C _ _ a⟩⟩

/-- The representation `M` of the quantum group at `q` is a **quantum deformation** of the
representation `V` of its Lie algebra: both are specialisations of one representation `L` over the
Laurent polynomials in the parameter `p`, at `p = q` and at `p = 1`.  The weight spaces of `L` are
free modules over the Laurent polynomials.

See more: standard notion (Lusztig, Quantum deformations of certain simple modules over enveloping algebras)
Convention: a representation of the Lie algebra is a weight representation at the parameter `1`; `q` may be any unit, while the source takes an indeterminate. -/
def IsQuantumDeformation {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q)
    (V : WeightRep D k 1) : Prop :=
  ∃ L : WeightRep D k[T;T⁻¹] (isUnit_T 1).unit, (∀ x, Module.Free k[T;T⁻¹] (L.weight x)) ∧
    L.IsSpecialization (eval₂ (RingHom.id k) q) M ∧ L.IsSpecialization (eval₂ (RingHom.id k) 1) V

end Published3.QuantumGroup
