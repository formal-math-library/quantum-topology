/-
The mixed integral form of the `h`-adic quantum group, and tensor powers of integral forms.
-/
import Canon.Hadic.Core
import Canon.Published3.QuantumGroup.DeConciniProcesi
import Canon.Published3.QuantumGroup.LusztigEvenForm
import Mathlib.Algebra.Algebra.Operations

/-!
# The mixed integral form

Between the integral form `V_ℤ` of De Concini and Procesi and the larger form `U_ℤ` of Lusztig lies
a third integral form of the quantum group over the ring `A = ℤ[v, v⁻¹]`: its negative part is that
of `U_ℤ`, and its Cartan part and its positive part are those of `V_ℤ`.  Habiro and Lê use it to
compare their invariant of integral homology spheres with the Witten–Reshetikhin–Turaev invariants.

## Main definitions

* `Published3.UhB.mixedForm k C t hC ht`: the mixed integral form.
* `Published3.UhB.tensorPower k C t M n`: the tensor power of an integral form `M`.
-/

noncomputable section

namespace Published3.UhB

open PowerSeries _root_.QuantumGroup

/-- **The mixed integral form** `U_ℤ^{ev,-} V_ℤ^0 V_ℤ^+` of the `h`-adic quantum group: the
submodule over the ring `A = ℤ[v, v⁻¹]` spanned by the products of an element of the even negative
part of Lusztig's form, an element `K_γ` for `γ` in the root lattice, and an element of the positive
part of the form of De Concini and Procesi.

See more: habiro-le-unified-simple-lie p.95
Convention: the source has `k = ℂ` and `t = 1/2`. -/
def mixedForm {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
    (C : CartanDatum I) (t : k⟦X⟧) (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    Submodule (UhB.integerRing k t) (UhB k C t) :=
  Subalgebra.toSubmodule (LusztigForm.evenNegativePart k C t) *
    Submodule.span _ (Set.range fun γ : I →₀ ℤ => (UhB.rootK k C t γ : UhB k C t)) *
    Subalgebra.toSubmodule (DeConciniProcesi.positivePart k C t hC ht)

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- **The tensor power** `M^{⊗ n}` of an integral form `M` of the `h`-adic quantum group: the
submodule of the completed tensor power over the ring `A = ℤ[v, v⁻¹]` spanned by the pure tensors of
elements of `M`.

See more: habiro-le-unified-simple-lie p.96
Convention: the source has the tensor power over `A`, inside the tensor power of the quantum group over the rational functions in `v`; here it is taken inside the completed tensor power, and it is not completed. -/
def tensorPower (M : Submodule (UhB.integerRing k t) (UhB k C t)) (n : ℕ) :
    Submodule (UhB.integerRing k t) (Hadic.completedPower k (UhB k C t) n) :=
  Submodule.span _ (Set.range fun x : Fin n → M =>
    Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : UhB k C t)))

end Published3.UhB

end
