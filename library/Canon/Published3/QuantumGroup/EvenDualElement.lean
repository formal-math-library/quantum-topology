/-
The basis of the even part of the simply connected quantum group that is dual to the elements
`e^ev(n)`.
-/
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Canon.QuantumGroup.CartanQEv
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.PBWCartan
import Canon.QuantumGroup.SimplyConnectedQuantumGroup

/-!
# The elements `ĕ^ev(n)`

Habiro and Lê give the even part of the integral form of the simply connected quantum group `Ŭ_q` a
basis of elements `ĕ^ev(n) = F^(n₃) K_(n₃) Q̆^ev(n₂) E^(n₁)`. It is orthogonal to the basis of the
elements `e^ev(n) = F^(n₁) K_(n₁) Q^ev(n₂) E^(n₃)` of the even part of the quantum group `U_q` with
respect to the quantum Killing form. Here `Q̆^ev(n)` is the Laurent polynomial `Q^ev(n)` with the
generators `K̆_j`, which belong to the fundamental weights, in place of the `K_j`.

## Main definitions

* `Published3.EvenDual.cartanQEv k C n`: the element `Q̆^ev(n)`.
* `Published3.EvenDual.basisElement k C w n`: the element `ĕ^ev(n)`.
-/

noncomputable section

namespace Published3.EvenDual

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] (C : CartanDatum I)

/-- The element `Q̆^ev(n)` of the simply connected quantum group `Ŭ_q` over `k(v)`: the Laurent
polynomial `Q^ev(n)` in the Cartan generators `K_j` of the simple roots, in which each `K_j` is
replaced by the generator `K̆_j` of the `j`-th fundamental weight.

See more: habiro-le-unified-simple-lie p.59
Convention: every field `k` and every Cartan datum are allowed; the source has `k = ℂ` and a simple Lie algebra. -/
def cartanQEv (n : I → ℕ) :
    C.simplyConnectedQuantumGroup (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) :=
  AddMonoidAlgebra.lift (RatFunc k) _ (I → ℤ)
    { toFun := fun μ => Uq.K (RatFunc k) _ C.weightDatum μ.toAdd
      map_one' := Uq.K_zero
      map_mul' := fun μ ν => (Uq.K_mul_K μ.toAdd ν.toAdd).symm }
    (HabiroLe.cartanQEv k C.d n)

/-- The element `ĕ^ev(n) = F^(n₃) K_(n₃) Q̆^ev(n₂) E^(n₁)` of the simply connected quantum group
`Ŭ_q` over `k(v)`, attached to a word `w` in the simple reflections and to a triple
`n = (n₁, n₂, n₃)`: the ordered monomial `F^(n₃)` in the divided powers of the root vectors `F_γ` of
the word, the product `K_(n₃)` of the powers of the `K_γ` with the same exponents, the element
`Q̆^ev(n₂)` of the Cartan part, and the ordered monomial `E^(n₁)` in the divided powers of the root
vectors `E_γ`. The factors other than `Q̆^ev(n₂)` are images of elements of `U_q`.

See more: habiro-le-unified-simple-lie p.60
Convention: every field `k`, Cartan datum and word are allowed; the source has `k = ℂ`, a simple Lie algebra and a longest reduced word. -/
def basisElement (w : List I) (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    C.simplyConnectedQuantumGroup (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) :=
  Uq.ofRootLattice _ C.weightDatum
      (Uq.negDividedMonomial (RatFunc k) _ C w n.2.2 *
        Uq.pbwCartan (RatFunc k) _ C w n.2.2) *
    cartanQEv k C n.2.1 *
    Uq.ofRootLattice _ C.weightDatum (Uq.posDividedMonomial (RatFunc k) _ C w n.1)

end Published3.EvenDual

end
