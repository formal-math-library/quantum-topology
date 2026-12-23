/-
Orders of the positive roots adapted to the Euler form.
-/
import Canon.Published.RootSystem.EulerForm
import Canon.RootSystem.Basic

/-!
# Adapted orders of the positive roots

Let the simple roots of a Cartan datum of finite type be linearly ordered.  This orients the Dynkin
diagram, and the positive roots are the classes of the indecomposable representations of the quiver,
or species, obtained.  An order of the positive roots is adapted to the orientation when nonzero
morphisms between different indecomposable representations go from earlier to later ones only, and
nonsplit extensions have the later representation as the quotient.  Of the morphisms and the
extensions between two indecomposable representations one kind vanishes, so the conditions can be
read off from the signs of the Euler form.  The factors of the products of quantum dilogarithms in
Reineke's identities are taken in such an order.

## Main definition

* `Published.RootSystem.IsAdaptedOrder`: a function orders the positive roots in an adapted way.
-/

namespace Published.RootSystem

variable {I : Type*} [Fintype I] [LinearOrder I] (C : QuantumGroup.CartanDatum I)

/-- A function `f` from the positive roots to a linearly ordered set is an *adapted order* of the
positive roots when it is injective and the Euler form satisfies `⟨α, β⟩ ≥ 0 ≥ ⟨β, α⟩` for all
positive roots `α` and `β` with `f α < f β`.

See more: standard textbooks
Convention: the order is the one that `f` pulls back from its target, so it can be given by numbers; the positive roots are the positive real roots if the datum is not of finite type. -/
def IsAdaptedOrder {T : Type*} [LinearOrder T] (f : C.positiveRoots → T) : Prop :=
  Function.Injective f ∧ ∀ α β, f α < f β → 0 ≤ eulerForm C α β ∧ eulerForm C β α ≤ 0

end Published.RootSystem
