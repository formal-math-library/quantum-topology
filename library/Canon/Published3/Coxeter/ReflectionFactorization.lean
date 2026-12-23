/-
Factorisations of an element of a Coxeter group into as few reflections as possible.
-/
import Canon.GarsideBaxter.CoxeterInterval

/-!
# Reduced reflection factorisations

The reflections of a Coxeter group are the conjugates of its simple reflections.  Every element `u`
is a product of reflections, and the least number of factors is the reflection length of `u`.

## Main definitions

* `Published3.Coxeter.IsReducedFactorization cs u l`: the list `l` is a factorisation of `u` into
  the least possible number of reflections.
* `Published3.Coxeter.IsReflectionBelow cs u t`: the reflection `t` lies below `u` in the absolute
  order.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The list `l` is a **reduced reflection factorisation** of the element `u` of a Coxeter group:
its entries are reflections, their product in the order of the list is `u`, and no product of fewer
reflections is `u`.

See more: paolini-salvetti-proof-k-i p.14
See more: paolini-salvetti-proof-k-i p.11 -/
structure IsReducedFactorization (u : W) (l : List W) : Prop where
  /-- The entries are reflections. -/
  isReflection : ∀ t ∈ l, cs.IsReflection t
  /-- Their product is `u`. -/
  prod_eq : l.prod = u
  /-- Their number is the reflection length of `u`. -/
  length_eq : l.length = GarsideBaxter.reflectionLength cs u

/-- The reflection `t` lies **below** the element `u` of a Coxeter group: it is a reflection in the
interval `[1, u]` of the **absolute order**, the elements that lie on a shortest factorisation of
`u` into reflections.

See more: paolini-salvetti-proof-k-i p.11
See more: paolini-salvetti-proof-k-i p.14
See more: standard notion (D. Armstrong, Generalized noncrossing partitions and combinatorics of Coxeter groups) -/
def IsReflectionBelow (u t : W) : Prop :=
  cs.IsReflection t ∧ t ∈ GarsideBaxter.reflectionInterval cs u

end Published3.Coxeter
