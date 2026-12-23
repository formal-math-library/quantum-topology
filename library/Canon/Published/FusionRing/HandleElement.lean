/-
The handle element of a based ring of finite rank.
-/
import Canon.RingTheory.ZPlusRing.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The handle element of a fusion ring

Let `A` be a based ring of finite rank with distinguished basis `bᵢ` and involution `i ↦ i*`, for
example the Grothendieck ring of a fusion category with the classes of its simple objects. The
element `∑ᵢ bᵢ bᵢ*` is central. In the Grothendieck ring of a fusion category it is the class of
the object `⨁ V ⊗ V*`, which the field theory of a modular category attaches to a handle of a
surface.

* `Published.FusionRing.handleElement`: the element `∑ᵢ bᵢ bᵢ*`.
-/

namespace Published.FusionRing

/-- The **handle element** of a based ring of finite rank with basis `bᵢ` and involution `i ↦ i*`:
the sum `∑ᵢ bᵢ bᵢ*` of the products of the basis elements with their duals. Its coordinate at
`bₖ` is the multiplicity `∑ᵢ cᵢᵢ*ᵏ`, the sum of the structure constants.

See more: egno-tensor-categories p.77
Convention: the identity need not be a basis element; the source's ring is a fusion ring, where it is one. -/
noncomputable def handleElement {ι A : Type*} [Fintype ι] [Ring A] (R : BasedRing ι A) : A :=
  ∑ i, R.basis i * R.basis (R.dual i)

end Published.FusionRing
