import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of irreducible projective representations of a group

For a group `G` and a function `c : G × G → Circle`, a `c`-projective representation of `G` on
a complex vector space `V` is a family of invertible operators `R g` on `V` with
`R g * R h = c (g, h) • R (g * h)`. The number of such representations that are irreducible,
counted up to isomorphism, is `Group.numIrreducibleProjectiveRep c`, written `r(G; c)`.

## Main definitions

* `Group.IsProjectiveRep c R`: the family `R` is a `c`-projective representation.
* `Group.IsIrreducibleProjectiveRep c R`: it is moreover irreducible.
* `Group.numIrreducibleProjectiveRep c`: the number `r(G; c)`.

The Pauli matrices, the values of `r(G; c)` for them and for the group of order two, and the
independence of the choice of `c` in its cohomology class are in
`Canon.RepresentationTheory.FiniteGroup.ProjectiveCount.Sanity`.
-/

namespace Group

universe u v

variable {G : Type u} [Group G]

/-- The family `R` of operators on the complex vector space `V` is a `c`-projective
representation of `G`: every `R g` is invertible, and `R g * R h = c (g, h) • R (g * h)`. -/
def IsProjectiveRep (c : G × G → Circle) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (R : G → Module.End ℂ V) : Prop :=
  (∀ g, IsUnit (R g)) ∧ ∀ g h, R g * R h = (c (g, h) : ℂ) • R (g * h)

/-- The family `R` is an irreducible `c`-projective representation of `G` on `V`: it is a
`c`-projective representation, `V` is not zero, and the only subspaces of `V` that every `R g`
maps into themselves are `0` and `V`. -/
def IsIrreducibleProjectiveRep (c : G × G → Circle) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (R : G → Module.End ℂ V) : Prop :=
  IsProjectiveRep c R ∧ Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ g, W ≤ W.comap (R g)) → W = ⊥ ∨ W = ⊤

/-- The irreducible `c`-projective representations of `G` on complex vector spaces in `Type`. -/
def IrreducibleProjectiveRep (c : G × G → Circle) : Type (max u 1) :=
  Σ V : ModuleCat.{0} ℂ, {R : G → Module.End ℂ V // IsIrreducibleProjectiveRep c R}

/-- The number `r(G; c)` of irreducible `c`-projective representations of the group `G`, up to
isomorphism: two of them are counted once when a linear isomorphism of their spaces carries the
operators of one to those of the other.

See more: standard textbooks
Convention: the representations are on complex vector spaces in `Type`; the number is a natural number, and it is `0` if the classes are infinitely many; `c` is any function, and when it is not a 2-cocycle there is no representation to count; the group need not be finite. -/
noncomputable def numIrreducibleProjectiveRep (c : G × G → Circle) : ℕ :=
  Nat.card (Quot fun X Y : IrreducibleProjectiveRep c =>
    ∃ e : X.1 ≃ₗ[ℂ] Y.1, ∀ g, e.toLinearMap ∘ₗ X.2.1 g = Y.2.1 g ∘ₗ e.toLinearMap)

end Group
