/-
The standard pivotal structure of `Rep_q(G)` and the exponents of its twist.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.Pivotal
import Mathlib.Algebra.Group.AddChar

/-!
# The standard pivotal structure of `Rep_q(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, and let `2ρ` be the sum of its
positive roots.  The quantum group of `G` has a group-like element `K_2ρ`, and conjugation by it is
the square of the antipode.  So `K_2ρ` gives an isomorphism from every object of `Rep_q(G)` that is
free of finite rank to its double dual.

## Main definitions

* `Published3.QuantumGroup.twoRhoCharacter G q`: the character `x ↦ q ^ (2ρ, x)` of the weight
  lattice, by which `K_2ρ` acts on the weight spaces.
* `Published3.QuantumGroup.standardPivotal G k q`: the pivotal structure given by `K_2ρ`.
* `Published3.QuantumGroup.twistExponent D x`: the exponent `(x, x + 2ρ)` of the twist on the
  representation of highest weight `x`.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)

variable {k} in
/-- The character `x ↦ q ^ (2ρ, x)` of the weight lattice of a connected reductive group `G`, at a
unit `q` of a commutative ring.  Here `2ρ` is the sum of the positive roots and `(·, ·)` is the
invariant form, with `(α_i, x) = d_i ⟨x, α_i^∨⟩`, so that `(2ρ, x)` is an integer.  The group-like
element `K_2ρ` of the quantum group multiplies the vectors of weight `x` by this scalar.

See more: sawin-roots-of-unity p.9
See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.16 -/
def twoRhoCharacter : AddChar Λ kˣ where
  toFun x := q ^ G.twoRhoCoweight x
  map_zero_eq_one' := by rw [map_zero, zpow_zero]
  map_add_eq_mul' x y := by rw [map_add, zpow_add]

/-- The **standard pivotal structure** of `Rep_q(G)`, for a connected reductive group `G`, over a
commutative ring `k` at a unit `q`: the isomorphism from an object `V` that is free of finite rank
to its double dual sends `v` to the functional `f ↦ f (K_2ρ v)` on the dual `V*`.

See more: snyder-tingley-half-twist p.16
See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.16
Convention: the second source has a field `k`, a root of unity `q` and tilting modules of a simply connected group; the same formula gives a pivotal structure on all objects that are free of finite rank. -/
@[instance_reducible]
def standardPivotal : PivotalCategoryB (FreeLusztigRep G k q) :=
  FreeLusztigRep.pivotalCategory 0 fun _ => rfl

variable {G k q} in
/-- The **exponent of the twist** on the representation of highest weight `x` of the quantum group
of a connected reductive group: the number `(x, x + 2ρ) = (x, x) + (2ρ, x)`, where `2ρ` is the sum
of the positive roots.  The standard twist is `q ^ (x, x + 2ρ)` on this representation.

See more: kamnitzer-tingley-crystal-commutor-r-matrix p.5
Convention: the form has values in `(1/d)ℤ`, where `d` is the integer `denom` of the data `D`; the exponent here is `d (x, x + 2ρ)`, the integer exponent of the root `q ^ (1/d)`. -/
def twistExponent (D : RibbonDatum G k q) (x : Λ) : ℤ :=
  D.form x (x + G.twoRho)

end Published3.QuantumGroup

end
