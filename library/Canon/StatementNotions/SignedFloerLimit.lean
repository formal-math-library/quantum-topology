/-
Heegaard Floer homology over the integers, up to sign, as a direct limit over Heegaard diagrams.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.StatementNotions.SignedStepMap

/-!
# The direct limit of the Floer groups over the integers

A Heegaard pair with a coherent system of orientations has a Floer group over the integers, and
`ĤF(Y, w, s; ℤ)` is formed with the systems in the canonical class.  The moves between such pairs have
isomorphisms that are determined up to sign.  So the groups have a direct limit only up to sign: its
elements are represented at the pairs, and two elements are the same when moves carry the one to the
other or to its negative.

## Main definitions

* `StatementNotions.SignedFloerLimit X s`: the elements up to sign of `ĤF(Y, w, s; ℤ)`.
* `StatementNotions.SignedFloerLimit.of n o h`: the element that the class `h` at the vertex `n` with
  the system `o` represents.
-/

open FloerAnalysis HeegaardFloer

open scoped Polynomial

noncomputable section

namespace StatementNotions

/-- For modules `A i` and a relation `r` on the isomorphisms between them: the indices to which
isomorphisms in `r` lead from an index in `K`. -/
def SignedFloerLimit.reached {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] (r : ∀ i j, (A i ≃ₗ[R] A j) → Prop) (K : Set ι) : Set ι :=
  {j | ∃ i ∈ K, Relation.ReflTransGen (fun i j => ∃ F, r i j F) i j}

/-- For modules `A i`, a relation `r` on the isomorphisms between them and a set `K` of indices: the
elements of the modules that isomorphisms in `r` join to one with an index in `K`.  An element is the
same as its image under an isomorphism in `r`, and there is one zero; the elements of the other
modules count as zero. -/
def SignedFloerLimit.model {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] (r : ∀ i j, (A i ≃ₗ[R] A j) → Prop) (K : Set ι) : Type _ :=
  Quot fun a b : Σ i, A i => (∃ F, r a.1 b.1 F ∧ F a.2 = b.2) ∨
    (a.1 ∈ SignedFloerLimit.reached r K → a.2 = 0) ∧ (b.1 ∈ SignedFloerLimit.reached r K → b.2 = 0)

/-- The element that `a` in the module `A i` represents. -/
def SignedFloerLimit.model.mk {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] {r : ∀ i j, (A i ≃ₗ[R] A j) → Prop} {K : Set ι} (i : ι) (a : A i) :
    SignedFloerLimit.model r K :=
  Quot.mk _ ⟨i, a⟩

/-- The *set* `ĤF(Y, w, s; ℤ)/{±1}` of the elements up to sign of the Heegaard Floer homology of the
based manifold, in which the contact class lies: an element of the group of a Heegaard pair with a
coherent system of orientations in the canonical class is the same as its image under the isomorphism
of a move, the change of all signs among them.  It is the group of any one such pair modulo signs,
see `StatementNotions.SignedFloerLimit.surjective_of_of_mem_reached` and
`StatementNotions.SignedFloerLimit.of_eq_of_iff_of_mem_reached`.

It carries signs as the source does: signs can be chosen for the composites `F` of moves so that
they form a transitive system, see `StatementNotions.SignedFloerLimit.exists_isSignedSystem`.  In the
group of the system, which is `ĤF(Y, w, s; ℤ)`, an element `h` and its image `F h` are the same, and
not only the same up to sign.  The set is this group modulo `±1`, see
`StatementNotions.SignedFloerLimit.IsSignedSystem.exists_equiv`.

See more: ozsvath-szabo-genus-bounds p.16 ; ghiggini-genus-one-fibred p.4 ; ozsvath-szabo-heegaard-floer-homologies p.8
Convention: as in the source the set `ĤF/{±1}`, no group: `x` and `-x` are the same, as the negative of the identity is the map of a step; made from all systems of orientations, with elements of those that no moves join to a canonical one being zero; that composites of moves agree up to sign is a theorem. -/
def SignedFloerLimit (X : BasedThreeManifold) (s : X.SpinClass) : Type 1 :=
  SignedFloerLimit.model
    (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
    (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) {p | p.1.diagram.IsCanonicalOrientation p.2 s}

/-- The element of `ĤF(Y, w, s; ℤ)` up to sign that is represented at the vertex `n` with the
system of orientations `o`; zero for a system that is not in the canonical class. -/
def SignedFloerLimit.of {X : BasedThreeManifold} {s : X.SpinClass} (n : FloerVertex X .hat s)
    (o : n.diagram.Orientations) (h : integralGroup n o) : SignedFloerLimit X s :=
  SignedFloerLimit.model.mk ⟨n, o⟩ h

end StatementNotions

end
