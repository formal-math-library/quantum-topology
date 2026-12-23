/-
Lengths of group elements, of conjugacy classes and of conjugators.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ENat.Lattice

/-!
# Lengths in a group with generators

The length of an element of a group for a set of generators is the number of letters of a shortest
word for it. A conjugacy class has the length of its shortest elements. Algorithms for the conjugacy
problem rest on a bound for the length of a shortest conjugator.

## Main definitions

* `Published2.wordLength S x`: the length of the element `x`.
* `Published2.conjugacyLength S c`: the length of the conjugacy class `c`.
* `Published2.IsConjugatorBound S κ β`: conjugate elements of length at most `N` have a conjugator
  of length at most `β N`.
-/

namespace Published2

variable {G : Type*} [Group G] (S : Set G)

/-- The **word length** of the element `x` of a group for the generators `S`: the least number of
letters of a word in the elements of `S` and their inverses that represents `x`.

See more: standard textbooks
Convention: an element that no word represents has infinite length. -/
noncomputable def wordLength (x : G) : ℕ∞ :=
  sInf {n | ∃ w : List G, (w.length : ℕ∞) = n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = x}

/-- The **length of the conjugacy class** `c` for the generators `S`: the least word length of an
element of the class.

See more: standard textbooks -/
noncomputable def conjugacyLength (c : ConjClasses G) : ℕ∞ :=
  sInf (wordLength S '' c.carrier)

/-- The function `β` **bounds conjugators** in a group with the generators `S`: whenever two
families `u`, `v` of elements of length at most `N`, indexed by `κ`, are conjugate, some element of
length at most `β N` conjugates `u` to `v`.

See more: standard textbooks
Convention: for a single element take `κ` with one member. -/
def IsConjugatorBound (κ : Type*) (β : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (u v : κ → G), (∀ i, wordLength S (u i) ≤ N ∧ wordLength S (v i) ≤ N) →
    (∃ z : G, ∀ i, z * u i * z⁻¹ = v i) →
      ∃ z : G, wordLength S z ≤ β N ∧ ∀ i, z * u i * z⁻¹ = v i

end Published2
