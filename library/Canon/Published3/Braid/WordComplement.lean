import Canon.Coxeter.BraidRelation
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Complements of letters and word reversing

A complement on a set of letters gives, for two letters `x` and `y`, a positive word `f x y` that
completes `x` to a common right multiple of `x` and `y`. It presents a monoid by the relations
`x * f x y = y * f y x`, and common multiples of longer words are found by reversing: a factor
`x⁻¹ y` of a signed word is replaced by `f x y (f y x)⁻¹` until no such factor is left. Dehornoy's
coherence condition on three letters is the condition under which this finds least common right
multiples. The Artin monoids with finite entries, the positive braid monoids among them, are
presented in this way.

## Main definitions

* `Published3.WordComplement α`: the complements on `α`.
* `Published3.WordComplement.ComplementedMonoid f`: the monoid that `f` presents.
* `Published3.WordComplement.Reverses f`: left reversing of signed words.
* `Published3.WordComplement.IsCompletion f u v w`: the word `w` is `C_L^f(u, v)`, which
  completes `u` to a common right multiple of `u` and `v`.
* `Published3.WordComplement.IsCoherent f`: the coherence condition.
* `Published3.artinComplement M`: the complement of a Coxeter matrix.
-/

namespace Published3

/-- A **complement** on a set `α` of letters: for any two letters `x` and `y` a positive word
`f x y`, which is empty when `x = y`.

See more: paris-braid-groups-artin p.23 -/
structure WordComplement (α : Type*) where
  /-- The word `f x y` that the complement `f` gives for the letters `x` and `y`. -/
  word : α → α → FreeMonoid α
  /-- The word of a letter and itself is empty. -/
  word_self (x : α) : word x x = 1

namespace WordComplement

variable {α : Type*} (f : WordComplement α)

/-- The defining relations of the monoid presented by a complement: the words `x (f x y)` and
`y (f y x)` are related, for any two letters `x` and `y`. -/
def relation (u v : FreeMonoid α) : Prop :=
  ∃ x y, u = FreeMonoid.of x * f.word x y ∧ v = FreeMonoid.of y * f.word y x

/-- The monoid `M_L^f` **presented by a complement** `f` on `α`: its generators are the letters,
with one relation `x * f x y = y * f y x` for any two letters `x` and `y`.

See more: paris-braid-groups-artin p.23 -/
def ComplementedMonoid : Type _ :=
  PresentedMonoid f.relation
deriving Monoid

/-- The element of the monoid `M_L^f` represented by a positive word. -/
def wordClass : FreeMonoid α →* f.ComplementedMonoid :=
  PresentedMonoid.mk f.relation

/-- A positive word as a signed word: a letter `x` becomes `(x, true)`, which stands for `x`,
while `(x, false)` stands for `x⁻¹`. -/
def signed (u : FreeMonoid α) : List (α × Bool) :=
  u.toList.map fun x => (x, true)

/-- One step of left reversing: some factor `x⁻¹ y` of the signed word is replaced by
`f x y (f y x)⁻¹`. -/
def ReversingStep (w w' : List (α × Bool)) : Prop :=
  ∃ (w₁ w₂ : List (α × Bool)) (x y : α), w = w₁ ++ [(x, false), (y, true)] ++ w₂ ∧
    w' = w₁ ++ signed (f.word x y) ++ FreeGroup.invRev (signed (f.word y x)) ++ w₂

/-- **Left reversing** for a complement `f`: the signed word `w'` is obtained from `w` by finitely
many steps, each of which replaces a factor `x⁻¹ y`, for two letters `x` and `y`, by
`f x y (f y x)⁻¹`. Signed words are lists in which `(x, true)` stands for the letter `x` and
`(x, false)` for its inverse `x⁻¹`.

See more: paris-braid-groups-artin p.23 -/
def Reverses : List (α × Bool) → List (α × Bool) → Prop :=
  Relation.ReflTransGen f.ReversingStep

/-- The positive word `w` is `C_L^f(u, v)`, the word found by reversing that **completes** `u` to a
common right multiple of the positive words `u` and `v`: for some positive word `w'`, the signed
word `u⁻¹ v` is left reversible to `w w'⁻¹`.

See more: paris-braid-groups-artin p.24 -/
def IsCompletion (u v w : FreeMonoid α) : Prop :=
  ∃ w' : FreeMonoid α, f.Reverses (FreeGroup.invRev (signed u) ++ signed v)
    (signed w ++ FreeGroup.invRev (signed w'))

/-- A complement `f` is **coherent on the left** when for any three letters `x`, `y`, `z` the words
`C_L^f(f x y, f x z)` and `C_L^f(f y x, f y z)` exist and represent the same element of the monoid
`M_L^f`.

See more: paris-braid-groups-artin p.24 -/
def IsCoherent : Prop :=
  ∀ x y z : α, ∃ u v : FreeMonoid α, f.IsCompletion (f.word x y) (f.word x z) u ∧
    f.IsCompletion (f.word y x) (f.word y z) v ∧ f.wordClass u = f.wordClass v

end WordComplement

/-- The **complement of a Coxeter matrix** `M` with finite entries: for two generators `s` and `t`
it gives the alternating word `t s t ⋯` with `m - 1` letters, where `m` is the entry of `s` and
`t`. The relation `s (t s t ⋯) = t (s t s ⋯)` that it imposes is Artin's relation for `s` and `t`,
with `m` letters on each side.

See more: paris-braid-groups-artin p.23
Convention: the source asks that no entry be infinite; for an infinite entry, which Mathlib writes as 0, the word is empty. -/
def artinComplement {B : Type*} (M : CoxeterMatrix B) : WordComplement B where
  word s t := FreeMonoid.ofList (CoxeterMatrix.alternatingWordFrom t s (M s t - 1))
  word_self s := by rw [M.diagonal]; rfl

end Published3
