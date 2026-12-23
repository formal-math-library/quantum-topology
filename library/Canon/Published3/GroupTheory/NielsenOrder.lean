/-
Nielsen's order of the elements of a free group.
-/
import Mathlib.Data.List.Lex
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Nielsen's order

An order of the letters of a free group, the generators and their inverses, gives an order of its
elements.  Generators of a subgroup that come as early as possible in this order are Nielsen reduced.

## Main definition

* `Published3.NielsenLT e v w`: the element `v` comes before `w` in Nielsen's order.
-/

namespace Published3

variable {α β : Type*} [DecidableEq α] [LinearOrder β] (e : α × Bool → β)

/-- The initial half of the reduced word of an element of a free group: the first `⌈n / 2⌉` of its `n`
letters, each given by its place in the order of the letters. -/
def initialHalf (w : FreeGroup α) : List β :=
  (w.toWord.take ((w.norm + 1) / 2)).map e

/-- The element `v` of a free group comes before `w` in **Nielsen's order** if `v` is shorter than `w`,
or if they have one length and the initial halves of the reduced words of `v` and `v⁻¹` come before
those of `w` and `w⁻¹`.  For this the smaller ones of the two halves are compared in the lexicographic
order, and if they agree the larger ones.  The letters are ordered by their places `e` in a linear
order.

Original citation: Lyndon, Schupp, Combinatorial Group Theory.
See more: standard notion (Moldenhauer, Rosenberger, Cryptosystems using automorphisms of finitely generated
free groups, arXiv:1603.02328)
Convention: the lengths are compared first; letters with the same place are not told apart. -/
def NielsenLT (v w : FreeGroup α) : Prop :=
  v.norm < w.norm ∨ v.norm = w.norm ∧
    (min (initialHalf e v) (initialHalf e v⁻¹) < min (initialHalf e w) (initialHalf e w⁻¹) ∨
      min (initialHalf e v) (initialHalf e v⁻¹) = min (initialHalf e w) (initialHalf e w⁻¹) ∧
        max (initialHalf e v) (initialHalf e v⁻¹) < max (initialHalf e w) (initialHalf e w⁻¹))

instance (v w : FreeGroup α) : Decidable (NielsenLT e v w) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Published3
