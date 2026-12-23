/-
The right-angled Coxeter group of a graph and the kernel of the parities of the colours.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Right-angled Coxeter groups

A graph `G` gives the right-angled Coxeter group with one generator of order two for each vertex, in
which the generators of adjacent vertices commute and no other relation holds.  For a colouring of
the vertices, the parity of the number of generators of each colour in a word depends only on the
element that the word represents, and the elements with all parities even form a subgroup.

## Main definitions

* `Published2.RightAngledCoxeter.coxeterMatrix G`: the Coxeter matrix; the group is
  `(coxeterMatrix G).Group`.
* `Published2.RightAngledCoxeter.parity G c`: the parities of the numbers of generators of each
  colour.
* `Published2.RightAngledCoxeter.evenSubgroup G c`: the kernel of `parity G c`.
-/

noncomputable section

namespace Published2.RightAngledCoxeter

variable {V ι : Type*} (G : SimpleGraph V)

open Classical in
/-- The Coxeter matrix of the right-angled Coxeter group of a graph `G`, whose generators are the
vertices: the entry at two distinct vertices is `2` if they are adjacent and `∞` if they are not.

See more: standard textbooks
Convention: the entry `∞` is written `0`, as in Mathlib, and the diagonal entries are `1`; generators that commute are joined by an edge, the opposite of a Coxeter diagram. -/
def coxeterMatrix : CoxeterMatrix V where
  M v w := if v = w then 1 else if G.Adj v w then 2 else 0
  isSymm := Matrix.IsSymm.ext fun v w => by simp only [eq_comm (a := v), G.adj_comm v]
  diagonal v := if_pos rfl
  off_diagonal v w h := by
    rw [if_neg h]
    split_ifs <;> simp

open Classical in
/-- The squares and the commutators of the generators are trivial in a product of copies of
`ℤ/2`. -/
private theorem isLiftable_mulSingle (c : V → ι) : (coxeterMatrix G).IsLiftable
    fun v => (Pi.mulSingle (c v) (Multiplicative.ofAdd 1) : ι → Multiplicative (ZMod 2)) := by
  have h2 (x : ι → Multiplicative (ZMod 2)) : x ^ 2 = 1 := (pow_two x).trans
    (funext fun i => CharTwo.add_self_eq_zero (Multiplicative.toAdd (x i)))
  intro v w
  simp only [coxeterMatrix]
  split_ifs with h
  · rw [h, pow_one, ← pow_two, h2]
  · exact h2 _
  · exact pow_zero _

open Classical in
/-- The homomorphism from the right-angled Coxeter group of `G` to the product of copies of `ℤ/2`,
one for each colour, that sends the generator of a vertex `v` to the generator of the factor of its
colour `c v`.  It counts modulo `2` the generators of each colour in a word for an element.

See more: standard textbooks
Convention: `ℤ/2` is written multiplicatively, and `c` is any map from the vertices to a set of colours. -/
def parity (c : V → ι) : (coxeterMatrix G).Group →* (ι → Multiplicative (ZMod 2)) :=
  (coxeterMatrix G).toCoxeterSystem.lift
    ⟨fun v => Pi.mulSingle (c v) (Multiplicative.ofAdd 1), isLiftable_mulSingle G c⟩

/-- The elements of the right-angled Coxeter group of `G` in which the number of generators of each
colour is even: the kernel of the homomorphism `parity G c` to the product of copies of `ℤ/2`, one
for each colour.

See more: standard textbooks
Convention: `c` is any map from the vertices to a set of colours; in the use for virtual fibering adjacent vertices have different colours and there are finitely many colours. -/
def evenSubgroup (c : V → ι) : Subgroup (coxeterMatrix G).Group := (parity G c).ker

end Published2.RightAngledCoxeter
