import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# The order of the reflections along a word

A word `ω` in the simple reflections of a Coxeter group, read again and again, runs through the
reflections `s₁`, `s₁ s₂ s₁`, `s₁ s₂ s₃ s₂ s₁`, …, where `s₁, s₂, s₃, …` are the letters met on the
way.  They are ordered by the places where they come up for the first time.  For a word of a
Coxeter element `c` of a finite Coxeter group this orders all the reflections, and the intervals
below `c` are shellable with it.

## Main definitions

* `Published3.Coxeter.ComesBefore`: the order of the reflections along a word.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The reflection `t` **comes before** `t'` along the word `ω`: some initial piece `s₁ ⋯ s_k` of a
power `ω ω ⋯ ω` has `t`, but not `t'`, among its reflections `s₁ ⋯ s_(i-1) s_i s_(i-1) ⋯ s₁` with
`i ≤ k`.

If `ω` is a word for a Coxeter element `c` with each letter once, the `i`-th reflection of the
`m`-th copy of `ω` belongs to the root `c ^ m β_i`, where `β_i = s₁ ⋯ s_(i-1) α_i`.

See more: standard notion (Athanasiadis, Brady and Watt, Shellability of noncrossing partition lattices)
Convention: the order is a relation on the whole group; what never comes up along the word comes after everything that does. -/
def ComesBefore (ω : List B) (t t' : W) : Prop :=
  ∃ m u, u <+: (List.replicate m ω).flatten ∧ t ∈ cs.leftInvSeq u ∧ t' ∉ cs.leftInvSeq u

end Published3.Coxeter
