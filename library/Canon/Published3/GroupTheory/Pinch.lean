/-
Pinches in the words of an HNN extension.
-/
import Mathlib.GroupTheory.HNNExtension

/-!
# Pinches

An HNN extension of a group `G` has stable letters `t_j`, each of which conjugates a subgroup `A j`
of `G` to a subgroup `B j`.  A pinch is a place at which a word of the extension can be shortened by
these relations. Britton's lemma says that a word with stable letters whose value lies in `G` has a
pinch.

* `Published3.HasPinch A B l`: the word `l` has a pinch.
-/

namespace Published3

/-- The word `g₀ t_{j₁}^{ε₁} g₁ ⋯ t_{jₙ}^{εₙ} gₙ` of an HNN extension of the group `G` with the
stable letters `t_j` and the associated subgroups `A j` and `B j` has a **pinch**: for some `j` it
contains `t_j g t_j⁻¹` with `g` in `A j`, or `t_j⁻¹ g t_j` with `g` in `B j`.

Original citation: Lyndon, Schupp, Combinatorial Group Theory.
See more: standard notion (Shen–Ushakov, HNN extensions of free groups with equal associated subgroups of
finite index: polynomial time word problem, arXiv:2510.03801, Section 1.1; Bays, Geometrische
Gruppentheorie I, Fact 7.17; Friedl, Algebraic topology I-VI)
Convention: `t_j` conjugates `A j` to `B j`, so that `t_j (A j) t_j⁻¹ = B j`, as in Mathlib; the word is given by the list of the `(j, ε, g)`, without its first element `g₀` of `G`. -/
def HasPinch {G J : Type*} [Group G] (A B : J → Subgroup G) (l : List (J × ℤˣ × G)) : Prop :=
  ∃ (j : J) (ε : ℤˣ) (g h : G),
    [(j, ε, g), (j, -ε, h)] <:+: l ∧ g ∈ HNNExtension.toSubgroup (A j) (B j) ε

end Published3
