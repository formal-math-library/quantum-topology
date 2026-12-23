import Canon.InfinityCat.OperadColor

/-!
# Full suboperads

A set of colours of a coloured operad spans a full suboperad, which has all operations between these
colours. This file defines it for ∞-operads.

## Main definition

* `Published2.fullSuboperad p D`: the full suboperad of an ∞-operad `p : O ⟶ N(Fin_*)` spanned by a
  set `D` of colours.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace Published2

/-- Let `p : O ⟶ N(Fin_*)` be an ∞-operad and `D` a set of its colours. The *full suboperad* spanned
by `D` is the full subcategory of `O` spanned by the objects of the form `c₁ ⊕ ⋯ ⊕ cₙ`, for `n ≥ 0`
and `c₁, …, cₙ` in `D`. These are the objects over `{*, 1, …, n}` with a coCartesian morphism to a
colour in `D` over each of the maps `ρ^i` from `{*, 1, …, n}` to `{*, 1}`.

See more: lurie-ha p.193
Convention: the set `D` need not be closed under equivalence; it spans the same suboperad as the colours equivalent to members of `D`. -/
def fullSuboperad {O : SSet.{u}} (p : O ⟶ NFin.{u}) (D : Set (Color p)) : O.Subcomplex :=
  fullSubcomplex O {x | ∃ n, p.app _ x = NFin.pt n ∧ ∀ i : Fin n, ∃ c ∈ D, ∃ e : O _⦋1⦌,
    O.δ 1 e = x ∧ O.δ 0 e = c.1 ∧ p.app _ e = (NFin.rho n i).edge ∧ IsCoCartesianEdge p e}

end Published2
