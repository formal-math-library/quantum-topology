import Canon.Published2.CharacterValuation.Basic

/-!
# Elements of the Novikov completion of a group ring

A real character `φ` of a group `G` gives a completion of the group ring `K[G]`, the ring of
Novikov: its elements are the formal sums of elements of `G` with coefficients in `K` that have only
finitely many terms below any bound for `φ`. An element of a division ring around `K[G]` belongs to
it when it is a limit of elements of `K[G]`.

## Main definition

* `Published2.IsNovikov f φ x`: the element `x` belongs to the Novikov completion.

## See more

* D. Kielak, *Residually finite rationally solvable groups and virtual fibring*, J. Amer. Math. Soc.
  33 (2020).
-/

namespace Published2

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]

/-- Let `f` be a strongly Hughes-free homomorphism from the group ring `K[G]` to a division ring
`D`, and `φ` a real character of `G`. An element `x` of the division closure of `K[G]` belongs to
the **Novikov completion** of `K[G]` at `φ` if it is a limit of elements of `K[G]` for the valuation
that `φ` induces: for every real number `r` there is an element `p` of `K[G]` such that the value of
`x - p` is larger than `r`.

See more: standard textbooks
Convention: the terms of a formal sum tend to infinity along `φ`, not to minus infinity. -/
def IsNovikov (f : MonoidAlgebra K G →+* D) (φ : G →* Multiplicative ℝ) (x : D) : Prop :=
  x ∈ HughesFree.divisionClosure f ⊤ ∧
    ∀ r : ℝ, ∃ p, r < CharacterValuation.valuation f φ (x - f p)

end Published2
