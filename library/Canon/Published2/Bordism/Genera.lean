/-
The genera of a surface which need not be connected.
-/
import Canon.Published2.Bordism.Components

/-!
# The genera of a surface

A closed oriented surface need not be connected.  Its connected components have genera, and the
list of these genera, in which a genus stands as often as there are components of it, determines
the surface up to diffeomorphism.

## Main definitions

* `Published2.Bordism.HasGenera W s`: the components of the surface `W` have the genera `s`.
-/

namespace Published2.Bordism

open BordismB

/-- The two-dimensional bordism `W` has the **genera** `s`: the multiset `s` contains each number
`k` as often as there are connected components of genus `k` in `W`.  So `s = {g₁, …, gₙ}` if `W` has
`n` components and their genera are `g₁, …, gₙ`.

A closed surface is a bordism from the empty manifold to itself.

See more: juhasz-tqft-via-surgery p.53
Convention: the multiset takes the place of the source's decreasing sequence; surfaces with boundary are allowed. -/
def HasGenera {M N : ClosedOrientedManifold 1} (W : BordismB M N) (s : Multiset ℕ) : Prop :=
  ∃ g : ConnectedComponents W.carrier → ℕ, IsComponentGenus W g ∧
    ∀ k : ℕ, s.count k = Nat.card {c : ConnectedComponents W.carrier // g c = k}

end Published2.Bordism
