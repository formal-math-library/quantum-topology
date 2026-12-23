/-
The hypotheses of Quillen's argument for homological stability.
-/
import Canon.Published3.HomologicalStability.OrderedComplex
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.DirectedInverseSystem

/-!
# Towers of groups for homological stability

Quillen's argument compares the homology of the groups of a sequence `G 0 → G 1 → G 2 → ⋯` of
injective homomorphisms.  The group `G n` acts on a complex of ordered simplices; on the simplices
with `k` entries it acts transitively, and the stabiliser of one of them is the group `G (n - k)`.
The faces of this simplex lead to conjugate homomorphisms `G (n - k) → G n`.

## Main definitions

* `Published3.IsStandardFamily X N σ`: standard simplices `σ k`, for `k ≤ N`, for an action of a
  group on the complex `X`.
* `Published3.IsStabilityTower f X`: the sequence of groups with the homomorphisms `f` and the
  complexes `X n` satisfy the hypotheses of Quillen's argument.
-/

open MulAction

namespace Published3

/-- The sequences `σ 0, σ 1, …, σ N` are **standard simplices** for the action of the group `G` on
the complex `X` of ordered simplices.  For `k ≤ N` the sequence `σ k` is a simplex with `k` entries,
and `G` acts transitively on the simplices with `k` entries.  For `k < N` every face of `σ (k + 1)`
is `c • σ k` for an element `c` of `G` that commutes with all the elements that fix `σ (k + 1)`; so
these elements fix `σ k` as well.

See more: standard notion (Hatcher and Wahl, Stabilization for mapping class groups of 3-manifolds)
Convention: the commuting element is asked for every face of every standard simplex, as in the argument of Randal-Williams and Wahl, and not only for the two ends of an edge. -/
structure IsStandardFamily {G V : Type*} [Group G] [MulAction G V] (X : OrderedComplex G V) (N : ℕ)
    (σ : ∀ k ≤ N, Fin k → V) : Prop where
  mem {k : ℕ} (hk : k ≤ N) : σ k hk ∈ X.simplices k
  exists_smul_eq {k : ℕ} (hk : k ≤ N) {τ : Fin k → V} (hτ : τ ∈ X.simplices k) :
    ∃ g : G, g • σ k hk = τ
  exists_smul_eq_face {k : ℕ} (hk : k < N) (i : Fin (k + 1)) :
    ∃ c : G, c • σ k hk.le = i.removeNth (σ (k + 1) hk) ∧
      ∀ h ∈ stabilizer G (σ (k + 1) hk), Commute c h

/-- The groups `G 0, G 1, G 2, …` with the homomorphisms `f : G m →* G n` for `m ≤ n` and the
complexes `X n` of ordered simplices, on which `G n` acts, satisfy the hypotheses of **Quillen's
argument for homological stability**: the homomorphisms are injective and compatible, and for every
`n` there are standard simplices with up to `n` entries such that the stabiliser of the one with `k`
entries is the image of `G (n - k)`.

See more: standard notion (Hatcher and Wahl, Stabilization for mapping class groups of 3-manifolds)
Convention: the connectivity of the complexes, which gives the range in which the homology is stable, is a hypothesis of its own. -/
structure IsStabilityTower {G V : ℕ → Type*} [∀ n, Group (G n)] [∀ n, MulAction (G n) (V n)]
    (f : ∀ ⦃m n : ℕ⦄, m ≤ n → G m →* G n) (X : ∀ n, OrderedComplex (G n) (V n)) : Prop where
  directedSystem : DirectedSystem G fun _ _ h => f h
  injective {m n : ℕ} (h : m ≤ n) : Function.Injective (f h)
  exists_isStandardFamily (n : ℕ) : ∃ σ : ∀ k ≤ n, Fin k → V n, IsStandardFamily (X n) n σ ∧
    ∀ (k : ℕ) (hk : k ≤ n), stabilizer (G n) (σ k hk) = (f (n.sub_le k)).range

end Published3
