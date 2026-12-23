/-
The choice of neighbourhood in Wajnryb's presentation.
-/
import Canon.Surface.Wajnryb

/-!
# Wajnryb's choice of neighbourhood

The statement of Wajnryb's presentation asks a neighbourhood of the first three curves of a chain
to miss the curves from the fifth on and to meet the fourth simply.  The proofs carry these
conditions with the neighbourhood as one structure.

* `Surface.IsWajnrybNeighbourhood g c d N`: the neighbourhood with these properties, for the
  circle `c 0`.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {c : ℕ → Set X}

/-- `N` is a neighbourhood of the chain `c 1`, `c 2`, `c 3` bounded by `c 0` and `d`, it misses
`c 5, …, c (2 g)`, meets `c 4` in an arc crossing `c 3` once, and each of its boundary circles
crosses `c 4` once. -/
structure IsWajnrybNeighbourhood (g : ℕ) (c : ℕ → Set X) (d N : Set X) : Prop
    extends IsChainNeighbourhood (c 1) (c 2) (c 3) (c 0) d N where
  /-- `N` misses the later curves of the chain. -/
  disjoint_later : ∀ i, 5 ≤ i → i ≤ 2 * g → Disjoint N (c i)
  /-- `N` meets `c 4` in an arc. -/
  arc : Nonempty ((N ∩ c 4 : Set X) ≃ₜ unitInterval)
  /-- The arc crosses `c 3` once. -/
  crossOnce_arc : CrossOnce (c 3) (N ∩ c 4)
  /-- The circle `c 0` crosses `c 4` once. -/
  crossOnce_zero : CrossOnce (c 0) (c 4)
  /-- The circle `d` crosses `c 4` once. -/
  crossOnce_other : CrossOnce d (c 4)

end Surface
