import Canon.Lemmas.Links3.Triangulation.StellarSubdivision

/-!
# Stellar subdivision of a finite complex

The stellar subdivision of a complex with the vertices `0, …, n - 1`, with the new vertex `n`.

## Main definitions

* `Published3.stellarComplex`: the stellar subdivision at a simplex.
-/

open Finset

namespace Published3

/-- The **stellar subdivision** of the complex `K` with the vertices `0, …, n - 1` at a simplex `s`
with at least two vertices, where `n` is the new vertex. The star of `s` is removed and replaced by
the cone from `n` over the boundary of the star.

Convention: `s` has at least two vertices, since at a vertex the subdivision only renames it.

See more: barrett-westbury-pl-invariants p.17 -/
def stellarComplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n))
    (hs : s ∈ K.faces) (h : 1 < s.card) : AbstractSimplicialComplex (Fin (n + 1)) where
  toPreAbstractSimplicialComplex := (K.toPreAbstractSimplicialComplex.map
    Fin.castSucc).stellarSubdivisionB (s.image Fin.castSucc) (Fin.last n)
  singleton_mem v := by
    refine (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2 ?_
    refine Fin.lastCases (.inr ⟨∅, by rwa [empty_union], fun h' => ?_, by simp⟩)
      (fun i => .inl ⟨{i}, K.singleton_mem i, fun h' => ?_, by simp⟩) v
    · rw [subset_empty.1 h', card_empty] at h
      exact absurd h (by decide)
    · exact absurd (card_le_card h') (by rwa [card_singleton, not_le])

end Published3
