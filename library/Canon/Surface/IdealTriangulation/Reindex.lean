/-
The re-indexing action of the symmetric group on indexed ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.Indexed
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Re-indexing of indexed ideal triangulations

The elements of `Λ(S)` are the ideal triangulations of a punctured surface `S` with labelled
edges, up to isotopy (`IndexedIdealTriangulations`).  A permutation of the labels changes such
an element by changing the labels of its edges only.  This gives a right action of the
symmetric group on `n` letters on the elements with `n` edges.

## Main definitions

* `IndexedIdealTriangulation.reindex σ a`: an indexed ideal triangulation with `n` edges
  re-indexed by a permutation `σ` of `Fin n`.
* `IndexedIdealTriangulations.reindex σ`: the induced map on `Λ(S)`, the re-indexing action.
-/

open Surface

variable {S : Type*} [TopologicalSpace S]

/-- The indexed ideal triangulation `a` re-indexed by a permutation `σ` of `Fin n`.  When `a` has
`n` edges, the result has the faces and the edges of `a`, and the edge of `a` labelled `e` is
given the label `σ⁻¹ e`: the edge labelled `i` of the result is the edge labelled `σ i` of `a`.
When the number of edges of `a` is not `n`, the result is `a`. -/
def IndexedIdealTriangulation.reindex {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : IndexedIdealTriangulation S) : IndexedIdealTriangulation S :=
  if h : a.1 = n then ⟨n, a.2.1, a.2.2.relabel ((finCongr h).trans σ.symm)⟩ else a

/-- The *re-indexing action* of the symmetric group on `n` letters on the set `Λ(S)` of indexed
ideal triangulations up to isotopy: for a permutation `σ` of the labels, `reindex σ l` is the
element of `Λ(S)` with the same underlying edges as `l`, whose edge labelled `i` is the edge of
`l` labelled `σ i`.  It is the class of a representative of `l` re-indexed by `σ`
(`IndexedIdealTriangulation.reindex`); the class does not depend on the representative, since a
homeomorphism that carries the edges of one triangulation onto the edges with the same labels
of another does so after the two are re-indexed by `σ`.

The symmetric group acts on the right: `reindex σ (reindex τ l) = reindex (τ * σ) l`.

See more: hiatt-quantum-traces p.3
See more: bonahon-liu-quantum-teichmuller-representations p.18
Convention: `Λ(S)` here holds triangulations with any number of edges; a permutation of `Fin n` re-indexes the classes with `n` edges and fixes the others (the source's `n` is the number of edges of every triangulation of `S`); the labels are `0, …, n - 1`; `(σ * τ) i = σ (τ i)`, as in the source. -/
def IndexedIdealTriangulations.reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IndexedIdealTriangulations S → IndexedIdealTriangulations S :=
  Quot.map (IndexedIdealTriangulation.reindex σ) (by
    rintro ⟨k, m, T⟩ ⟨k', m', T'⟩ ⟨h, g, hg, he⟩
    obtain rfl : k = k' := h
    by_cases hk : k = n
    · obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin k ≃ Fin n, ∀ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)),
          IndexedIdealTriangulation.reindex σ ⟨k, m, T⟩ = ⟨n, m, T.relabel ψ⟩ :=
        ⟨(finCongr hk).trans _, fun m T => dif_pos hk⟩
      have hrel : ∀ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)) (e : Fin n),
          (T.relabel ψ).edgeSet e = T.edgeSet (ψ.symm e) := fun m T e => by
        have h1 := T.relabel_edgeSet ψ (ψ.symm e)
        rwa [Equiv.apply_symm_apply] at h1
      rw [hψ, hψ]
      refine ⟨rfl, g, hg, fun e => ?_⟩
      change g '' (T.relabel ψ).edgeSet e = (T'.relabel ψ).edgeSet e
      rw [hrel, hrel]
      exact he _
    · have hn : ∀ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin k)),
          IndexedIdealTriangulation.reindex σ ⟨k, m, T⟩ = ⟨k, m, T⟩ := fun m T => dif_neg hk
      rw [hn, hn]
      exact ⟨rfl, g, hg, he⟩)
