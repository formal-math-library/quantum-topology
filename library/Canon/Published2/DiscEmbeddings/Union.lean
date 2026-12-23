/-
The disjoint union of two embeddings of planes in planes.
-/
import Canon.FactorizationHomology.DiskCells

/-!
# Disjoint unions of embeddings of planes

Embeddings of planes in planes are put side by side.  This is the tensor product of the category
of disks on its morphisms.

## Main definition

* `Published2.DiscEmbeddings.union f g`: the embedding `f` of the first planes beside the embedding
  `g` of the last ones.
-/

open FactorizationHomology.Disk2Op

noncomputable section

namespace Published2.DiscEmbeddings

variable {m n m' n' : ℕ}

/-- The **disjoint union** `f ⊔ g` of an embedding `f` of `m` planes in `n` planes and an embedding
`g` of `m'` planes in `n'` planes: of `m + m'` planes the first `m` are embedded by `f` in the first
`n` of `n + n'` planes, and the last `m'` by `g` in the last `n'`.

See more: ayala-francis-primer p.4 -/
def union (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') :
    PlanesEmbedding (m + m') (n + n') where
  index := Fin.addCases (fun i => (f.index i).castAdd n') fun i => (g.index i).natAdd n
  map := Fin.append f.map g.map
  smooth := Fin.addCases (fun i => by simpa using f.smooth i) fun i => by simpa using g.smooth i
  injective := Fin.addCases (fun i => by simpa using f.injective i)
    fun i => by simpa using g.injective i
  positive := Fin.addCases (fun i => by simpa using f.positive i)
    fun i => by simpa using g.positive i
  apart i i' := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
    · intro h
      simpa using f.apart i i' h
    · intro _ h
      simp [Fin.ext_iff] at h
      omega
    · intro _ h
      simp [Fin.ext_iff] at h
      omega
    · simpa using g.apart i i'

end Published2.DiscEmbeddings
