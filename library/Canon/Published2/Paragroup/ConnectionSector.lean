import Canon.Published2.Paragroup.ConnectionEmbedding
import Canon.Published2.Paragroup.StringMatrix
import Canon.Published2.Sector.Basic

/-!
# The sector of a connection

A connection from `K` to `L` turns strings in `K` into matrices of strings in `L`, indexed by the
vertical edges.  A connection from a graph to itself gives an amplified endomorphism of the string
algebra in this way.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.sector`: strings in `K` as matrices of strings in `L`.
* `Published2.Paragroup.BiunitaryConnection.amplifiedEnd`: the amplified endomorphism of a
  connection.
-/

namespace Published2.Paragroup

/-- The vertices on the side `V₀` of a graph. -/
abbrev WeightedGraph.even {V : Type} (K : WeightedGraph V) : Set V :=
  {v | K.graph.side v = false}

instance {V : Type} [Nonempty V] (K : WeightedGraph V) : Nonempty K.even := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  have h0 (w : V) : K.graph.side w = true := by
    by_contra hw
    exact h ⟨w, eq_false_of_ne_true hw⟩
  have h1 : IsEmpty (EdgeTo K.graph v) :=
    ⟨fun e => K.graph.side_ne _ _ e.index.pos.ne' ((h0 _).trans (h0 _).symm)⟩
  have h2 := K.sum_weight v
  rw [finsum_of_isEmpty] at h2
  exact (mul_pos K.eigenvalue_pos (K.weight_pos v)).ne h2

namespace BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
  [Nonempty W] {K : WeightedGraph V} {L : WeightedGraph W}

/-- The vertical edges from `V₀` to `V₂`, as the edges with which the large strings begin. -/
abbrev SectorIndex (α : BiunitaryConnection K L) : Type :=
  Σ c, (large (K := K.strings K.even) α).Start c

/-- The *sector* of a connection from `K` to `L`: the embedding of the string algebra of `K` in the
large string algebra, with the large strings written as matrices over the string algebra of `L`. The
rows and columns are indexed by the vertical edges from `V₀` to `V₂`, and the large strings with the
first edges `s` and `t`, without these edges, make up the entry at `(s, t)`.

This is the left action of the strings in `K` on the open string bimodule of the connection, which
the vertical edges generate as a right module over the strings in `L`.

See more: standard textbooks
See more: asaeda-haagerup-exotic-subfactors p.15
See more: asaeda-haagerup-exotic-subfactors p.16
Convention: the homomorphism to matrices stands for the bimodule of the source, of which it is the left action; the algebras are those before completion, and strings may start at every vertex of `V₀`. -/
noncomputable def sector (α : BiunitaryConnection K L) :
    (K.strings K.even).Alg →ₙₐ[ℂ] Matrix α.SectorIndex α.SectorIndex (L.strings L.even).Alg :=
  (StringGraph.toMatrix (Γ := large (K := K.strings K.even) α) (S := L.even) fun _ s =>
    (α.side_eq _ _ s.2.2).symm.trans s.2.1.down).comp
      (embedding (K := K.strings K.even) α).toAlgHom.toNonUnitalAlgHom

/-- The sector of a connection from a graph to itself, as an amplified endomorphism of the string
algebra.

See more: standard textbooks
See more: asaeda-haagerup-exotic-subfactors p.16
Convention: as for `sector`, the amplified endomorphism stands for the bimodule of the source. -/
noncomputable def amplifiedEnd (α : BiunitaryConnection K K) :
    AmplifiedEnd ℂ (K.strings K.even).Alg where
  index := α.SectorIndex
  toHom := α.sector

end BiunitaryConnection

end Published2.Paragroup
