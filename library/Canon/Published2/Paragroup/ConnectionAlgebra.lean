import Canon.Published2.Paragroup.BiunitaryConnection

/-!
# The large string algebra and the amplitudes of a connection

A connection from `K` to `L` compares two kinds of paths from `⋆`: those that run in `K` and then
down a vertical edge, and those that run down a vertical edge at once and then in `L`.  The paths of
the second kind have a string algebra of their own.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.large`: the graph for the strings that run in `L` after
  a first vertical edge.
* `Published2.Paragroup.BiunitaryConnection.largeAlg`: the large string algebra, made of these
  strings.
* `Published2.Paragroup.BiunitaryConnection.amp`: the products of cells between two paths.
-/

open Matrix

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- The graph of the large string algebra of a connection from `K` to `L`: the graph `L`, with an edge
from `⋆` to a vertex of `L` for every edge from `⋆` to a vertex of `K` that is followed by a vertical
edge. So its paths run from `⋆` to a vertex of `K`, then down a vertical edge, and then in `L`.

See more: asaeda-haagerup-exotic-subfactors p.15
See more: jones-penneys-embedding-theorem-finite p.14 -/
def large : StringGraph W where
  toWeightedGraph := L
  Start c := Σ a, K.Start a × α.Edge a c
  finite_start := by
    have := K.finite_start
    have (a : V) : Finite (K.Start a) := .of_injective (Sigma.mk a) sigma_mk_injective
    infer_instance
  nonempty_start := by
    obtain ⟨a, s⟩ := K.nonempty_start
    by_contra h
    have h0 (c : W) : IsEmpty (α.Edge a c) := ⟨fun m => h ⟨c, a, s, m⟩⟩
    have h1 := α.sum_lower a
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h1
    exact (mul_pos α.dim_pos (K.weight_pos a)).ne h1

/-- The *large string algebra* of a connection from `K` to `L`. It is spanned by the pairs of paths of
the same length that go from `⋆` to a vertex of `K`, down a vertical edge and then in `L` to a common
end, and every pair is the sum of its prolongations by one edge.

See more: asaeda-haagerup-exotic-subfactors p.15
Convention: this is the algebra before its completion to a von Neumann algebra; `⋆` stands outside `K`, and a single edge from it gives the paths of the source, which start at a vertex of `K`. -/
abbrev largeAlg : Type := α.large.Alg

open Classical in
/-- The amplitudes of a connection from `K` to `L` between paths with `n` edges: the matrix whose
rows are the paths from `⋆` to `d` that go down a vertical edge at once and then run in `L`, and
whose columns are the paths to `d` that run in `K` and then go down a vertical edge. An entry is the
sum, over all ways to fill the strip between the two paths with vertical edges, of the products of
the values of the `n` cells; it is zero when the two paths leave `⋆` by different edges.

See more: asaeda-haagerup-exotic-subfactors p.15
See more: asaeda-haagerup-exotic-subfactors p.17 -/
noncomputable def amp : ∀ (n : ℕ) (d : W),
    Matrix (α.large.Path n d) (Σ b, K.Path n b × α.Edge b d) ℂ
  | 0, _ => of fun
    | .start s, x => if x = ⟨s.1, .start s.2.1, s.2.2⟩ then 1 else 0
  | n + 1, _ => of fun
    | .snoc l q, ⟨_, .snoc k p, j⟩ => ∑ m : α.Edge k.source l.source,
        amp n l.source q ⟨k.source, p, m⟩ * α.value k.index m j l.index

end Published2.Paragroup.BiunitaryConnection
