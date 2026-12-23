import Canon.Hecke.Wenzl.Diagram
import Canon.Published.Young.StandardTableau

/-!
# Admissible standard tableaux

A standard tableau can be built up cell by cell, in the order of the numbers of its cells. It is
admissible for `(k, r)` if all diagrams on the way have at most `k` rows and their first row
exceeds their `k`-th row by at most `r - k`. These tableaux index a basis of the simple modules of
the Hecke algebras of type `A` at a root of unity of order `r`.

## Main definitions

* `Published.Young.truncatedShape t j`: the shape of the standard tableau `t` after the removal of
  the cells with the numbers `j`, `j + 1`, ….
* `Published.Young.IsAdmissible k r t`: the standard tableau `t` is `(k, r)`-admissible.
* `Published.Young.AdmissibleTableau k r μ n`: the `(k, r)`-admissible standard tableaux of shape
  `μ` with `n` cells.
-/

namespace Published.Young

variable {μ : YoungDiagram} {n : ℕ}

/-- The shape that remains of a standard tableau `t` after the removal of all cells whose number is
`j` or more: the Young diagram of the cells with the numbers `0, …, j - 1`. -/
def truncatedShape (t : StandardTableau μ.cells n) (j : ℕ) : YoungDiagram where
  cells := ({c | (t.1 c : ℕ) < j} : Finset μ.cells).map (Function.Embedding.subtype _)
  isLowerSet := by
    intro c d hdc hc
    simp only [Finset.coe_map, Function.Embedding.subtype_apply, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨⟨c, hcμ⟩, hcj, rfl⟩ := hc
    have hd : d ∈ μ.cells := μ.isLowerSet hdc hcμ
    have he : (d.1, c.2) ∈ μ.cells := μ.isLowerSet (show (d.1, c.2) ≤ c from ⟨hdc.1, le_rfl⟩) hcμ
    have h1 : t.1 ⟨d, hd⟩ ≤ t.1 ⟨(d.1, c.2), he⟩ := by
      rcases hdc.2.eq_or_lt with h | h
      · exact le_of_eq (congrArg t.1 (Subtype.ext (Prod.ext rfl h)))
      · exact (t.2.1 ⟨d, hd⟩ ⟨(d.1, c.2), he⟩ rfl h).le
    have h2 : t.1 ⟨(d.1, c.2), he⟩ ≤ t.1 ⟨c, hcμ⟩ := by
      rcases hdc.1.eq_or_lt with h | h
      · exact le_of_eq (congrArg t.1 (Subtype.ext (Prod.ext h rfl)))
      · exact (t.2.2 ⟨(d.1, c.2), he⟩ ⟨c, hcμ⟩ rfl h).le
    exact ⟨⟨d, hd⟩, lt_of_le_of_lt (Fin.le_def.1 (h1.trans h2)) hcj, rfl⟩

/-- A standard tableau `t` is `(k, r)`-*admissible* if it stays within the `(k, r)`-diagrams when
it is built up cell by cell: for every `j ≤ n` the shape of the cells with the numbers
`0, …, j - 1` is a `(k, r)`-diagram, which has at most `k` rows and a first row that exceeds the
`k`-th one by at most `r - k`. -/
def IsAdmissible (k r : ℕ) (t : StandardTableau μ.cells n) : Prop :=
  ∀ j ≤ n, (truncatedShape t j).IsWenzlDiagram k r

instance (k r : ℕ) (t : StandardTableau μ.cells n) : Decidable (IsAdmissible k r t) :=
  inferInstanceAs (Decidable (∀ j ≤ n, _ ∧ _))

/-- The `(k, r)`-*admissible standard tableaux* of shape `μ` with `n` cells: the standard tableaux
that stay within the `(k, r)`-diagrams when they are built up cell by cell, in the order of their
numbers. They are the paths from the empty diagram to `μ` in the graph of the `(k, r)`-diagrams.
There are none unless `μ` is a `(k, r)`-diagram with `n` cells.

See more: flw-two-eigenvalue-problem p.9
Convention: the numbers of the cells start at 0; the shape of the whole tableau has to be a `(k, r)`-diagram, which is true in the source, where all shapes are. -/
abbrev AdmissibleTableau (k r : ℕ) (μ : YoungDiagram) (n : ℕ) : Type :=
  {t : StandardTableau μ.cells n // IsAdmissible k r t}

end Published.Young
