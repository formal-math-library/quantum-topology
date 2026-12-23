/-
The principal graphs of the subfactors of quantum `su(3)`.
-/
import Canon.PrincipalGraph.Pointed

/-!
# The principal graph of `su(3)` at level `k`

The simple representations of `su(3)` at level `k` are labelled by the pairs `(a, b)` of Dynkin
labels with `a + b ≤ k`. The tensor product of `(a, b)` with the representation `V = (1, 0)` of
dimension three is the sum of `(a + 1, b)`, `(a - 1, b + 1)` and `(a, b - 1)`, as far as these are
labels of level `k`, and it raises the triality `a + 2 b` modulo `3` by one. So the subfactor that
`V` gives rise to has the labels of triality `0` as even vertices of its principal graph and those
of triality `1` as odd ones.

## Main definitions

* `Published2.SuThree.Vertex k`: the labels of level `k` with triality `0` or `1`.
* `Published2.SuThree.principalGraph k`: the principal graph.
-/

namespace Published2.SuThree

/-- The vertices of the principal graph of `su(3)` at level `k`: the pairs `(a, b)` of Dynkin labels
with `a + b ≤ k` whose triality `a + 2 b` modulo `3` is `0` or `1`.

See more: standard notion (Evans and Pugh, SU(3)-Goodman-de la Harpe-Jones subfactors and the realisation of
SU(3) modular invariants, arXiv:0906.4252, §4, after Lemma 4.8, and text at Figure 1) -/
abbrev Vertex (k : ℕ) : Type :=
  {l : Fin (k + 1) × Fin (k + 1) // l.1.val + l.2.val ≤ k ∧ (l.1.val + 2 * l.2.val) % 3 ≤ 1}

/-- The **principal graph of the subfactor of `su(3)` at level `k`**, given by the representation of
dimension three: a label `(a, b)` of triality `0` is joined to those of the labels `(a + 1, b)`,
`(a - 1, b + 1)` and `(a, b - 1)` that are vertices, and the distinguished vertex is `(0, 0)`.

See more: amp-classification-subfactors-index p.75
Convention: the page shows the graph for `k = 4`; the rule for every `k ≥ 1` is the fusion rule of the representation `(1, 0)`. At `k = 0` this is no label, and the graph is a single vertex. -/
def principalGraph (k : ℕ) : PointedGraph (Vertex k) :=
  PointedGraph.ofSimpleGraph
    (SimpleGraph.fromRel fun l m : Vertex k =>
      (m.1.1.val = l.1.1.val + 1 ∧ m.1.2.val = l.1.2.val) ∨
        (m.1.1.val + 1 = l.1.1.val ∧ m.1.2.val = l.1.2.val + 1) ∨
        (m.1.1.val = l.1.1.val ∧ m.1.2.val + 1 = l.1.2.val))
    ⟨(0, 0), by simp⟩

end Published2.SuThree
