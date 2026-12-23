/-
The trivalent vertex of the Temperley–Lieb category, and the states of coloured planar trees.
-/
import Canon.Lemmas.TemperleyLieb.Rainbow

/-!
# Trivalent vertices and coloured trees

In a coloured trivalent graph an edge of colour `c` stands for `c` parallel strands. At a vertex the
strands of its three edges are joined without crossings and without turning back, which is possible
in one way when the colours form an admissible triple. A planar tree so becomes a Temperley–Lieb
diagram. With idempotents in its edges it is the skein of the tree, defined in another file.

## Main definitions

* `Published2.TemperleyLieb.fork`: the trivalent vertex with one edge below and two edges above.
* `Published2.TemperleyLieb.ColouredTree c n`: the coloured planar binary trees whose root edge has
  the colour `c` and whose leaves have colours with the sum `n`.
* `Published2.TemperleyLieb.ColouredTree.state`: the diagram of a coloured tree.
* `Published2.TemperleyLieb.ColouredTree.glue`: the diagram of two trees with a common root edge.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB (Diagram)

variable {a b c m n : ℕ}

/-- The **trivalent vertex** with an edge of colour `c` below and edges of the colours `a` and `b`
above, for an admissible triple of colours: the crossingless diagram from `c` to `a + b` points in
which `(a + c - b) / 2` strands link the edges `c` and `a`, `(a + b - c) / 2` strands link `a` and
`b`, and `(b + c - a) / 2` strands link `b` and `c`.

See more: cooke-samuelson-genus-two-skein p.7
See more: freedman-walker-wang p.10
See more: freedman-walker-wang p.11 -/
def fork (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c)) :
    Diagram c (a + b) :=
  have h₁ : (a + c - b) / 2 + 0 + (b + c - a) / 2 = c := by
    obtain ⟨n, hn⟩ := he
    omega
  have h₂ : (a + c - b) / 2 + ((a + b - c) / 2 + (a + b - c) / 2) + (b + c - a) / 2 = a + b := by
    obtain ⟨n, hn⟩ := he
    omega
  cast (congrArg₂ Diagram h₁ h₂)
    (((Diagram.id ((a + c - b) / 2)).tensor (Diagram.rainbowCup ((a + b - c) / 2))).tensor
      (Diagram.id ((b + c - a) / 2)))

/-- The **coloured planar binary trees** with a root edge of colour `c` and leaves whose colours
have the sum `n`: either a single edge, or a trivalent vertex at the end of the root edge which
carries two trees, the colours of its three edges being an admissible triple. Such a tree is dual to
a triangulated polygon with an admissible colouring of its edges.

See more: gilmer-masbaum-integral-lattices-tqft p.7 ; abdiel-frohman-frobenius p.8
Convention: the graph is a planar binary tree with a root, and the colours have no upper bound, which belongs to roots of unity; the triangulated surface is the dual polygon: its triangles are the vertices of the tree, its sides the root and the leaves. -/
inductive ColouredTree : ℕ → ℕ → Type
  | edge (c : ℕ) : ColouredTree c c
  | vertex {a b c m n : ℕ} (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
      (he : Even (a + b + c)) (left : ColouredTree a m) (right : ColouredTree b n) :
      ColouredTree c (m + n)

namespace ColouredTree

/-- The **state of a coloured tree**: the simple diagram with this colouring. Each edge of the tree
is replaced by as many parallel strands as its colour says, which cross the dual edge of the
triangulation, and at the vertices the strands are joined without turning back. It is a diagram from
the strands of the root edge to the strands of the leaves.

See more: abdiel-frohman-frobenius p.8
Convention: the triangulated surface is the polygon dual to the tree, and the diagram consists of arcs between its sides. -/
def state : {c n : ℕ} → ColouredTree c n → Diagram c n
  | _, _, edge c => Diagram.id c
  | _, _, vertex ha hb hc he l r => (fork ha hb hc he).comp (l.state.tensor r.state)

/-- The **state of two coloured trees with a common root edge**: the simple diagram with this
colouring, from the strands of the leaves of the one tree to the strands of the leaves of the other.

See more: abdiel-frohman-frobenius p.8
Convention: as for one tree; the common root edge is dual to a diagonal of the polygon. -/
def glue (s : ColouredTree c m) (t : ColouredTree c n) : Diagram m n :=
  s.state.flip.comp t.state

end ColouredTree

end Published2.TemperleyLieb
