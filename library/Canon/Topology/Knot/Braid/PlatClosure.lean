import Canon.Topology.Knot.Braid

namespace GeometricBraid

/-- The plat closure of a braid `β` on `2 * n` strands: the set of points `((x, y), h)` of
`(ℝ × ℝ) × ℝ` swept by the strands of `β`, strand `j` at height `t` being
`(β.strand j t, t)`, together with, for each pair `i < n`, the tent
`((2i + s, 0), 1 + (1/2 − |s − 1/2|))` and the cup `((2i + s, 0), −(1/2 − |s − 1/2|))`,
`s ∈ [0, 1]`. The tent joins the top pegs `2i` and `2i + 1` above the top bar (height `1`), with
its apex at height `3/2`; the cup joins the bottom pegs `2i` and `2i + 1` below the bottom bar
(height `0`), with its low point at height `−1/2`. Both lie in the plane `y = 0`.

The arcs. The sources say only that pairs of strands are connected; the source fixes no arc.
Here the arcs are tents over the pairs: piecewise-linear curves with corners at the apex and at
the pegs.

The pegs and the pairing. Peg `j` sits at `(j, 0)` on both bars. Pegs `2i` and `2i + 1` are
joined, counting from `0` at the leftmost peg. This matches the pairing of adjacent pegs in
Aharonov–Jones–Landau (p. 8). It also matches the pairing of Aharonov–Arad (The BQP-hardness of
approximating the Jones polynomial, §2.2, p. 12), whose pegs are numbered from `1`: its odd peg
`2i + 1` is the peg `2i` here.

The strands. A strand is a continuous path parametrised by height, as in `GeometricBraid`. The
clause (4) of Aharonov–Jones–Landau (p. 5), that the tangent vector of every strand always has a
non-zero downward component, is dropped. The height parametrisation keeps its monotonicity;
only smoothness is lost. The strands run upward here and downward in the first source; top and
bottom are closed alike, so this changes nothing in the set.

Orientation. None is fixed. Aharonov–Arad (p. 16) discuss how an orientation enters the Jones
polynomial, and note that the combination they use does not depend on the choice.

No strands. For `n = 0` the value is the empty set: the empty link, a true value. This is a
departure: Aharonov–Arad's definition of a link (p. 12) excludes it, so the empty set, a link
with no component in the library's sense, is not a link of theirs. The first source does not
exclude `n = 0`.

Crossings. The closure itself involves no crossing choice: it takes the strands of `β` as they
are. The library's letter `generator i true` carries the strand from position `i` over to
position `i + 1`, the strands running upward and the diagram seen from `y = −∞`. Aharonov–Arad
(p. 12) describe in words which strand crosses over which in `σ_i`. They do not say in words
whether their arrows run upward or downward, and their Figure 4 shows only the peg numbers and
the caption. The first source's picture of its `σ_i` stands on none of the pages quoted. Which
library letter is `σ_i` of either source is therefore not settled here. Read with upward arrows,
their `σ_i` would be the library's `generator (i - 1) false`; read with downward arrows,
`generator (i - 1) true`. Neither reading is asserted as the sources' letter.

Order of words. Aharonov–Arad (p. 11) place `b₁` above `b₂` in the product `b₁b₂`, so that the
first letter of a product stands at the top. `GeometricBraid.ofWord` puts its first letter at
the bottom (heights `0` to `1/2`). A word of the second source is therefore read here in the
reverse order. The first source's product is on none of the pages quoted.

Not claimed: that the set is a link (an embedding of finitely many circles), nor its number of
components; that it is tame; any Jones value; that isotopic braids give isotopic closures, so
no plat closure of an element of the braid group `B_{2n}` is declared; that other choices of
unknotted, pairwise disjoint arcs give an isotopic link. It is not stated here.
See more: Aharonov–Jones–Landau, A polynomial quantum algorithm for approximating the Jones
polynomial, Definition 2.7 (p. 8).
Catalogue: qt-con-plat-closure-of-a-braid. -/
def platClosure {n : ℕ} (β : GeometricBraid (2 * n)) : Set ((ℝ × ℝ) × ℝ) :=
  {p | ∃ (j : Fin (2 * n)) (t : unitInterval), p = (β.strand j t, (t : ℝ))} ∪
    {p | ∃ (i : ℕ) (s : ℝ), i < n ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      p = ((2 * (i : ℝ) + s, 0), 1 + (1 / 2 - |s - 1 / 2|))} ∪
    {p | ∃ (i : ℕ) (s : ℝ), i < n ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      p = ((2 * (i : ℝ) + s, 0), -(1 / 2 - |s - 1 / 2|))}

end GeometricBraid
