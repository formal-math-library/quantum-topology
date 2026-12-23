/-
The basis webs of a clasped web space: crossingless matchings without U-turns at the clasps.
-/
import Canon.Skein.Spider.TemperleyLieb

/-!
# Crossingless matchings without U-turns

The boundary points of a crossingless matching are grouped into consecutive clasps. The matchings
without an arc that returns to its clasp form the basis of the clasped web space. For three clasps
they are the strands of a trivalent vertex.

## Main definitions

* `Published2.ClaspedWeb.basisWebs ns`: the crossingless matchings of the points of clasps of sizes
  `ns` in which no arc has both ends in one clasp.
-/

namespace Published2.ClaspedWeb

/-- The **basis webs of the clasped web space** with clasps of sizes `n₁, …, n_k`, the set
`B(n₁, …, n_k)`: the crossingless matchings of `n₁ + ⋯ + n_k` points, of which the first `n₁` form
the first clasp, the next `n₂` the second one and so on, in which no arc is a U-turn, that is, has
both ends in one clasp.

See more: kuperberg-spiders p.7
Convention: the sizes of the clasps form a list; a clasp may also be empty. -/
def basisWebs (ns : List ℕ) : Set (Spider.CrossinglessMatching ns.sum) :=
  {w | w.IsClasped ns}

end Published2.ClaspedWeb
