import Canon.Topology.Knot.Concordance.TopologicallySlice
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-- The unit sphere `S³` of `ℝ⁴`. -/
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot

/-- `TopologicallyConcordant K L`: the ordered oriented `m`-component links `K` and `L` in `S³`,
each a map `Fin m × Circle → 𝕊³` (component `i` is `K (i, ·)`, its orientation the direction of
the circle), are topologically concordant. There is one map `c` from `m` cylinders
`Fin m × Circle × [0, 1]` to `S³ × [0, 1]` with `c (i, z, 0) = (K (i, z), 0)` and
`c (i, z, 1) = (L (i, z), 1)`, which meets `S³ × {0, 1}` only at `t = 0` and `t = 1`, and which is
a locally flat embedding relative to the boundary `S³ × {0, 1}` (`IsLocallyFlatEmbedding`). The
cylinder `C_i` is `c '' ({i} ×ˢ univ)`; the `C_i` are disjoint because `c` is injective.

Sign convention: the two ends of the cylinder `C_i` run the same way round it, so that for one of
its two orientations the oriented boundary is `K_i × 0` together with `L_i × 1` reversed. Hence
`c (·, 0) = K` and `c (·, 1) = L` as parametrised maps, and `K × [0, 1]` joins `K` to `K`.
Reversal here is reversal of orientation alone, not the mirror image.

The clause that `c` meets `S³ × {0, 1}` only at the two ends is written out: the cylinders are
properly embedded. The boundary set `S³ × {0, 1}` of `IsLocallyFlatEmbedding` alone would carry
it by invariance of the boundary, which is not proved here.

Off the domain: a non-injective `K` or `L` is concordant to nothing, since an end of an injective
`c` is injective. The two empty links (`m = 0`) are concordant. The case `m = 1` is concordance
of oriented knots.

Not declared here: the mirror image of a link and the topologically slice link. Another notion:
the smooth `Khovanov.Concordant`.

See more: Friedl and Vidussi, A survey of twisted Alexander polynomials, §5, opening (pdf p. 13).
Regime: the topological, locally flat category; no smooth structure is asked.
Catalogue: qt-def-topological-concordance-of-knots. -/
def TopologicallyConcordant {m : ℕ} (K L : Fin m × Circle → 𝕊³) : Prop :=
  ∃ c : Fin m × Circle × unitInterval → 𝕊³ × unitInterval,
    (∀ i z, c (i, z, 0) = (K (i, z), 0)) ∧ (∀ i z, c (i, z, 1) = (L (i, z), 1)) ∧
    (∀ p, ((c p).2 = 0 ∨ (c p).2 = 1) → (p.2.2 = 0 ∨ p.2.2 = 1)) ∧
    IsLocallyFlatEmbedding {x : 𝕊³ × unitInterval | x.2 = 0 ∨ x.2 = 1} c

end Knot
