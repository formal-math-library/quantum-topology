/-
Linear dilatation and quasiconformal maps of metric spaces.
-/
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Linear dilatation and quasiconformal maps

The linear dilatation of a map `f` at a point `p` compares, on small spheres about `p`, the
greatest and the least distance from `f p` of the image of the sphere.  A homeomorphism is
quasiconformal when its dilatation is bounded, and `K`-quasiconformal when moreover it is at most
`K` almost everywhere.

## Main definitions

* `Quasiconformal.linearDilatation f p`
* `Quasiconformal.IsQuasiconformal f`
* `Quasiconformal.IsQuasiconformalWith f K μ`
-/

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Quasiconformal

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The linear dilatation `H_f(p)` of the map `f` at the point `p`: the upper limit, as the
radius `s` tends to `0` from above, of the quotient of the supremum by the infimum of the
distances `d(f p, f q)` over the points `q` with `d(p, q) = s`.

See more: standard textbooks
Convention: supremum, infimum and quotient are taken in the extended nonnegative reals, 0 and ∞ included; over an empty sphere they are 0, ∞ and 0, and 0 / 0 = 0; defined for every map of extended metric spaces, meant for homeomorphisms. -/
def linearDilatation (f : X → Y) (p : X) : ℝ≥0∞ :=
  limsup (fun s : ℝ => (⨆ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)) /
    ⨅ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)) (𝓝[>] 0)

/-- The map `f` is quasiconformal: it is a homeomorphism, and its linear dilatation is bounded
above by one real number at all points.

See more: standard textbooks -/
def IsQuasiconformal (f : X → Y) : Prop :=
  IsHomeomorph f ∧ ∃ C : ℝ, ∀ p, linearDilatation f p ≤ ENNReal.ofReal C

/-- The map `f` is `K`-quasiconformal for the measure `μ`: it is quasiconformal and, at almost
every point for `μ`, its linear dilatation is at most the real number `K`.

See more: standard textbooks
Convention: the measure is named because it depends on the space (Lebesgue measure on open subsets of Euclidean space, Hausdorff measure on spheres). -/
def IsQuasiconformalWith [MeasurableSpace X] (f : X → Y) (K : ℝ) (μ : Measure X) : Prop :=
  IsQuasiconformal f ∧
    ∀ᵐ p ∂μ, linearDilatation f p ≠ ∞ ∧ (linearDilatation f p).toReal ≤ K

end Quasiconformal
