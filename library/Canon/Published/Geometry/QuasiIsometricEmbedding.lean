/-
Quasi-isometric embeddings of metric spaces.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Quasi-isometric embeddings

A map between metric spaces is a quasi-isometric embedding if it changes distances at most by a
bounded factor and a bounded summand.

* `Published.Geometry.IsQuasiIsometricEmbeddingWith L C f`: the map `f` is a quasi-isometric
  embedding with multiplicative constant `L` and additive constant `C`.
* `Published.Geometry.IsQuasiIsometricEmbedding f`: the map `f` is a quasi-isometric embedding with
  some constants.
-/

namespace Published.Geometry

/-- The map `f` between metric spaces is an `(L, C)`-*quasi-isometric embedding*, where `L ≥ 1` is
its multiplicative constant and `C ≥ 0` its additive constant: for any two points `x` and `y`, the
distance of `f x` and `f y` is at least `L⁻¹ d(x, y) - C` and at most `L d(x, y) + C`. The map
need be neither continuous nor injective.

See more: fkp-guts-surfaces-colored p.152
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: standard notion (Aougab, Jitsukawa, Ruane, Quasi-isometric rigidity of the integers: an elementary
primer, arXiv:2601.17929, Definition 2; Forester, Deformation and rigidity of simplicial group
actions on trees, arXiv:math/0107008, Definition 7.1; Diekert, Weiß, Context-Free Groups and
Bass-Serre Theory, arXiv:1307.8297, Definition 5.15)
Convention: the two constants are part of the data, so that `f` is a quasi-isometric embedding if it is one for some `L` and `C`; distances may vanish between distinct points. -/
structure IsQuasiIsometricEmbeddingWith {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L C : ℝ) (f : X → Y) : Prop where
  /-- The multiplicative constant is at least one. -/
  one_le : 1 ≤ L
  /-- The additive constant is not negative. -/
  nonneg : 0 ≤ C
  /-- The map shrinks distances at most by the factor `L` and the summand `C`. -/
  le_dist (x y : X) : L⁻¹ * dist x y - C ≤ dist (f x) (f y)
  /-- The map stretches distances at most by the factor `L` and the summand `C`. -/
  dist_le (x y : X) : dist (f x) (f y) ≤ L * dist x y + C

/-- The map `f` between metric spaces is a *quasi-isometric embedding*: there are constants `L ≥ 1`
and `C ≥ 0` for which it is an `(L, C)`-quasi-isometric embedding.

See more: fkp-guts-surfaces-colored p.152
Convention: distances may vanish between distinct points. -/
def IsQuasiIsometricEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ L C : ℝ, IsQuasiIsometricEmbeddingWith L C f

end Published.Geometry
