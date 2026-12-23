import Mathlib.Algebra.Ring.Defs

/-!
# The edge factor of the Potts model

## Main definition

* `Published3.PottsModel.edgeFactor v s t`: the factor of an edge with ends of the colours `s`, `t`.
-/

namespace Published3.PottsModel

/-- The **Boltzmann factor of an edge** in the Potts model: `1 + v δ(s, t)`, where `v` is the weight
of the edge and `s` and `t` are the colours of its two ends. The partition function of the model on
a graph is the sum over all colourings of the vertices of the product of these factors.

See more: standard notion (Sokal, The multivariate Tutte polynomial (alias Potts model) for graphs and matroids) -/
def edgeFactor {R C : Type*} [Semiring R] [DecidableEq C] (v : R) (s t : C) : R :=
  1 + v * if s = t then 1 else 0

end Published3.PottsModel
