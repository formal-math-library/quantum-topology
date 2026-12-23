import Canon.Topology.Knot.ColoredJones.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open TensorProduct

namespace ColoredJones

def kashaevEnhancementMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % N then -(halfRoot N : ℂ) else 0

end ColoredJones
