import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix
import Canon.Topology.Knot.Braid
import Mathlib.LinearAlgebra.Matrix.Trace

namespace GeometricBraid

abbrev LongKnotColoring {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (_h : ∀ j, Equiv.Perm.SameCycle (ofWord w).perm 0 j) : Type :=
  Fin w.length → ℕ

end GeometricBraid
