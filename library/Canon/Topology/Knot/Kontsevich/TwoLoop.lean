import Canon.Topology.Knot.Kontsevich.Morse


noncomputable section

namespace ParametrizedKnot

def descendingCount (f : ParametrizedKnot) {m : ℕ} (P : Fin m → ℝ × ℝ) : ℕ :=
  ∑ j, ((if deriv f.height (P j).1 < 0 then 1 else 0) +
    if deriv f.height (P j).2 < 0 then 1 else 0)

end ParametrizedKnot
