import Canon.YangLee.StringNet

/-!
# Ground states of the golden string-net models

The ground states of the Fibonacci and Yang-Lee string-net models on a torus are the states without
flux.  The definition does not ask the Hamiltonian to be Hermitian, which it is not in the Yang-Lee
model.

## Main definitions

* `groundSpace L s`: the space of ground states on the torus of `L × L` hexagons.
-/

noncomputable section

namespace Published.StringNet

open YangLee.StringNet

/-- The space of ground states of the string-net model with parameter `s` on the honeycomb torus of
`L × L` plaquettes: the states with trivial flux through every plaquette `p`, those with
`B_p ψ = ψ`.

See more: fghttw-galois-conjugates-topological p.6 -/
def groundSpace (L : ℕ) [NeZero L] (s : ℂ) : Submodule ℂ (EuclideanSpace ℂ (Labelling L)) :=
  ⨅ p : ZMod L × ZMod L, LinearMap.ker (1 - plaquetteOperator s p)

end Published.StringNet

end
