import Canon.ToricCode.RandomBond.Magnetisation

/-!
# The ferromagnetic critical point on the Nishimori line

The random-bond Ising model is ferromagnetically ordered when its mean squared magnetisation per
site does not tend to zero as the torus grows.  The ferromagnetic critical point is the supremum of
the probabilities of a negative bond, below `1 / 2`, at which the model on the Nishimori line is
ordered in this sense.

## Main definitions

* `ComparisonTheorems.RandomBond.IsFerromagneticallyOrdered`: the magnetisation does not tend to zero.
* `ComparisonTheorems.RandomBond.ferromagneticCriticalPoint`: the critical point of the magnetisation.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

namespace ComparisonTheorems.RandomBond

open Filter Topology

/-- The random-bond Ising model is **ferromagnetically ordered** for the coupling `β` and the
probability `p` of a negative bond: it is not in the disordered phase, in which the mean squared
magnetisation per site tends to zero as the size `L` of the torus grows.

See more: dklp-topological-quantum-memory p.24
Convention: order is the failure of the limit `0` that marks the disordered phase, and no limit of the magnetisation is asked for; the sizes `n + 2` run through all `L ≥ 2`; the coupling and the probability are independent arguments, and the Nishimori line is the case `β = nishimoriCoupling p`. -/
def IsFerromagneticallyOrdered (β p : ℝ) : Prop :=
  ¬Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) β p) atTop (𝓝 0)

/-- The **ferromagnetic critical point** of the random-bond Ising model on the Nishimori line: the
supremum of the probabilities in `(0, 1 / 2)` at which the model is ferromagnetically ordered.

See more: dklp-topological-quantum-memory p.24 ; dklp-topological-quantum-memory p.25
Convention: the supremum is `0` if the model is ordered at no such probability. -/
noncomputable def ferromagneticCriticalPoint : ℝ :=
  sSup {p ∈ Set.Ioo (0 : ℝ) (1 / 2) |
    IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling p) p}

end ComparisonTheorems.RandomBond
