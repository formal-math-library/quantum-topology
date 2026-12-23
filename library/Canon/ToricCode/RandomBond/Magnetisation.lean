import Canon.ToricCode.RandomBond

/-!
# The magnetisation of the random-bond Ising model

The order parameter of the random-bond Ising model on the `L × L` square lattice on the torus, with
spins on the faces: the mean squared magnetisation per site.  It stays away from zero in the
ferromagnetic phase and tends to zero in the disordered phase.

## Main definitions

* `ComparisonTheorems.RandomBond.thermalMean`: the thermal mean of a function of the spins.
* `ComparisonTheorems.RandomBond.meanSquaredMagnetisation`: the mean squared magnetisation per site.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

namespace ComparisonTheorems.RandomBond

variable (L : ℕ) [NeZero L]

/-- The thermal mean `⟨A⟩` of a function `A` of the spins, for the coupling `β` and the bond signs
`τ`: every configuration `σ` of the spins on the faces has the weight `exp (β ∑ τ e σ f σ g)`, where
`f` and `g` are the faces on the two sides of the edge `e`. -/
noncomputable def thermalMean (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ)
    (A : (ZMod L × ZMod L → ℤˣ) → ℝ) : ℝ :=
  (∑ σ, A σ * Real.exp (β * ∑ e, (((τ e * σ (ToricCode.edgeFaces L e).1 *
    σ (ToricCode.edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ))) / ToricCode.randomBondPartition L β τ

/-- The **mean squared magnetisation per site** `m²` of the random-bond Ising model on the `L × L`
torus, for the coupling `β` and the probability `p` of a negative bond: the correlation `⟨σ i σ j⟩`
of the spins on two faces, averaged over independent bonds that are negative with probability `p`,
summed over all ordered pairs of faces `i`, `j` and divided by the square of the number `N = L ^ 2`
of faces.

See more: dklp-topological-quantum-memory p.24
Convention: the spins sit on the faces of the lattice, the sites of its dual; the pairs with `i = j` are counted; the coupling and the probability are independent arguments, and the Nishimori line is the case `β = nishimoriCoupling p`; the sum over the bonds is a mean for `0 ≤ p ≤ 1`. -/
noncomputable def meanSquaredMagnetisation (β p : ℝ) : ℝ :=
  (∑ i : ZMod L × ZMod L, ∑ j : ZMod L × ZMod L, ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
    ToricCode.bernoulliWeight p c *
      thermalMean L β (ToricCode.bondSigns L c) fun σ => ((σ i * σ j : ℤˣ) : ℤ)) /
    ((L : ℝ) ^ 2) ^ 2

end ComparisonTheorems.RandomBond
