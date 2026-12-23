import Canon.ToricCode.NoisyMemory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Perfect syndromes and the random-bond Ising model

With perfectly measured syndromes the two kinds of errors of the toric code are decoded
separately, and the probability of a homology class of errors with given syndrome is the
partition function of the random-bond Ising model on the dual lattice, taken on the Nishimori
line. This file defines both sides: decoders with their failure probability and threshold, and
the Ising model with its domain-wall free energy and critical point.

Here an error chain `x` has syndrome its boundary and is corrected up to boundaries of faces; an
error chain `z` has syndrome its coboundary and is corrected up to coboundaries of vertices.

## Main definitions

* `ToricCode.IsPerfectSyndromeDecoder`: pairs of decoders.
* `ToricCode.DecoderPair`: the type of such pairs.
* `ToricCode.perfectSyndromeFailureProbability`: the probability that such a pair fails.
* `ToricCode.IsMaximumLikelihoodDecoder`: decoders choosing a most probable class.
* `ToricCode.optimalFailureProbability`: the least failure probability.
* `ToricCode.randomBondPartition`: the partition function of the random-bond Ising model.
* `ToricCode.nishimoriCoupling`: the coupling on the Nishimori line.
* `ToricCode.domainWallFreeEnergy`: the free energy cost of a domain wall around the torus.
* `ToricCode.IsDomainWallOrdered`: the cost of the cheapest wall diverges.
* `ToricCode.optimalThreshold`, `ToricCode.nishimoriCriticalPoint`: the two critical values.
-/

namespace ToricCode

open CombinatorialMapB Filter Topology

variable (L : ℕ) [NeZero L]

/-- A decoder for perfectly measured syndromes: a function `DX` from chains of vertices and a
function `DZ` from chains of faces to chains of edges, such that `DX` gives every boundary a
chain with that boundary and `DZ` every coboundary a chain with that coboundary.

See more: dklp-topological-quantum-memory p.9
Convention: the first map decodes the chain on the lattice, seen by its boundary at the vertices (phase flips, under star operators), the second the chain on the dual lattice, seen by the coboundary at the faces (bit flips); values off the attainable syndromes are arbitrary. -/
def IsPerfectSyndromeDecoder
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) : Prop :=
  (∀ e, (squareTorus L).boundary (DX ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e) ∧
    ∀ e, (squareTorus L).dual.boundary (DZ ((squareTorus L).dual.boundary e)) =
      (squareTorus L).dual.boundary e

/-- A **decoder for perfectly measured syndromes** as one object: a pair of recovery maps on the
`L × L` square lattice on the torus, each taking a set of defect sites, given as a function from
`(ℤ/L)²` to the integers modulo 2, to a chain of the `2 L²` edges, that answers the syndrome of
every chain of errors with a chain of the same boundary, so that all defects are removed. The
first map works on the lattice, whose sites are the vertices, the second on the dual lattice,
whose sites are the faces.

See more: dklp-topological-quantum-memory p.9
Convention: the law is `ToricCode.IsPerfectSyndromeDecoder`, so the values on sets of sites that are no syndrome are arbitrary; a face is named by its lower left corner. -/
abbrev DecoderPair (L : ℕ) [NeZero L] : Type :=
  {D : ((ZMod L × ZMod L → ZMod 2) → ZMod L × ZMod L × Fin 2 → ZMod 2) ×
      ((ZMod L × ZMod L → ZMod 2) → ZMod L × ZMod L × Fin 2 → ZMod 2) //
    IsPerfectSyndromeDecoder L D.1 D.2}

open scoped Classical in
/-- The probability that the pair `(DX, DZ)` fails on independent error chains `E = (E_X, E_Z)`
with probability `p` for each edge: it succeeds when `E_X + DX (∂ E_X)` is a sum of boundaries of
faces and `E_Z + DZ (δ E_Z)` a sum of coboundaries of vertices.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.9 ; dklp-topological-quantum-memory p.16
Convention: bit flips and phase flips are independent, each with probability p (p.16), and each has its own recovery; success needs both to be homologically correct, as the stored state needs; the sum is a probability for 0 ≤ p ≤ 1. -/
noncomputable def perfectSyndromeFailureProbability (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) : ℝ :=
  ∑ E : EdgeChain L × EdgeChain L
    with ¬(E.1 + DX ((squareTorus L).boundary E.1) ∈ (squareTorus L).boundaries ∧
      E.2 + DZ ((squareTorus L).dual.boundary E.2) ∈ (squareTorus L).dual.boundaries),
    bernoulliWeight p E.1 * bernoulliWeight p E.2

open scoped Classical in
/-- The probability of the class of the chain `c` modulo the subspace `B`, under independent
errors with probability `p` on each edge. -/
noncomputable def classWeight (p : ℝ)
    (B : Submodule (ZMod 2) (EdgeChain L))
    (c : EdgeChain L) : ℝ :=
  ∑ e : EdgeChain L with e + c ∈ B, bernoulliWeight p e

/-- A maximum-likelihood decoder at the error probability `p`: a decoder for perfectly measured
syndromes whose answer to each attainable syndrome lies in a most probable homology class among
the chains with that syndrome.

See more: dklp-topological-quantum-memory p.19
Convention: ties between equally probable classes may be broken in any way. -/
def IsMaximumLikelihoodDecoder (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) : Prop :=
  IsPerfectSyndromeDecoder L DX DZ ∧
    (∀ e, classWeight L p (squareTorus L).boundaries e ≤
      classWeight L p (squareTorus L).boundaries (DX ((squareTorus L).boundary e))) ∧
    ∀ e, classWeight L p (squareTorus L).dual.boundaries e ≤
      classWeight L p (squareTorus L).dual.boundaries (DZ ((squareTorus L).dual.boundary e))

/-- The least failure probability of a decoder for perfectly measured syndromes at the error
probability `p`, the smallest value over the finitely many decoders.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.16
Convention: the error model of p.16, independent bit and phase flips each with probability p; failure is that of both recoveries together (either one damages the stored state), not of one chain alone; the infimum is taken for every real p and is attained. -/
noncomputable def optimalFailureProbability (p : ℝ) : ℝ :=
  sInf {r | ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
    perfectSyndromeFailureProbability L p DX DZ = r}

/-- The two faces that an edge separates: the face `(x, y)` and the one below it for the
horizontal edge `(x, y, 0)`, the face `(x, y)` and the one to its left for the vertical edge
`(x, y, 1)`. -/
def edgeFaces : ZMod L × ZMod L × Fin 2 → (ZMod L × ZMod L) × (ZMod L × ZMod L)
  | (x, y, 0) => ((x, y), (x, y - 1))
  | (x, y, 1) => ((x, y), (x - 1, y))

/-- The partition function `Z(β, τ)` of the random-bond Ising model with spins `σ f = ±1` on the
faces and bond signs `τ e = ±1` on the edges: the sum over spin configurations of
`exp (β ∑ τ e σ f σ g)`, where `f` and `g` are the faces on the two sides of the edge `e`.

See more: dklp-topological-quantum-memory p.21
Convention: the spins sit on the faces of the lattice, the sites of its dual; every configuration is counted, so a global flip gives a second equal term. -/
noncomputable def randomBondPartition (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) : ℝ :=
  ∑ σ : ZMod L × ZMod L → ℤˣ,
    Real.exp (β * ∑ e, (((τ e * σ (edgeFaces L e).1 * σ (edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ))

/-- The coupling `β` of the Nishimori line at the probability `p` of a negative bond, determined
by `exp (-2 β) = p / (1 - p)`.

See more: dklp-topological-quantum-memory p.21
Convention: the closed form log ((1 - p) / p) / 2 is kept for every real p; the line is defined for 0 < p < 1. -/
noncomputable def nishimoriCoupling (p : ℝ) : ℝ :=
  Real.log ((1 - p) / p) / 2

/-- The bond signs of a chain: `-1` on the edges of the chain and `1` elsewhere. -/
def bondSigns (c : EdgeChain L) : ZMod L × ZMod L × Fin 2 → ℤˣ :=
  fun e => if c e = 0 then 1 else -1

/-- The cycle of the horizontal edges `(x, 0, 0)`, winding once horizontally. -/
def horizontalCycle : EdgeChain L :=
  fun e => if e.2 = (0, 0) then 1 else 0

/-- The cycle of the vertical edges `(0, y, 1)`, winding once vertically. -/
def verticalCycle : EdgeChain L :=
  fun e => if e.1 = 0 ∧ e.2.2 = 1 then 1 else 0

/-- The free energy cost of a domain wall on the Nishimori line along the cycle `z`:
`log Z(τ) - log Z(τ')`, where `τ'` is `τ` with the signs reversed on the edges of `z`.

See more: dklp-topological-quantum-memory p.24
Convention: the same formula is kept for chains that are not cycles and for p outside (0, 1). -/
noncomputable def domainWallFreeEnergy (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ)
    (z : EdgeChain L) : ℝ :=
  Real.log (randomBondPartition L (nishimoriCoupling p) τ) -
    Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z))

/-- The least cost of a domain wall in the three nontrivial homology classes of the torus,
represented by the straight horizontal and vertical cycles through the origin and their sum. -/
noncomputable def cheapestDomainWall (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) : ℝ :=
  min (domainWallFreeEnergy L p τ (horizontalCycle L))
    (min (domainWallFreeEnergy L p τ (verticalCycle L))
      (domainWallFreeEnergy L p τ (horizontalCycle L + verticalCycle L)))

open scoped Classical in
/-- The random-bond Ising model has domain-wall order at `p` on the Nishimori line, where
`0 ≤ p ≤ 1`: when the bonds are independently negative with probability `p`, the free energy cost of
the cheapest domain wall around the torus, taken at the coupling of the line at `p`, diverges as the
size of the torus grows.  It diverges both on average over the bonds and in probability: for every
real `M` the average cost exceeds `M` on all large tori, and the probability that the cost exceeds
`M` tends to `1`, so that the nontrivial homology classes become negligible.  At the two ends of the
line, `p = 0` and `p = 1`, the temperature is zero and no bond is frustrated, and the model is
ordered.

Order is measured here by the cost of a domain wall round the torus.  Strictly, the source (p. 24)
tells the phases apart by the spins.  Between `0` and `1 / 2`, except perhaps at the critical point,
this is the same order: the model is ordered exactly when its mean squared magnetisation per site
tends to a nonzero constant as the torus grows
(`AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_exists_tendsto`), and exactly when the correlation
of two spins does not tend to zero as their distance grows
(`AdditionalLemmas.RandomBond.isDomainWallOrdered_iff_not_correlationsDecay`).  For every `p` between `0`
and `1` the model is ordered exactly when the nontrivial classes of errors are negligible, the
criterion of p. 19 and p. 23 (`ToricCode.isNishimoriOrdered_iff_nontrivialCycles`).

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.23 ; dklp-topological-quantum-memory p.24
Convention: order is the divergence of the cost of the cheapest wall, on average (p.24) and in probability, so that nontrivial classes become negligible (p.19, p.23); between 0 and 1/2, off the critical p, it is the order of the spins of p.24 (isNishimoriOrdered_iff_exists_tendsto). The coupling is finite for 0 < p < 1; p = 0, 1 are ordered, p < 0 and p > 1 are not; sizes n + 2 give all L ≥ 2. -/
def IsDomainWallOrdered (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ (p ∈ Set.Ioo (0 : ℝ) 1 → ∀ M : ℝ,
    (∀ᶠ n : ℕ in atTop, M < ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2,
      bernoulliWeight p c * cheapestDomainWall (n + 2) p (bondSigns (n + 2) c)) ∧
    Tendsto (fun n : ℕ => ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2
      with M < cheapestDomainWall (n + 2) p (bondSigns (n + 2) c), bernoulliWeight p c)
      atTop (𝓝 1))

/-- The former name of `IsDomainWallOrdered`, deprecated: the random-bond Ising model is ordered at
`p` on the Nishimori line in the sense of the domain walls.

Between `0` and `1 / 2` and away from the critical point this is the order of the spins, by which
the source (p. 24) tells the phases apart: the model is ordered exactly when its mean squared
magnetisation per site tends to a nonzero constant as the torus grows
(`AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_exists_tendsto`), and exactly when the correlation
of two spins does not tend to zero as their distance grows
(`AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_not_correlationsDecay`).

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.23 ; dklp-topological-quantum-memory p.24
Convention: order is measured by the cost of the domain walls; between 0 and 1/2, off the critical p, it is the order of the spins of p.24 (isNishimoriOrdered_iff_exists_tendsto). -/
abbrev IsNishimoriOrdered (p : ℝ) : Prop := IsDomainWallOrdered p

/-- The optimal threshold of the toric code with perfectly measured syndromes: the supremum of
the error probabilities in `(0, 1/2)` at which the least failure probability tends to `0` as the
size of the torus grows.

See more: dklp-topological-quantum-memory p.25
Convention: the supremum is 0 if there is no such probability; the tori of sizes n + 2 run through all L ≥ 2. -/
noncomputable def optimalThreshold : ℝ :=
  sSup {p ∈ Set.Ioo (0 : ℝ) (1 / 2) |
    Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0)}

/-- The critical point of the random-bond Ising model on the Nishimori line: the supremum of the
probabilities in `(0, 1/2)` at which it is ordered, where order is measured by the cost of a domain
wall round the torus.  Strictly, the source (p. 24) defines order by spin correlations.  The
critical points of both kinds of order lie between `1 / 256` and `1 / 4`, and they are equal
(`AdditionalLemmas.RandomBond.ferromagneticCriticalPoint_eq`).

See more: dklp-topological-quantum-memory p.25
Convention: the supremum is 0 if the model is ordered at no such probability. -/
noncomputable def nishimoriCriticalPoint : ℝ :=
  sSup {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | IsNishimoriOrdered p}

attribute [deprecated IsDomainWallOrdered] IsNishimoriOrdered

end ToricCode
