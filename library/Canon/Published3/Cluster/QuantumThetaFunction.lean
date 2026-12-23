/-
The quantum theta functions of a quantum seed.
-/
import Canon.Cluster.QuantumSeed
import Canon.Cluster.Scattering.BrokenLine

/-!
# Quantum theta functions of a seed

The quantum scattering diagram of a quantum seed has a theta function for every integer vector, a
sum over broken lines.  When it is a finite sum it is a Laurent polynomial in the cluster variables
of the seed, so an element of the skew field of the seed.

## Main definitions

* `Published3.IsThetaFunction S m x`: the element `x` is the theta function of `m`.
-/

open Cluster

namespace Published3

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The element `x` of the skew field of the quantum seed `S` is the **quantum theta function** of
the tropical point `m`: a quantum scattering diagram `𝔇` of the seed has, at every generic point `Q`
of the positive chamber, the same theta function `θ` for `m`, with finitely many terms, and `x` is
the Laurent polynomial in the cluster variables of the seed with the coefficients of `θ`.  The
quantum parameter of `𝔇` is `v ^ d` for the number `d` with `Λ B = d • (inclusion)`.  For `v = 1` it
is the theta function of Gross, Hacking, Keel and Kontsevich.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: ghkk-canonical-bases-cluster p.40
Convention: the tropical point is given by its coordinates in the seed; one number `d` serves all indices, as for connected seeds; a generic point has coordinates linearly independent over ℚ; any diagram `𝔇` of the seed gives the same theta functions; `v` is the square root of `q`. -/
def IsThetaFunction (S : QuantumSeed v F ex) (m : ι → ℤ) (x : F) : Prop :=
  ∃ (d : ℕ) (𝔇 : ScatteringDiagram S.B k) (θ : (ι → ℤ) →₀ k),
    (∀ (i : ι) (j : ex), (S.Λ * S.B) i j = if i = j then (d : ℤ) else 0) ∧
      𝔇.IsQuantumClusterDiagram (v ^ d) ∧
      (∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q →
        𝔇.quantumTheta (v ^ d) Q m = θ) ∧
      x = Finsupp.linearCombination k S.M θ

end Published3
