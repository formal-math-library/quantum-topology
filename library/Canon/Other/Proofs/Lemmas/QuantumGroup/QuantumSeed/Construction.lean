import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame.FractionRing

/-!
# The quantum seed of a compatible pair

A compatible pair of matrices gives a quantum seed in the skew field of fractions of the based
quantum torus of its compatibility matrix.
-/

namespace Canon.QuantumSeed

open BasedQuantumTorus

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] [IsDomain k]

/-- The quantum seed of a compatible pair in the fraction field of its quantum torus. -/
noncomputable def ofCompatible (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (hB : ∀ i j : ex, B i j = -B j i) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hc : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧
      ∀ (i : ι) (j : ex), (Λ * B) i j = if i = j then d i else 0) :
    QuantumSeed v (FractionRing v Λ) ex where
  B := B
  Λ := Λ
  M := (ToricFrame.ofMatrix v Λ hΛ).M
  B_skew := hB
  Λ_skew := hΛ
  compatible := hc
  M_mul := (ToricFrame.ofMatrix v Λ hΛ).M_mul
  linearIndependent_M := (ToricFrame.ofMatrix v Λ hΛ).linearIndependent_M
  exists_fraction := (ToricFrame.ofMatrix v Λ hΛ).exists_fraction

end Canon.QuantumSeed
