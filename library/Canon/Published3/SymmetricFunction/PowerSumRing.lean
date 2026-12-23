/-
The ring of symmetric functions as the polynomial ring in the power sums.
-/
import Canon.Lemmas.Links3.SymmetricFunction.PowerSum
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# Symmetric functions as polynomials in the power sums

Over a ring `K` that contains the rational numbers, for example a field of characteristic zero, the
ring of symmetric functions `Λ` is the polynomial ring in the power sums `p₁, p₂, …`.

## Main definitions

* `Published3.powerSumEquiv K`: the isomorphism of `K[p₁, p₂, …]` with the ring of symmetric
  functions.
* `Published3.schurPowerSumBasis K`: the Schur functions as a basis of `K[p₁, p₂, …]`.
-/

noncomputable section

namespace Published3

open SymmetricFunction MvPolynomial

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The isomorphism `K[p₁, p₂, …] ≅ Λ` of the polynomial ring in countably many variables with the
ring of symmetric functions over a ring `K` that contains the rational numbers: it sends the
variables to the power sums.

See more: gorsky-negut-refined-knot-invariants p.5
Convention: the variable with index `m` stands for `p_(m+1)`; symmetric functions are polynomials in the complete functions, as for `SymmetricFunction.complete`. -/
def powerSumEquiv : MvPolynomial ℕ K ≃ₐ[K] MvPolynomial ℕ K :=
  AlgEquiv.ofAlgHom (aeval fun m => powerSum K (m + 1))
    (aeval fun m => completeOfPowerSum (fun k => X (k - 1)) (m + 1))
    (ofPowerSums_comp_toPowerSums K) (toPowerSums_comp_ofPowerSums K)

/-- The basis of `K[p₁, p₂, …]` formed by the Schur functions, written as polynomials in the power
sums and indexed by the Young diagrams, for a ring `K` that contains the rational numbers.

See more: gorsky-negut-refined-knot-invariants p.5
Convention: the variable with index `m` stands for `p_(m+1)`. -/
def schurPowerSumBasis : Module.Basis YoungDiagram K (MvPolynomial ℕ K) :=
  (schurBasis K).map (powerSumEquiv K).symm.toLinearEquiv

end Published3
