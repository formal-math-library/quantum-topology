import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.BracketSum
import Canon.Other.Proofs.Manifold.SingularHomology
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The invariant of closed decorated manifolds

A closed decorated cobordism is a decorated cobordism from the empty surface to itself. Its value
is a power of `δ`, for the weight, times `η` to the number of components, `λ` to the first Betti
number and the product of the invariants of the components.

## Main definitions

* `Canon.cgpEta`, `Canon.cgpLambda`, `Canon.cgpDelta`: the normalising constants;
* `Canon.DecoratedCobordism.IsComponentDecomposition`;
* `Canon.DecoratedCobordism.IsZValue`: the invariant `Z` of closed decorated manifolds.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- The constant `η = 1 / (r √r')`, with `r' = r` for odd and `r / 2` for even `r`.

-/
def cgpEta (r : ℕ) : ℂ := 1 / ((r : ℂ) * (Real.sqrt (halfOrder r) : ℂ))

/-- The constant `λ = √r' / r²`, with `r' = r` for odd and `r / 2` for even `r`.

-/
def cgpLambda (r : ℕ) : ℂ := (Real.sqrt (halfOrder r) : ℂ) / (r : ℂ) ^ 2

/-- The constant `δ = λ Δ₊ = q^(-3/2) e^(-i (s + 1) π / 4)`, with `s` the residue of `r` modulo `4`.

-/
def cgpDelta (r : ℕ) : ℂ :=
  qPow r (-(3 / 2)) * Complex.exp (-(Complex.I * ((r % 4 : ℕ) + 1) * Real.pi / 4))

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- The triples `Y i` are the connected components of the closed decorated manifold `C`, included
by the maps `ι i`: these are jointly bijective local diffeomorphisms preserving orientation, the
graphs of the `Y i` make up the graph of `C` and the class of each is pulled back from that of `C`.
-/
def IsComponentDecomposition (C : DecoratedCobordism (DecoratedSurface.empty r)
      (DecoratedSurface.empty r)) {n : ℕ} (Y : Fin n → ColouredTriple r)
    (ι : ∀ i, (Y i).manifold.carrier → C.Carrier) : Prop :=
  (∀ i, ConnectedSpace (Y i).manifold.carrier) ∧
    (∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (ι i)) ∧
    (∀ i, IsOrientationPreserving (Y i).manifold.orientation C.bordism.orientation (ι i)) ∧
    Function.Bijective (fun p : Σ i, (Y i).manifold.carrier ↦ ι p.1 p.2) ∧
    C.graph.image = ⋃ i, ι i '' (Y i).graph.image ∧
    C.graph.couponsAlong id = ⋃ i, (Y i).graph.couponsAlong (ι i) ∧
    C.graph.strandsAlong (collarModel 2) id univ =
      ⋃ i, (Y i).graph.strandsAlong (collarModel 2) (ι i) univ ∧
    ∀ i, ∃ j : C(↥(Y i).graph.imageᶜ, C.Complement), (∀ p, (j p : C.Carrier) = ι i p) ∧
      ∀ z, (Y i).omega z =
        RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 j z)

/-- `z` is the value `Z(M, T, ∅, ω, n) = δ ^ n η ^ b₀ λ ^ b₁ ∏ N(Mᵢ, Tᵢ, ωᵢ)` of a closed
decorated manifold: a product over its connected components, with `b₁` the first Betti number.

-/
def IsZValue (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (z : ℂ) : Prop :=
  ∃ (n : ℕ) (Y : Fin n → ColouredTriple r) (ι : ∀ i, (Y i).manifold.carrier → C.Carrier)
    (x : Fin n → ℂ), C.IsComponentDecomposition Y ι ∧ (∀ i, (Y i).IsExtendedCGPInvariant (x i)) ∧
      z = cgpDelta r ^ C.weight * cgpEta r ^ n *
        cgpLambda r ^ (∑ i, (bettiNumber ℚ 1 (Y i).manifold.carrier).toNat) * ∏ i, x i

end DecoratedCobordism

end Canon

end
