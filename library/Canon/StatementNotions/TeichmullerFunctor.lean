/-
The functor of the Teichmüller TQFT on admissible triangulations.
-/
import Canon.QuantumTeichmuller.TeichmullerTQFT
import Canon.StatementNotions.AdmissibleTriangulation

/-!
# The functor of the Teichmüller TQFT

Andersen and Kashaev ask for a `*`-functor of categroids from admissible leveled shaped
triangulations to tempered distributions that has a given value on one tetrahedron.

## Main definitions

* `StatementNotions.IsTeichmullerFunctor b G`: the assignment `G` is such a functor.
-/

open Filter QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap Topology ComplexConjugate

namespace StatementNotions

open Classical in
/-- The assignment `G` of tempered distributions, in the variables of the boundary faces, to leveled
shaped triangulations is a **`*`-functor** `A ↦ Δ₂(A)` from the admissible ones, those with
`H₂(X - Δ₀(X), ℤ) = 0`, with the value `F_ℏ` on one tetrahedron, where `ℏ = (b + b⁻¹) ^ (-2)`.
Nothing is said about the values on triangulations that are not admissible.  Existence and
uniqueness are a theorem, `StatementNotions.teichmullerTQFT_functor`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.10
See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: existence and uniqueness are the theorem of p.11; the parameters are those of an `ℏ > 0`, `0 < re b` with `b + b⁻¹` real, and nothing is meant by others; `X*` has level `-ℓ`, as conjugation needs; invariance is asked for each generating move; p.9's composition is a gluing of a disjoint union. -/
structure IsTeichmullerFunctor (b : ℂ)
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) :
    Prop where
  /-- One tetrahedron with its four sides in the boundary has the value `F_ℏ`. -/
  apply_tetrahedron (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) :
    Fintype.card X.Tet = 1 → (∀ s, X.partner s = s) →
    ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ
  /-- Based gauge equivalences preserve the value. -/
  eq_of_isBasedGaugeEquivalent (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ) :
    IsAdmissibleTriangulation X → α.IsBasedGaugeEquivalent β ℓ ℓ' → G X β ℓ' = G X α ℓ
  /-- Isomorphisms preserve the value. -/
  apply_of_isIsomorphism (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ)
    (e : X.Tet ≃ Y.Tet) (B : X.BoundaryFace ≃ Y.BoundaryFace) :
    IsAdmissibleTriangulation X → IsAdmissibleTriangulation Y → α.IsIsomorphism β e B →
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)),
      (∀ y, ψ y = φ fun s => y (B s)) → G Y β ℓ ψ = G X α ℓ φ
  /-- Leveled 3-2 moves preserve the value. -/
  apply_of_isThreeTwoMove (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ)
    (B : X.BoundaryFace ≃ Y.BoundaryFace) :
    IsAdmissibleTriangulation X → IsAdmissibleTriangulation Y → α.IsThreeTwoMove β ℓ ℓ' B →
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)),
      (∀ y, ψ y = φ fun s => y (B s)) → G Y β ℓ' ψ = G X α ℓ φ
  /-- A disjoint union has the tensor product as value, the levels adding. -/
  apply_disjointUnion (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ) :
    IsAdmissibleTriangulation X → IsAdmissibleTriangulation Y →
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
      (χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ)),
      (∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
        ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) →
      G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') χ = G X α ℓ φ * G Y β ℓ' ψ
  /-- A gluing has as value the integral over the identified variables: the limit of the pairings
  with normalised Gaussians of their differences shrinking to `δ`, cut off by Gaussians of the
  variables widening to `1`. -/
  tendsto_of_isGluing (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ)
    (e : X.Tet ≃ Y.Tet) (h : α.IsGluing β e) :
    IsAdmissibleTriangulation X → IsAdmissibleTriangulation Y →
    ∀ (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ψ : ℕ → 𝓢(X.BoundaryFace → ℝ, ℂ)),
      (∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
        ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
          if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
              Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
          then (gluingGaussian n (x s) (x s') : ℂ)
          else 1) →
      Tendsto (fun n => G X α ℓ (ψ n)) atTop (𝓝 (G Y β ℓ φ))
  /-- The opposite orientation, with the opposite level, has the complex conjugate value. -/
  apply_reverse (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) :
    IsAdmissibleTriangulation X →
    ∀ (φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
      (∀ x, ψ x = conj (φ x)) → G X.reverse α.reverse (-ℓ) φ = conj (G X α ℓ ψ)

end StatementNotions
