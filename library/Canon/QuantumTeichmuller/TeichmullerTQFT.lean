import Canon.QuantumTeichmuller.Admissible
import Canon.QuantumTeichmuller.LeveledMoves
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# The Teichmüller TQFT

The morphism part of the functor `F_ℏ` of Andersen and Kashaev is the partition function times a
phase of the level.  The defining properties of a Teichmüller TQFT are those that the page asks of
an assignment of tempered distributions to admissible leveled shaped triangulations.

## Main definitions

* `QuantumTeichmuller.leveledPartitionFunction`: `F_ℏ(X, ℓ)`.
* `QuantumTeichmuller.IsTeichmullerTQFT`: the properties of a Teichmüller TQFT.
-/

noncomputable section

open Filter
open scoped SchwartzMap Topology ComplexConjugate

namespace QuantumTeichmuller

open OrderedTriangulation

/-- The value `F_ℏ(X, ℓ) = exp (iπℓ/(4ℏ)) Z_ℏ(X)` of the leveled shaped triangulation, paired
with `φ`, where `ℏ = (b + b⁻¹) ^ (-2)`, so that the phase is `exp (iπℓ (b + b⁻¹) ^ 2 / 4)`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: the domain is that of `Shape.IsConvergent`: `X` admissible and `b` a parameter of some `ℏ > 0`, that is `0 < re b` and `b + b⁻¹` real, so that the phase has modulus one; outside it the same formula is kept with the default values of `Shape.partitionFunction`, and means nothing. -/
def leveledPartitionFunction (b : ℂ) {X : OrderedTriangulation} (α : X.Shape) (ℓ : ℝ)
    (φ : (X.BoundaryFace → ℝ) → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ℓ * (b + b⁻¹) ^ 2 / 4) * α.partitionFunction b φ

/-- The normalised Gaussian of the difference of two glued variables, of width `1/(n + 1)`, cut
off by a Gaussian of the first of width `n + 1`. -/
def gluingGaussian (n : ℕ) (u v : ℝ) : ℝ :=
  (n + 1) * Real.exp (-Real.pi * (((n + 1) * (u - v)) ^ 2 + (u / (n + 1)) ^ 2))

open Classical in
/-- The assignment `G` of tempered distributions to leveled shaped triangulations is a
**Teichmüller TQFT** at the parameter `b`, with `ℏ = (b + b⁻¹) ^ (-2)`, if it is a `*`-functor
`A ↦ Δ₂(A)` from admissible leveled shaped triangulations to tempered distributions with the
tetrahedral value.  Spelt out: a tetrahedron alone has the value `F_ℏ`; based gauge equivalences,
isomorphisms and leveled 3-2 moves, the generators of the equivalence of leveled shaped
triangulations, preserve the value; disjoint unions go to tensor products, the levels adding; a
gluing goes to the integral over the identified variables; and the opposite orientation, with the
opposite level, goes to the complex conjugate.  All triangulations in these clauses are admissible:
a tetrahedron alone, disjoint unions and opposites are so by themselves, of the others it is asked.

The integral over identified variables is the limit of pairings with normalised Gaussians of their
differences shrinking to `δ`, cut off by Gaussians of the variables widening to `1`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.10
See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: this is the property p.10 and p.11 ask of an assignment; that exactly one has it is `teichmullerTQFT_functor`, no part of the definition; the opposite of `ℓ` is `-ℓ`; invariance is stated for generating moves; glued variables: a limit of Gaussians shrinking to `δ`, cut off by widening ones. -/
def IsTeichmullerTQFT (b : ℂ)
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) : Prop :=
  (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
    Fintype.card X.Tet = 1 → (∀ s, X.partner s = s) →
    α.IsConvergent b ∧ ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) ∧
  (∀ (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ),
    X.IsAdmissible → α.IsBasedGaugeEquivalent β ℓ ℓ' → G X β ℓ' = G X α ℓ) ∧
  (∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ)
    (B : X.BoundaryFace ≃ Y.BoundaryFace),
    X.IsAdmissible → Y.IsAdmissible →
    ((ℓ' = ℓ ∧ ∃ e, α.IsIsomorphism β e B) ∨ α.IsThreeTwoMove β ℓ ℓ' B) →
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)),
      (∀ y, ψ y = φ fun s => y (B s)) → G Y β ℓ' ψ = G X α ℓ φ) ∧
  (∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ),
    X.IsAdmissible → Y.IsAdmissible →
    ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
      (χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ)),
      (∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
        ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) →
      G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') χ = G X α ℓ φ * G Y β ℓ' ψ) ∧
  (∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ) (e : X.Tet ≃ Y.Tet)
    (h : α.IsGluing β e), X.IsAdmissible → Y.IsAdmissible →
    ∀ (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ψ : ℕ → 𝓢(X.BoundaryFace → ℝ, ℂ)),
      (∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
        ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
          if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
              Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
          then (gluingGaussian n (x s) (x s') : ℂ)
          else 1) →
      Tendsto (fun n => G X α ℓ (ψ n)) atTop (𝓝 (G Y β ℓ φ))) ∧
  ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
    ∀ (φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
      (∀ x, ψ x = conj (φ x)) → G X.reverse α.reverse (-ℓ) φ = conj (G X α ℓ ψ)

end QuantumTeichmuller

end
