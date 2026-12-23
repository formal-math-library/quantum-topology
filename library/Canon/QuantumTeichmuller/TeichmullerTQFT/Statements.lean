import Canon.QuantumTeichmuller.TeichmullerTQFT
import Mathlib.Analysis.Meromorphic.Basic

/-!
# The Teichmüller TQFT: statements

The invariance of the partition function up to the phase of the level under shaped 2-3 moves and
gauge transformations, and the functor from leveled shaped triangulations to tempered distributions.
-/

open scoped SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

/-- **Shaped 2-3 and gauge invariance of the partition function.**  Let `0 < ℏ` and `0 < re b`
with `(b + b⁻¹) ^ (-2) = ℏ`.  The partition function of an admissible shaped triangulation
converges and is a tempered distribution in the variables of the boundary faces.  If a leveled
shaped 2-3 move or a leveled gauge transformation takes one such triangulation with level `ℓ` to
another with level `ℓ'`, it multiplies the partition function by the phase
`exp (iπ(ℓ - ℓ') / (4ℏ))`.  So `exp (iπℓ / (4ℏ)) Z(X)` does not change.  This is the value of the
only Teichmüller TQFT: the `*`-functor, compatible with gluings, that has on one tetrahedron the
value printed in the source (`OrderedTriangulation.Shape.partitionFunction_oneTetrahedron`).

First proved or stated (we believe): Andersen, Kashaev (2011), A TQFT from quantum Teichmüller theory.
See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: every `ℏ > 0` is allowed, as in the source, so `b` is real positive, the text's case, or on the unit circle; a gauge transformation may act at several internal edges at once, which contains that at one edge by `t` (`g = -t/π` there).

Catalogue: qt-thm-w-shaped-23-and-gauge-invariance-of-the-andersenka -/
theorem partitionFunction_pachner_gauge (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      α.IsConvergent b ∧ ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
    (∀ (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ), X.IsAdmissible →
      α.IsBasedGaugeEquivalent β ℓ ℓ' → ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        β.partitionFunction b φ = Complex.exp ((Real.pi * (ℓ - ℓ') / (4 * ħ) : ℝ) * Complex.I) *
          α.partitionFunction b φ) ∧
    (∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape)
      (B : X.BoundaryFace ≃ Y.BoundaryFace) (ℓ ℓ' : ℝ),
      X.IsAdmissible → Y.IsAdmissible → β.IsThreeTwoMove α ℓ' ℓ B.symm →
      ∀ φ : 𝓢(Y.BoundaryFace → ℝ, ℂ),
        β.partitionFunction b φ = Complex.exp ((Real.pi * (ℓ - ℓ') / (4 * ħ) : ℝ) * Complex.I) *
          α.partitionFunction b fun x => φ fun s => x (B.symm s)) ∧
    ∃ G, IsTeichmullerTQFT b G ∧
      (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
        ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) ∧
      ∀ G', IsTeichmullerTQFT b G' → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        X.IsAdmissible → G' X α ℓ = G X α ℓ :=
  sorry

/-- **The Teichmüller TQFT.**  Let `0 < ℏ` and `0 < re b` with `(b + b⁻¹) ^ (-2) = ℏ`, and put
`F(X, ℓ) = exp (iπℓ / (4ℏ)) Z(X)` on admissible leveled shaped triangulations.  Then `Φ_b` is
meromorphic and unchanged by `b ↦ b⁻¹`, the partition functions converge and are tempered
distributions, and `F` is the only assignment of tempered distributions with the tetrahedral value
that (1) is unchanged by leveled gauge transformations, isomorphisms and 3-2 moves, (2) takes
disjoint unions to tensor products, the levels adding, (3) takes a gluing to the integral over the
identified variables and (4) takes the opposite orientation to the adjoint.

First proved or stated (we believe): Andersen, Kashaev (2011), A TQFT from quantum Teichmüller theory.
See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: the opposite of level `ℓ` has level `-ℓ`, without which (4), as we formalise it, fails in Lean; invariance is stated for each generating move between admissible triangulations; the integral over identified variables is read as a limit of Gaussian pairings, as in `IsTeichmullerTQFT`.

Catalogue: qt-thm-w-andersenkashaev-teichmuller-tqft-as-a-functor-of -/
theorem teichmullerTQFT_functor (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (Meromorphic (Complex.faddeevPhiC b) ∧
      ∀ z, Complex.faddeevPhiC b⁻¹ z = Complex.faddeevPhiC b z) ∧
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      α.IsConvergent b ∧ ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
    ∃ G, IsTeichmullerTQFT b G ∧
      (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
        ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) ∧
      ∀ G', IsTeichmullerTQFT b G' → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        X.IsAdmissible → G' X α ℓ = G X α ℓ := sorry

end QuantumTeichmuller
