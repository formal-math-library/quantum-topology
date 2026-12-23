/-
Commuting projector models with a charge have no Hall conductance: statement.
-/
import Canon.Quantum.Lattice.KuboHall

/-!
# The theorem of Kapustin and Fidkowski in infinite volume

The Hall conductance of a unique gapped ground state of commuting, charge-conserving projections
of bounded range on `ℤ²` is zero.
-/

open Asymptotics Filter MeasureTheory

namespace Quantum.Lattice

/-- **No Hall conductance for commuting projector models** (Kapustin–Fidkowski, in infinite
volume).  On `ℤ²` let the local spaces have bounded dimensions and the on-site charges `Q j` be
self-adjoint with integer eigenvalues and uniformly bounded.  Let the terms `P Z` be commuting
projections, each commuting with the charge of its sites, of Euclidean diameter at most `R`, with
at most `M` of them at a site, and let `ψ` be their only ground state, with gap `γ`.  The
quasi-local algebra, the action of `U(1)` by the charges and the dynamics exist, and only sets
within `R` of the boundary line of a half plane carry a current through it.  There are real
integrable functions `W` that decay faster than every inverse power and have the transform
`∫ W t exp (i ω t) dt = i / ω` for `γ ≤ |ω|`.  Each of them is a weight of the Kubo formula: up to
a null set the function of tail integrals of a weight at the gap.  The double series of the formula
converges absolutely, with sum zero.

Catalogue: qt-thm-w-kapustinfidkowski-vanishing-hall-conductance-for
Convention: no local space is zero; the bound `M` is kept although the bounded diameter implies one.
First proved or stated (we believe): Kapustin–Fidkowski (2018), Local Commuting Projector Hamiltonians and the Quantum Hall Effect. -/
theorem hallConductance_eq_zero_of_commutingProjections (d : (Fin 2 → ℤ) → ℕ) (hd : ∀ j, 1 ≤ d j)
    (hD : ∃ D, ∀ j, d j ≤ D) :
    (∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A), IsQuasiLocalAlgebra d ι) ∧
    ∀ (A : Type) [CStarAlgebra A] (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A),
      ∀ hι : IsQuasiLocalAlgebra d ι,
    ∀ (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}), (∀ j, IsSelfAdjoint (Q j)) →
      (∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n) → (∃ q : ℝ, ∀ j, ‖Q j‖ ≤ q) →
    (∃ ρ : ℝ → (A ≃⋆ₐ[ℂ] A), IsChargeAction hι Q ρ) ∧
    ∀ (P : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X), (∀ Z, IsStarProjection (P Z)) →
    ∀ R : ℝ, (∀ Z, P Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z,
        Real.sqrt (∑ k, ((x k - y k : ℤ) : ℝ) ^ 2) ≤ R) →
      (∀ Z Z', Commute (ι Z (P Z)) (ι Z' (P Z'))) →
    ∀ hcons : (∀ Z, Commute (regionCharge hι Q Z) (ι Z (P Z))),
      (∃ M : ℕ, ∀ (j : Fin 2 → ℤ) (s : Finset (Finset (Fin 2 → ℤ))),
        (∀ Z ∈ s, P Z ≠ 0 ∧ j ∈ Z) → s.card ≤ M) →
    (∀ (k : Fin 2) (Z : Finset (Fin 2 → ℤ)), boundaryCurrent hι P Q {x | 0 ≤ x k} Z ≠ 0 →
      ∀ x ∈ Z, |(x k : ℝ)| ≤ R) ∧
    ∀ (ψ : A →ₗ[ℂ] ℂ) (γ : ℝ) (hψ : IsGappedGroundState ι P ψ γ),
      (∀ ω : A →ₗ[ℂ] ℂ, IsGroundState ι P ω → ω = ψ) →
    (∃ W : ℝ → ℝ, Integrable W ∧ (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
      ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) ∧
    (∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι P τ) ∧
      ∀ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι P τ) (W : ℝ → ℝ), Integrable W →
        ∀ hdec : (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹),
        (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) →
        (Summable fun p => ‖kuboSummand hτ ψ W Q {x | 0 ≤ x 0} {x | 0 ≤ x 1} p‖) ∧
          ∃ (hP : BddAbove (Set.range fun Z => ‖P Z‖))
            (hR : BddAbove ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) ''
              {Z | P Z ≠ 0}))
            (hW : ∃ w, SpectralFlow.IsWeight γ w ∧ W =ᵐ[volume] SpectralFlow.filter w),
          hallConductance hτ hψ.hasBulkGap ⟨hψ.unique, hP, hR, hW, hdec⟩ Q hcons 0 = 0 :=
  sorry

end Quantum.Lattice
