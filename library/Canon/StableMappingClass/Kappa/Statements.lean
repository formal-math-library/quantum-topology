/-
Mumford's conjecture on the stable rational cohomology of mapping class groups: statement.
-/
import Canon.StableMappingClass.Kappa
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Mumford's conjecture: statement

The theorem of Madsen and Weiss: in a range of degrees that grows with the genus, the rational
cohomology of the mapping class group of a surface with one boundary circle is the polynomial
ring on the Miller–Morita–Mumford classes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Mumford's conjecture (Madsen–Weiss).**  Let `Γ` be the mapping class group of an oriented
surface `S` of genus `g ≥ 2` with one boundary circle. Each class `κᵢ ∈ H^(2i)(Γ; ℚ)`, `i ≥ 1`,
exists and is unique, and the homomorphism of graded rings from `ℚ[κ₁, κ₂, …]` to `H^*(Γ; ℚ)`,
given here by its components `Φ d` on the polynomials of weighted degree `d`, the variable `j`
standing for `κ_(j+1)` in degree `2 (j + 1)`, is an isomorphism in each degree `d` with
`3 d ≤ g - 3`.

Convention: surfaces are types of the lowest universe, as group cohomology with coefficients `ℚ` asks; `3 d ≤ g - 3` of integers is written `3 * d + 3 ≤ g`; a homomorphism of graded rings is given by its components, multiplicative for the cup product, the one in degree `0` sending `1` to the unit.
Catalogue: qt-thm-w-step-stable-rational-cohomology-of-mapping-class-groups -/
theorem mumfordConjecture (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hg : 2 ≤ g)
    (hS : Surface.IsOfType S g 1 0) :
    (∀ i : ℕ, 1 ≤ i → ∃! κ, IsKappaClass o g i κ) ∧
    ∀ κ : (j : ℕ) →
        groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * (j + 1)),
      (∀ j, IsKappaClass o g (j + 1) (κ j)) →
      ∃ Φ : (d : ℕ) →
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) d →ₗ[ℚ]
            groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d,
        ((∀ (p : ℕ) (a : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) p),
            groupCohomology.trivialCup p 0 a
              (Φ 0 ⟨1, MvPolynomial.isWeightedHomogeneous_one ℚ _⟩) = a) ∧
          (∀ j, Φ (2 * (j + 1))
              ⟨MvPolynomial.X j,
                MvPolynomial.isWeightedHomogeneous_X ℚ (fun j : ℕ => 2 * (j + 1)) j⟩ = κ j) ∧
          ∀ (m n : ℕ)
            (p : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) m)
            (q : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j : ℕ => 2 * (j + 1)) n),
            Φ (m + n) ⟨(p : MvPolynomial ℕ ℚ) * q,
                MvPolynomial.IsWeightedHomogeneous.mul p.2 q.2⟩ =
              groupCohomology.trivialCup m n (Φ m p) (Φ n q)) ∧
        ∀ d, 3 * d + 3 ≤ g → Function.Bijective (Φ d) :=
  sorry

end StableMappingClass
