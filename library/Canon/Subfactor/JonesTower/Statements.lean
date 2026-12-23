import Canon.Subfactor.JonesTower
import Canon.Subfactor.Index
import Canon.Subfactor.ConditionalExpectation
import Canon.Subfactor.PimsnerPopa

/-!
# Statements on the Jones projections of a Jones tower
-/

universe u v

namespace Subfactor

/-- **Temperley–Lieb–Jones relations in the Jones tower** (Jones, (4.1.8)). Let `N ⊆ M` be
factors of type II₁ with `[M : N] = τ⁻¹`, and let `δ > 0` with `δ² τ = 1`. The inclusion has a
Jones tower `L 0 = N ⊆ L 1 = M ⊆ L 2 ⊆ …` with Jones projections `e 1, e 2, …` and trace `tr`,
together with a trace-preserving conditional expectation of `M` onto `N` and a finite
Pimsner–Popa basis of `M` over `N`. For every such tower put `E i = δ • e i`, let `EN` be the
trace-preserving conditional expectation of `M` onto `N` and `b` a Pimsner–Popa basis of `M`
over `N`. Then `E i * E i = δ • E i`; `E i` and `E j` commute when `|i - j| ≥ 2`;
`E i * E (i ± 1) * E i = E i`; `E 1 * x * E 1 = δ • (EN x * E 1)` for `x` in `M`;
`∑ (b * E 1) * e 2 * (b * E 1)⋆ = ∑ b * E 1 * e 2 * E 1 * b⋆ = 1`; and `L 2` has a
trace-preserving conditional expectation onto `M`, for which the family `b * E 1` is a
Pimsner–Popa basis of `L 2` over `M`.

Convention: the tower is realised by von Neumann algebras on the Hilbert space of `M`, indexed so that Jones's `M_k` is `L (k + 1)`; that such a tower, the conditional expectation and a finite basis exist is part of the claim, and the relations are claimed for every such tower.

Catalogue: qt-lem-temperley-lieb-jones-relations-for-the-basic-construction
First proved or stated (we believe): Jones (1983), Index for subfactors; Pimsner–Popa (1986), Entropy and index for subfactors. -/
theorem temperleyLieb_jones_relations {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (τ δ : ℝ) (hτ : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal τ⁻¹)
    (hδ : 0 < δ) (hδτ : δ ^ 2 * τ = 1) :
    (∃ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
        (EN : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ) (b : Fin n → H →L[ℂ] H),
        IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧ L 0 = N ∧ L 1 = M ∧
          IsPimsnerPopaBasis N M (fun x => tr x) EN b) ∧
      ∀ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
        IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr → L 0 = N → L 1 = M →
        ∀ EN : (H →L[ℂ] H) → (H →L[ℂ] H), IsConditionalExpectation N M (fun x => tr x) EN →
        ∀ {ι : Type v} [Fintype ι] (b : ι → H →L[ℂ] H),
          IsPimsnerPopaBasis N M (fun x => tr x) EN b →
        ∀ E : ℕ → H →L[ℂ] H, (∀ i, E i = (δ : ℂ) • e i) →
          (∀ i, 1 ≤ i → E i * E i = (δ : ℂ) • E i) ∧
          (∀ i j, 1 ≤ i → 1 ≤ j → (i + 2 ≤ j ∨ j + 2 ≤ i) → E i * E j = E j * E i) ∧
          (∀ i, 1 ≤ i → E i * E (i + 1) * E i = E i ∧ E (i + 1) * E i * E (i + 1) = E (i + 1)) ∧
          (∀ x ∈ M, E 1 * x * E 1 = (δ : ℂ) • (EN x * E 1)) ∧
          ∑ j, b j * E 1 * e 2 * star (b j * E 1) = 1 ∧
          ∑ j, b j * E 1 * e 2 * E 1 * star (b j) = 1 ∧
          (∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
            IsConditionalExpectation M (L 2) (fun x => tr x) F) ∧
          ∀ F : (H →L[ℂ] H) → (H →L[ℂ] H), IsConditionalExpectation M (L 2) (fun x => tr x) F →
            IsPimsnerPopaBasis M (L 2) (fun x => tr x) F (fun j => b j * E 1) := sorry

end Subfactor
