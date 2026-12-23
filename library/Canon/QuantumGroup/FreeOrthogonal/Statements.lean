import Canon.QuantumGroup.CompactMatrix.Isomorphism
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq

/-!
# Free orthogonal quantum groups: fusion rules and monoidal equivalence

Banica's fusion rules for `O⁺(F)`, its monoidal equivalence with `SU_q(2)` and the monoidal
classification of the groups `O⁺(F)`, after Bichon, De Rijdt and Vaes.
-/

open CategoryTheory Matrix

namespace CompactMatrixQuantumGroup

/-- Banica: the irreducible finite-dimensional unitary corepresentations of `O⁺(F)` are labelled by
`ℕ`, with the trivial one at `0` and the fundamental one at `1`, and fuse like those of `SU(2)`.

Catalogue: qt-thm-w-banica-s-su-2-fusion-rules-for-the-free-orthogon
First proved or stated (we believe): Banica (1996), Théorie des représentations du groupe quantique compact libre O(n).
See more: bdv-ergodic-coactions-with p.20 -/
theorem freeOrthogonal_fusion_rules {n : ℕ} (hn : 2 ≤ n) (F : GL (Fin n) ℂ) (c : ℝ)
    (hF : IsAdmissibleParameter F c) :
    ∃ u : ℕ → UnitaryCorep (freeOrthogonal F),
      (∀ k, (u k).IsIrreducible) ∧
      (∀ k l, k ≠ l → IsEmpty (u k ≅ u l)) ∧
      (∀ v : UnitaryCorep (freeOrthogonal F), v.IsIrreducible → ∃ k, Nonempty (v ≅ u k)) ∧
      u 0 = UnitaryCorep.trivial (freeOrthogonal F) ∧
      u 1 = UnitaryCorep.fundamental (freeOrthogonal F) ∧
      ∀ k l, Nonempty ((u k).tensor (u l) ≅
        UnitaryCorep.directSum fun j : Fin (min k l + 1) => u (k + l - 2 * (j : ℕ))) :=
  sorry

/-- `O⁺(F)` is monoidally equivalent to `SU_q(2)`, where `q` is the unique number in `[-1,1] \ {0}`
with `q + q⁻¹ = -Tr(F* F)/c`; its sign is opposite to that of `c`.

Catalogue: qt-thm-w-free-orthogonal-quantum-groups-are-monoidally-eq
First proved or stated (we believe): Banica (1999), Representations of compact quantum groups and subfactors [for some q, via Kazhdan–Wenzl]; Bichon (2003), The representation category of the quantum group of a non-degenerate bilinear form [algebraic version]; Bichon, De Rijdt, Vaes (2006), Ergodic coactions with large multiplicity and monoidal equivalence of quantum groups [unitary version].
See more: bdv-ergodic-coactions-with p.21 -/
theorem freeOrthogonal_isMonoidallyEquivalent_SUq {n : ℕ} (hn : 2 ≤ n) (F : GL (Fin n) ℂ) (c : ℝ)
    (hF : IsAdmissibleParameter F c) :
    (∃! q : ℝ, IsDeformationParameter F c q) ∧
      ∀ (q : ℝ) (hq : IsDeformationParameter F c q),
        q * c < 0 ∧ IsMonoidallyEquivalent (freeOrthogonal F) (SUq q hq.2.1) :=
  sorry

/-- The monoidal classification: the deformation parameter is well defined, and `O⁺(F₁)`,
`O⁺(F₂)` are monoidally equivalent exactly when the parameters agree, equivalently when the ratios
`Tr(F* F)/c` agree. Moreover a compact quantum group is monoidally equivalent to `O⁺(F₁)` exactly
when it is isomorphic to some `O⁺(F)` with `F F̄ = c` and the same ratio.

Catalogue: qt-thm-w-monoidal-classification-of-free-orthogonal-quant
First proved or stated (we believe): Bichon, De Rijdt, Vaes (2006), Ergodic coactions with large multiplicity and monoidal equivalence of quantum groups.
See more: bdv-ergodic-coactions-with p.21
Convention: compact quantum groups are given as compact matrix quantum groups in Type, which loses none: every one monoidally equivalent to O⁺(F) is one, as the image of the fundamental corepresentation generates it, so its algebra is separable and has a copy in Type. -/
theorem freeOrthogonal_monoidal_classification {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (F₁ : GL (Fin n₁) ℂ) (F₂ : GL (Fin n₂) ℂ) (c₁ c₂ : ℝ) (hF₁ : IsAdmissibleParameter F₁ c₁)
    (hF₂ : IsAdmissibleParameter F₂ c₂) :
    (∃! q : ℝ, IsDeformationParameter F₁ c₁ q) ∧ (∃! q : ℝ, IsDeformationParameter F₂ c₂ q) ∧
      (∀ q₁ q₂ : ℝ, IsDeformationParameter F₁ c₁ q₁ → IsDeformationParameter F₂ c₂ q₂ →
        (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔ q₁ = q₂)) ∧
      (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔
        ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
            (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ =
          ((F₂ : Matrix (Fin n₂) (Fin n₂) ℂ).conjTranspose *
            (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)).trace.re / c₂) ∧
      ∀ (m : ℕ) (G : CompactMatrixQuantumGroup.{0} m),
        IsMonoidallyEquivalent G (freeOrthogonal F₁) ↔
          ∃ (k : ℕ) (F : GL (Fin k) ℂ) (c : ℝ), IsAdmissibleParameter F c ∧
            ((F : Matrix (Fin k) (Fin k) ℂ).conjTranspose *
                (F : Matrix (Fin k) (Fin k) ℂ)).trace.re / c =
              ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
                (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ ∧
            IsIsomorphic G (freeOrthogonal F) :=
  sorry

end CompactMatrixQuantumGroup
