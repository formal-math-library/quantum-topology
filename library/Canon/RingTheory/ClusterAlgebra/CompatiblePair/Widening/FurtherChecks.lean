import Canon.RingTheory.ClusterAlgebra.CompatiblePair
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Matrix

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']

/-- For a skew-symmetric `Λ`, Muller's compatibility condition `Λ B̃ = D ι` (with `D` diagonal
and positive, and `ι` the inclusion of the exchangeable indices) holds exactly when
`IsCompatiblePair (-Λ) B`. So Muller's compatibility matrix `Λ` is BZ's `−Λ`.
Catalogue: qt-def-compatible-pair-b. -/
theorem mullerCompatible_iff_isCompatiblePair_neg {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ}
    {B : Matrix (I ⊕ I') I ℤ} (hΛ : Λᵀ = -Λ) :
    (∃ d : I → ℤ, (∀ j, 0 < d j) ∧ ∀ i j, (Λ * B) i j = if i = .inl j then d j else 0) ↔
      IsCompatiblePair (-Λ) B := by
  have key : ∀ i j, (Bᵀ * -Λ) j i = (Λ * B) i j := by
    intro i j
    have h : (Λ * B)ᵀ = Bᵀ * -Λ := by rw [transpose_mul, hΛ]
    rw [← h, transpose_apply]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨by rw [transpose_neg, hΛ, neg_neg], d, hd, fun j i => by rw [key, h]⟩
  · rintro ⟨-, d, hd, h⟩
    exact ⟨d, hd, fun i j => by rw [← key, h]⟩

/-- For a skew-symmetric `Λ`, `IsCompatiblePair Λ B` holds exactly when
`Λ B̃ = −(D ι)` for a diagonal `D` with positive entries: `Λ B̃` is `−d_j` at the entry `(j, j)`
of the exchangeable block and `0` elsewhere, rows included.
Catalogue: qt-def-compatible-pair-b. -/
theorem isCompatiblePair_iff_mul_eq_neg {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ}
    {B : Matrix (I ⊕ I') I ℤ} (hΛ : Λᵀ = -Λ) :
    IsCompatiblePair Λ B ↔
      ∃ d : I → ℤ, (∀ j, 0 < d j) ∧ Λ * B = -of fun i j => if i = .inl j then d j else 0 := by
  have key : ∀ i j, (Λ * B) i j = -(Bᵀ * Λ) j i := by
    intro i j
    have h : (Λ * B)ᵀ = -(Bᵀ * Λ) := by rw [transpose_mul, hΛ, Matrix.mul_neg]
    rw [← transpose_apply (Λ * B), h, neg_apply]
  constructor
  · rintro ⟨-, d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    ext i j
    rw [key, h, neg_apply, of_apply]
  · rintro ⟨d, hd, h⟩
    refine ⟨hΛ, d, hd, fun j i => ?_⟩
    have h1 := key i j
    rw [h, neg_apply, of_apply] at h1
    omega

end Matrix

namespace CompatiblePairAgreement

open Matrix

/-- The sign test of the dictionary: for `I = Fin 2`, `I' = ∅` and
`B̃ = Λ = [[0, 1], [−1, 0]]`, one has `B̃ᵀ Λ = 1` and `Λ B̃ = −1`. So the pair is compatible in
the sense of BZ (`IsCompatiblePair Λ B`, with `d = 1`), it is not compatible in Muller's sense
(`Λ B̃ = D ι` with `D` positive fails), and `IsCompatiblePair (-Λ) B` fails.
Catalogue: qt-def-compatible-pair-b. -/
theorem isCompatiblePair_sign_test :
    (fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ))ᵀ *
        fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) =
      fromCols 1 0 ∧
    fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) *
        fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ) =
      -fromRows 1 0 ∧
    IsCompatiblePair (fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ))
      (fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ)) ∧
    ¬ (∃ d : Fin 2 → ℤ, (∀ j, 0 < d j) ∧ ∀ i j,
      (fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) *
        fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ)) i j =
        if i = .inl j then d j else 0) ∧
    ¬ IsCompatiblePair (-fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ))
      (fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ)) := by
  have hmul : fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) *
      fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ) = -fromRows 1 0 := by decide
  have hskew : (fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ))ᵀ =
      -fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) := by decide
  have hmuller : ¬ (∃ d : Fin 2 → ℤ, (∀ j, 0 < d j) ∧ ∀ i j,
      (fromBlocks !![0, 1; -1, 0] 0 0 (0 : Matrix Empty Empty ℤ) *
        fromRows !![0, 1; -1, 0] (0 : Matrix Empty (Fin 2) ℤ)) i j =
        if i = .inl j then d j else 0) := by
    rintro ⟨d, hd, h⟩
    have h2 : (-fromRows (1 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix Empty (Fin 2) ℤ))
      (.inl 0) 0 = -1 := by decide
    have h1 := h (.inl 0) 0
    rw [hmul, h2, if_pos rfl] at h1
    have := hd 0
    omega
  refine ⟨by decide, hmul, ⟨hskew, fun _ => 1, fun _ => one_pos, by decide⟩, hmuller, ?_⟩
  rw [← mullerCompatible_iff_isCompatiblePair_neg hskew]
  exact hmuller

end CompatiblePairAgreement
