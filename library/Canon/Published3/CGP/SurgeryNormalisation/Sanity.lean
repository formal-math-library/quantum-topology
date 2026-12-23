/-
Tests for the normalisation factor of a surgery presentation.
-/
import Canon.Published3.CGP.SurgeryNormalisation
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# Tests for `Published3.surgeryNormalisation`

* The empty link has the factor `1`.  The unlink with framings `f i` has the factor `Δ₊^p Δ₋^s`,
  with `p` the number of positive framings and `s` the number of negative ones.  The Hopf link with
  framings `0` has the factor `Δ₊ Δ₋`.
* A new component with framing `1` that is split from the rest multiplies the factor by `Δ₊`, one
  with framing `-1` multiplies it by `Δ₋`, and handle slides do not change it.
* The mirror image of the link, with the linking matrix `-B`, has the factor with `Δ₊` and `Δ₋`
  exchanged.
* For the constants `Δ₊` and `Δ₋` of Costantino, Geer and Patureau-Mirand this is the denominator
  of their invariant in `CGP.IsSurgeryValue`.
-/

namespace Published3.SurgeryNormalisationSanity

open Matrix

variable {k : Type*} [CommMonoid k] (Δp Δm : k)

/-- Value. The empty link has the factor `1`. -/
theorem surgeryNormalisation_empty (B : Matrix (Fin 0) (Fin 0) ℤ) :
    surgeryNormalisation Δp Δm B = 1 := by
  rw [surgeryNormalisation, posInertia_of_isEmpty, negInertia_of_isEmpty, pow_zero, pow_zero,
    one_mul]

/-- Value. The unlink with the framings `f i`, whose linking matrix is diagonal, has the factor
`Δ₊^p Δ₋^s`, where `p` framings are positive and `s` are negative. -/
theorem surgeryNormalisation_unlink {n : ℕ} (f : Fin n → ℤ) :
    surgeryNormalisation Δp Δm (diagonal f) =
      Δp ^ Fintype.card {i // 0 < f i} * Δm ^ Fintype.card {i // f i < 0} := by
  rw [surgeryNormalisation, diagonal_map Int.cast_zero, posInertia_diagonal, negInertia_diagonal]
  simp only [Int.cast_pos, Int.cast_lt_zero]

/-- Value. The unknot with framing `1` has the factor `Δ₊` and the unknot with framing `-1` has the
factor `Δ₋`. -/
theorem surgeryNormalisation_unknot :
    surgeryNormalisation Δp Δm (diagonal ![1]) = Δp ∧
      surgeryNormalisation Δp Δm (diagonal ![-1]) = Δm := by
  constructor <;> rw [surgeryNormalisation_unlink] <;> simp [Fintype.card_subtype]

/-- Value. The Hopf link with framings `0` has the factor `Δ₊ Δ₋`, although no framing is positive
or negative: the eigenvalues of its linking matrix are `1` and `-1`. -/
theorem surgeryNormalisation_hopf : surgeryNormalisation Δp Δm !![0, 1; 1, 0] = Δp * Δm := by
  have hH : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hp, hn⟩ := posInertia_negInertia_of_card_two_of_det_neg hH (Fintype.card_fin 2)
    (by simp [det_fin_two])
  rw [surgeryNormalisation, hp, hn, pow_one, pow_one]

/-- Property, a split component. A new component split from a framed link and with framing `1`
multiplies the factor by `Δ₊`, and one with framing `-1` multiplies it by `Δ₋`. -/
theorem surgeryNormalisation_split {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    surgeryNormalisation Δp Δm
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 0 (diagonal ![1]))) =
      surgeryNormalisation Δp Δm B * Δp ∧
    surgeryNormalisation Δp Δm
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 0 (diagonal ![-1]))) =
      surgeryNormalisation Δp Δm B * Δm := by
  have key : ∀ D : Matrix (Fin 1) (Fin 1) ℤ, surgeryNormalisation Δp Δm
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 0 D)) =
        surgeryNormalisation Δp Δm B * surgeryNormalisation Δp Δm D := by
    intro D
    have h : (reindex finSumFinEquiv finSumFinEquiv (fromBlocks B 0 0 D)).map (Int.cast : ℤ → ℝ) =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (B.map (Int.cast : ℤ → ℝ)) 0 0 (D.map (Int.cast : ℤ → ℝ))) := by
      have h0 : (fromBlocks B 0 0 D).map (Int.cast : ℤ → ℝ) =
          fromBlocks (B.map (Int.cast : ℤ → ℝ)) 0 0 (D.map (Int.cast : ℤ → ℝ)) := by
        ext (i | i) (j | j) <;> simp
      rw [← h0]
      rfl
    have hp := posInertia_fromBlocks_zero (B.map (Int.cast : ℤ → ℝ)) (D.map (Int.cast : ℤ → ℝ))
    have hn := negInertia_fromBlocks_zero (B.map (Int.cast : ℤ → ℝ)) (D.map (Int.cast : ℤ → ℝ))
    rw [posInertia, ← charpoly_reindex finSumFinEquiv] at hp
    rw [negInertia, ← charpoly_reindex finSumFinEquiv] at hn
    rw [surgeryNormalisation, h, posInertia, negInertia, hp, hn, pow_add, pow_add,
      mul_mul_mul_comm]
    rfl
  rw [key, key, (surgeryNormalisation_unknot Δp Δm).1, (surgeryNormalisation_unknot Δp Δm).2]
  exact ⟨rfl, rfl⟩

/-- Property, handle slides. A change of basis of the linking form by an integer matrix with
determinant `1`, as in a handle slide, does not change the factor. -/
theorem surgeryNormalisation_slide {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : P.det = 1) :
    surgeryNormalisation Δp Δm (Pᵀ * B * P) = surgeryNormalisation Δp Δm B := by
  have hH : (B.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hB]
  have hdet : IsUnit (P.map (Int.cast : ℤ → ℝ)).det := by
    have h := (Int.castRingHom ℝ).map_det P
    rw [hP, map_one] at h
    exact h ▸ isUnit_one
  have h : (Pᵀ * B * P).map (Int.cast : ℤ → ℝ) = (P.map (Int.cast : ℤ → ℝ))ᵀ *
      B.map (Int.cast : ℤ → ℝ) * P.map (Int.cast : ℤ → ℝ) := by
    have h1 := Matrix.map_mul (L := Pᵀ * B) (M := P) (f := Int.castRingHom ℝ)
    rw [Matrix.map_mul (L := Pᵀ) (M := B) (f := Int.castRingHom ℝ)] at h1
    exact h1
  rw [surgeryNormalisation, h, hH.posInertia_congr _ hdet, hH.negInertia_congr _ hdet]
  rfl

/-- Property, mirror images. The mirror image of a framed link, whose linking matrix is `-B`, has
the factor with `Δ₊` and `Δ₋` exchanged. -/
theorem surgeryNormalisation_neg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    surgeryNormalisation Δp Δm (-B) = surgeryNormalisation Δm Δp B := by
  have h : (-B).map (Int.cast : ℤ → ℝ) = -B.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp
  rw [surgeryNormalisation, surgeryNormalisation, h, ← negInertia_eq_posInertia_neg,
    ← posInertia_eq_negInertia_neg, mul_comm]

/-- Link with the invariant of Costantino, Geer and Patureau-Mirand. For the constants `Δ₊` and
`Δ₋` of the unrolled quantum group of `sl(2)` this is the factor by which `CGP.IsSurgeryValue`
divides. -/
theorem surgeryNormalisation_cgp (r : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    surgeryNormalisation (CGP.deltaPlus r) (CGP.deltaMinus r) B = CGP.surgeryNormalization r B :=
  rfl

end Published3.SurgeryNormalisationSanity
