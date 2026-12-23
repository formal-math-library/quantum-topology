/-
Linking matrices of words of twists read by a Seifert form.
-/
import Canon.Other.Proofs.Lemmas.LinearAlgebra.EvenUnimodular
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.RealForm
import Canon.Other.Proofs.Manifold.Rokhlin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linking matrices of words of twists

A word of twists along curves of a surface in the 3-sphere is given by the classes `C` of the
curves and the signs `ε` of the twists; `S` is the Seifert pairing of the surface.  Regluing by
the word is surgery on the curves, stacked, and the linking matrix is `wordMatrix S C ε`.  When
the word acts trivially on homology this matrix is unimodular, its signature is additive under
concatenation, and it depends on `S` only through the skew part and the parity of the diagonal.
So an eighth of the signature, modulo two, is a homomorphism in the word.

## Main definitions

* `wordMatrix S C ε`: the linking matrix of the word.
* `IsClosedWord S C ε`: the transvections of the word compose to the identity, said in matrices.
* `wordResidue S C ε`: an eighth of the signature modulo two.

## Main results

* `isClosedWord_iff_wordProduct_eq_one`: closed words are those of trivial action.
* `IsClosedWord.signature_append`: additivity of the signature.
* `IsClosedWord.signature_eq_of_seifert`: independence of the Seifert pairing.
-/

open Matrix

noncomputable section

namespace StableMappingClass.BirmanCraggs

variable {m : Type*} [Fintype m] [DecidableEq m] {n k : ℕ}
  (S : Matrix m m ℤ) (C : Matrix m (Fin n) ℤ) (ε : Fin n → ℤˣ)

/-- The linking matrix of the stacked curves of a word: the entry of two letters is the Seifert
pairing of the lower with the higher one, the framing is the self-pairing less the sign. -/
def wordMatrix : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i < j then (Cᵀ * S * C) i j else if j < i then (Cᵀ * S * C) j i
      else (Cᵀ * S * C) i i - (ε i : ℤ)

/-- The triangular part of the linking matrix which remains without the Seifert pairing. -/
def wordTriangle : Matrix (Fin n) (Fin n) ℤ := wordMatrix S C ε - Cᵀ * S * C

/-- The word acts as the identity on homology, in terms of its triangular part. -/
def IsClosedWord : Prop := C * (wordTriangle S C ε)⁻¹ * Cᵀ = 0

/-- An eighth of the signature of the linking matrix, modulo two. -/
def wordResidue : ZMod 2 := ((Canon.IntegralForm.signature (wordMatrix S C ε) / 8 : ℤ) : ZMod 2)

/-- The transvection of a letter: `x ↦ x - ε (c · ω x) c` for the skew part `ω` of the pairing. -/
def letterMatrix (i : Fin n) : Matrix m m ℤ :=
  1 - (ε i : ℤ) • vecMulVec (fun a => C a i) ((fun a => C a i) ᵥ* (S - Sᵀ))

/-- The composite transvection of a word, the first letter applied first. -/
def wordProduct : Matrix m m ℤ := (List.ofFn (letterMatrix S C ε)).reverse.prod

omit [DecidableEq m] in
/-- The linking matrix is symmetric. -/
theorem isSymm_wordMatrix : (wordMatrix S C ε).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [wordMatrix, h, h.not_gt]
  · rw [h]
  · simp [wordMatrix, h, h.not_gt]

omit [DecidableEq m] in
/-- The triangular part vanishes above the diagonal. -/
theorem wordTriangle_apply_of_lt {i j : Fin n} (h : i < j) : wordTriangle S C ε i j = 0 := by
  simp [wordTriangle, wordMatrix, h]

omit [DecidableEq m] in
/-- The diagonal of the triangular part consists of the signs, negated. -/
theorem wordTriangle_apply_self (i : Fin n) : wordTriangle S C ε i i = -(ε i : ℤ) := by
  simp [wordTriangle, wordMatrix]

omit [DecidableEq m] in
/-- Below the diagonal the triangular part is the intersection pairing, negated. -/
theorem wordTriangle_apply_of_gt {i j : Fin n} (h : j < i) :
    wordTriangle S C ε i j = -(Cᵀ * (S - Sᵀ) * C) i j := by
  have : (Cᵀ * Sᵀ * C) i j = (Cᵀ * S * C) j i := by
    rw [← transpose_apply (Cᵀ * S * C) i j]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  simp [wordTriangle, wordMatrix, h, h.not_gt, Matrix.mul_sub, Matrix.sub_mul, this]

omit [DecidableEq m] in
/-- The triangular part is invertible. -/
theorem isUnit_det_wordTriangle : IsUnit (wordTriangle S C ε).det := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => wordTriangle_apply_of_lt S C ε
    (OrderDual.toDual_lt_toDual.1 h)]
  simp [wordTriangle_apply_self, IsUnit.prod_iff]

omit [DecidableEq m] in
/-- The classes multiplied with their triangular part give back the linking matrix. -/
theorem wordTriangle_add : wordTriangle S C ε + Cᵀ * S * C = wordMatrix S C ε :=
  sub_add_cancel _ _

omit [DecidableEq m] in
/-- The coefficient with which a letter moves the vectors. -/
private theorem coefficient_eq (i : Fin n) (a : m) :
    let Y := (wordTriangle S C ε)⁻¹ * (Cᵀ * (S - Sᵀ))
    Y i a = -(ε i : ℤ) * ((Cᵀ * (S - Sᵀ)) i a +
      ∑ j ∈ Finset.univ.filter (· < i), (Cᵀ * (S - Sᵀ) * C) i j * Y j a) := by
  intro Y
  have h : wordTriangle S C ε * Y = Cᵀ * (S - Sᵀ) := by
    rw [← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_det_wordTriangle S C ε), Matrix.one_mul]
  have h' := congrFun (congrFun h i) a
  rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)] at h'
  rw [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun j => ¬j < i) i (by simp)
      (fun j hj hne => by
        rw [wordTriangle_apply_of_lt S C ε ((le_of_not_gt (Finset.mem_filter.1 hj).2).lt_of_ne
          hne.symm), zero_mul]), wordTriangle_apply_self,
    Finset.sum_congr rfl fun j hj => by
      rw [wordTriangle_apply_of_gt S C ε (Finset.mem_filter.1 hj).2, neg_mul],
    Finset.sum_neg_distrib] at h'
  have hε : (ε i : ℤ) * ε i = 1 := by simp [← Units.val_mul]
  linear_combination (-(ε i : ℤ)) * h' - Y i a * hε

/-- The composite transvection is the identity moved by the classes through the inverse of the
triangular part. -/
theorem wordProduct_eq :
    wordProduct S C ε = 1 + C * (wordTriangle S C ε)⁻¹ * Cᵀ * (S - Sᵀ) := by
  set Y := (wordTriangle S C ε)⁻¹ * (Cᵀ * (S - Sᵀ)) with hY
  suffices h : ∀ l, l ≤ n → (((List.ofFn (letterMatrix S C ε)).take l).reverse.prod) =
      1 + Matrix.of fun a b => ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < l),
        C a j * Y j b by
    rw [wordProduct, ← List.take_length (l := List.ofFn _), List.length_ofFn, h n le_rfl]
    ext a b
    simp [hY, Matrix.mul_apply, Matrix.mul_assoc]
  intro l hl
  induction l with
  | zero =>
    ext a b
    simp
  | succ l ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hl), List.getElem_ofFn,
      Option.toList_some, List.reverse_append, List.reverse_singleton, List.prod_append,
      List.prod_singleton, ih (Nat.le_of_succ_le hl)]
    set i : Fin n := ⟨l, hl⟩
    ext a b
    rw [Matrix.add_apply, Matrix.of_apply,
      show Finset.univ.filter (fun j : Fin n => (j : ℕ) < l + 1) =
        insert i (Finset.univ.filter fun j : Fin n => (j : ℕ) < l) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            i, Fin.ext_iff]
          omega,
      Finset.sum_insert (by simp [i])]
    have hi : Finset.univ.filter (· < i) = Finset.univ.filter fun j : Fin n => (j : ℕ) < l := by
      ext j; simp [i, Fin.lt_def]
    have hc : Y i b = -(ε i : ℤ) * _ := coefficient_eq S C ε i b
    rw [hi] at hc
    have e : ∀ (M : Matrix m m ℤ), ((fun a => C a i) ᵥ* M) b = (Cᵀ * M) i b := fun M => rfl
    have e' : (Cᵀ * (S - Sᵀ) * Matrix.of fun a b => ∑ j ∈ Finset.univ.filter
        (fun j : Fin n => (j : ℕ) < l), C a j * Y j b) i b =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < l),
          (Cᵀ * (S - Sᵀ) * C) i j * Y j b := by
      simp only [Matrix.mul_apply (M := Cᵀ * (S - Sᵀ)), Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [letterMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.vecMulVec_mul,
      Matrix.vecMul_vecMul, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, Matrix.of_apply, e]
    rw [Matrix.mul_add, Matrix.add_apply, ← Matrix.mul_assoc, e']
    linear_combination (-(C a i)) * hc

/-- A word is closed exactly when its transvections compose to the identity, the intersection
pairing being unimodular. -/
theorem isClosedWord_iff_wordProduct_eq_one (hω : IsUnit (S - Sᵀ).det) :
    IsClosedWord S C ε ↔ wordProduct S C ε = 1 := by
  rw [wordProduct_eq, add_eq_left, IsClosedWord]
  refine ⟨fun h => by rw [h, Matrix.zero_mul], fun h => ?_⟩
  have := congrArg (· * (S - Sᵀ)⁻¹) h
  simpa [mul_nonsing_inv_cancel_right _ _ hω] using this

namespace IsClosedWord

variable {S C ε}

omit [DecidableEq m] in
/-- The inverse of the linking matrix of a closed word. -/
theorem wordMatrix_mul (h : IsClosedWord S C ε) :
    wordMatrix S C ε * ((wordTriangle S C ε)⁻¹ -
      (wordTriangle S C ε)⁻¹ * (Cᵀ * S * C) * (wordTriangle S C ε)⁻¹) = 1 := by
  have h₁ := mul_nonsing_inv _ (isUnit_det_wordTriangle S C ε)
  rw [← wordTriangle_add S C ε]
  set U := wordTriangle S C ε
  have h₂ : Cᵀ * S * C * (U⁻¹ * (Cᵀ * S * C) * U⁻¹) =
      Cᵀ * S * (C * U⁻¹ * Cᵀ) * S * C * U⁻¹ := by simp [Matrix.mul_assoc]
  rw [IsClosedWord] at h
  rw [h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul] at h₂
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h₁, h₂, sub_zero,
    ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, h₁, Matrix.one_mul]
  abel

omit [DecidableEq m] in
/-- The linking matrix of a closed word is unimodular. -/
theorem isUnit_det (h : IsClosedWord S C ε) : IsUnit (wordMatrix S C ε).det :=
  isUnit_det_of_right_inverse h.wordMatrix_mul

omit [DecidableEq m] in
/-- The classes of a closed word are isotropic for the inverse of its linking matrix. -/
theorem mul_inv_mul_transpose (h : IsClosedWord S C ε) :
    C * (wordMatrix S C ε)⁻¹ * Cᵀ = 0 := by
  rw [Matrix.inv_eq_right_inv h.wordMatrix_mul]
  rw [IsClosedWord] at h
  rw [Matrix.mul_sub, Matrix.sub_mul, h, zero_sub, neg_eq_zero]
  calc C * ((wordTriangle S C ε)⁻¹ * (Cᵀ * S * C) * (wordTriangle S C ε)⁻¹) * Cᵀ
      = (C * (wordTriangle S C ε)⁻¹ * Cᵀ) * S * (C * (wordTriangle S C ε)⁻¹ * Cᵀ) := by
        simp [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp

omit [DecidableEq m] in
/-- A change of the pairing by a symmetric matrix with even diagonal is a congruence of the
linking matrix of a closed word. -/
theorem matrixCongruent_of_seifert (h : IsClosedWord S C ε) (R : Matrix m m ℤ) :
    Canon.MatrixCongruent (wordMatrix S C ε) (wordMatrix (S + (R + Rᵀ)) C ε) := by
  set A := wordMatrix S C ε
  set N := A⁻¹ * (Cᵀ * R * C)
  have hA := isSymm_wordMatrix S C ε
  have hs : (Cᵀ * (R + Rᵀ) * C).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, add_comm]
  have hN : N * N = 0 := by
    calc N * N = A⁻¹ * (Cᵀ * R * (C * A⁻¹ * Cᵀ) * R * C) := by simp [N, Matrix.mul_assoc]
      _ = 0 := by rw [h.mul_inv_mul_transpose]; simp
  have hA' : wordMatrix (S + (R + Rᵀ)) C ε = A + Cᵀ * (R + Rᵀ) * C := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [A, wordMatrix, h, Matrix.mul_add, Matrix.add_mul]
    · subst h
      simp [A, wordMatrix, Matrix.mul_add, Matrix.add_mul]
      ring
    · rw [Matrix.add_apply, ← hs.apply i j]
      simp [A, wordMatrix, h, h.not_gt, Matrix.mul_add, Matrix.add_mul]
  refine ⟨1 + N, 1 - N, ?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hN]; simp
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hN]; simp
  have hAN : A * N = Cᵀ * R * C := mul_nonsing_inv_cancel_left _ _ h.isUnit_det
  have hNA : Nᵀ * A = Cᵀ * Rᵀ * C := by
    calc Nᵀ * A = Nᵀ * Aᵀ := by rw [hA.eq]
      _ = (A * N)ᵀ := (transpose_mul _ _).symm
      _ = _ := by simp [hAN, Matrix.transpose_mul, Matrix.mul_assoc]
  have hNAN : Nᵀ * A * N = 0 := by
    rw [hNA]
    calc Cᵀ * Rᵀ * C * N = Cᵀ * Rᵀ * (C * A⁻¹ * Cᵀ) * R * C := by simp [N, Matrix.mul_assoc]
      _ = 0 := by rw [h.mul_inv_mul_transpose]; simp
  rw [hA', transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, hNAN, hAN, hNA]
  simp [Matrix.mul_add, Matrix.add_mul]
  abel

/-- The signature of a closed word depends on the pairing only through its skew part and the
parities of its diagonal. -/
theorem signature_eq_of_seifert [LinearOrder m] (h : IsClosedWord S C ε) {S' : Matrix m m ℤ}
    (hω : S' - S'ᵀ = S - Sᵀ) (hq : ∀ a, (2 : ℤ) ∣ S' a a - S a a) :
    Canon.IntegralForm.signature (wordMatrix S' C ε) =
      Canon.IntegralForm.signature (wordMatrix S C ε) := by
  set P := S' - S
  set R : Matrix m m ℤ := Matrix.of fun a b => if a < b then P a b else if a = b then P a a / 2
    else 0
  have hP : P.IsSymm := by
    refine Matrix.IsSymm.ext fun a b => ?_
    have := congrFun (congrFun hω a) b
    simp [P] at this ⊢
    linarith
  have : S' = S + (R + Rᵀ) := by
    ext a b
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [R, P, hab, hab.not_gt, hab.ne']
    · subst hab
      obtain ⟨d, hd⟩ := hq a
      simp [R, P, hd]
      omega
    · have := hP.apply a b
      simp [P] at this
      simp [R, P, hab, hab.not_gt, hab.ne']
      linarith
  rw [this]
  exact (h.matrixCongruent_of_seifert R).signature_eq

end IsClosedWord

variable {C₁ : Matrix m (Fin n) ℤ} {C₂ : Matrix m (Fin k) ℤ} {ε₁ : Fin n → ℤˣ} {ε₂ : Fin k → ℤˣ}

omit [DecidableEq m] in
/-- The linking matrix of a concatenation, in blocks. -/
theorem wordMatrix_append_submatrix :
    (wordMatrix S (Matrix.of fun a => Fin.append (C₁ a) (C₂ a)) (Fin.append ε₁ ε₂)).submatrix
        finSumFinEquiv finSumFinEquiv =
      fromBlocks (wordMatrix S C₁ ε₁) (C₁ᵀ * S * C₂) (C₁ᵀ * S * C₂)ᵀ (wordMatrix S C₂ ε₂) := by
  have hlr : ∀ (i : Fin n) (j : Fin k), Fin.castAdd k i < Fin.natAdd n j := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hll : ∀ i j : Fin n, (Fin.castAdd k i < Fin.castAdd k j) = (i < j) := fun i j => rfl
  have hrr : ∀ i j : Fin k, (Fin.natAdd n i < Fin.natAdd n j) = (i < j) := fun i j => by
    rw [Fin.lt_def, Fin.lt_def]; simp
  ext (i | i) (j | j) <;>
    simp [wordMatrix, Matrix.mul_apply, hlr, (hlr _ _).not_gt, hll, hrr, Finset.mul_sum,
      mul_comm, mul_left_comm]

omit [DecidableEq m] in
/-- The signature of the concatenation of closed words is the sum of theirs. -/
theorem IsClosedWord.signature_append (h₁ : IsClosedWord S C₁ ε₁) :
    Canon.IntegralForm.signature
        (wordMatrix S (Matrix.of fun a => Fin.append (C₁ a) (C₂ a)) (Fin.append ε₁ ε₂)) =
      Canon.IntegralForm.signature (wordMatrix S C₁ ε₁) +
        Canon.IntegralForm.signature (wordMatrix S C₂ ε₂) := by
  rw [← Canon.IntegralForm.signature_submatrix_equiv finSumFinEquiv, wordMatrix_append_submatrix]
  set A₁ := wordMatrix S C₁ ε₁
  set B := C₁ᵀ * S * C₂
  set N := A₁⁻¹ * B
  have hAN : A₁ * N = B := mul_nonsing_inv_cancel_left _ _ h₁.isUnit_det
  have hBN : Bᵀ * N = 0 := by
    calc Bᵀ * N = C₂ᵀ * Sᵀ * (C₁ * A₁⁻¹ * C₁ᵀ) * S * C₂ := by
          simp [B, N, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h₁.mul_inv_mul_transpose]; simp
  have hNA : Nᵀ * A₁ = Bᵀ := by
    conv_lhs => rw [← show A₁ᵀ = A₁ from (isSymm_wordMatrix S C₁ ε₁).eq]
    rw [← transpose_mul, hAN]
  have hc : Canon.MatrixCongruent (fromBlocks A₁ 0 0 (wordMatrix S C₂ ε₂))
      (fromBlocks A₁ B Bᵀ (wordMatrix S C₂ ε₂)) := by
    refine ⟨fromBlocks 1 N 0 1, fromBlocks 1 (-N) 0 1, ?_, ?_, ?_⟩
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_transpose, fromBlocks_multiply, hNA, hAN, hBN]
  rw [hc.signature_eq]
  obtain ⟨hp, hn⟩ := Canon.IntegralForm.sigPos_fromBlocks A₁ (wordMatrix S C₂ ε₂)
  simp only [Canon.IntegralForm.signature, hp, hn]
  push_cast
  ring

omit [DecidableEq m] in
/-- A word along curves of odd self-pairing has an even linking matrix. -/
theorem isEven_wordMatrix (hq : ∀ i, Odd ((Cᵀ * S * C) i i)) :
    Canon.IntegralForm.IsEven (wordMatrix S C ε) := by
  refine ⟨isSymm_wordMatrix S C ε, fun i => ?_⟩
  obtain ⟨d, hd⟩ := hq i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [wordMatrix, h, hd, parity_simps]

variable {S C ε}

omit [DecidableEq m] in
/-- A closed word along curves of odd self-pairing has the Rokhlin value of its residue. -/
theorem IsClosedWord.hasRokhlinValue (h : IsClosedWord S C ε)
    (hq : ∀ i, Odd ((Cᵀ * S * C) i i)) :
    Canon.IntegralForm.HasRokhlinValue (wordMatrix S C ε) (wordResidue S C ε) :=
  ⟨isEven_wordMatrix S C ε hq, ⟨isSymm_wordMatrix S C ε, h.isUnit_det⟩, _,
    (Int.mul_ediv_cancel' (Canon.IntegralForm.eight_dvd_signature (isEven_wordMatrix S C ε hq)
      h.isUnit_det)).symm, rfl⟩

omit [DecidableEq m] in
/-- The residue of a concatenation of closed words is the sum of theirs. -/
theorem IsClosedWord.wordResidue_append (h₁ : IsClosedWord S C₁ ε₁)
    (hq₁ : ∀ i, Odd ((C₁ᵀ * S * C₁) i i)) :
    wordResidue S (Matrix.of fun a => Fin.append (C₁ a) (C₂ a)) (Fin.append ε₁ ε₂) =
      wordResidue S C₁ ε₁ + wordResidue S C₂ ε₂ := by
  rw [wordResidue, h₁.signature_append S, Int.add_ediv_of_dvd_left
    (Canon.IntegralForm.eight_dvd_signature (isEven_wordMatrix S C₁ ε₁ hq₁) h₁.isUnit_det),
    Int.cast_add]
  rfl

end StableMappingClass.BirmanCraggs
