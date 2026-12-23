import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Sanity
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Complex Matrix Kronecker

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Majorana

open MajoranaSanity

/-- The two Jordan–Wigner annihilation operators on `ℂ⁴`. -/
def jw (m : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ := MajoranaSanity.twoModes.a ((), m)

lemma jw_anticomm (m n : Fin 2) : jw m * jw n + jw n * jw m = 0 :=
  MajoranaSanity.twoModes.anticomm ((), m) ((), n)

lemma jw_anticomm_star (m n : Fin 2) :
    jw m * star (jw n) + star (jw n) * jw m = if m = n then 1 else 0 := by
  have h := MajoranaSanity.twoModes.anticomm_star ((), m) ((), n)
  simp only [Prod.mk.injEq, true_and] at h
  exact h

/-- Two fermionic modes on `ℂ⁴` (Kitaev, §2.1, eq. 8).
Catalogue: qt-def-majorana-operator. -/
def twoModes : FermionicModes (Fin 2) (Matrix (Fin 4) (Fin 4) ℂ) where
  a := jw
  anticomm := jw_anticomm
  anticomm_star := jw_anticomm_star

lemma twoModes_a0 : twoModes.a 0 = aX := rfl

lemma twoModes_a1 : twoModes.a 1 = aZ := rfl

lemma twoModes_maj00 : twoModes.majorana (0, 0) = BX := by
  rw [FermionicModes.majorana]
  simp only [Matrix.cons_val_zero, twoModes_a0]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])

lemma twoModes_maj01 : twoModes.majorana (0, 1) = BY := by
  rw [FermionicModes.majorana]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, twoModes_a0]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])

lemma twoModes_maj10 : twoModes.majorana (1, 0) = BZ := by
  rw [FermionicModes.majorana]
  simp only [Matrix.cons_val_zero, twoModes_a1]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])

lemma twoModes_maj11 : twoModes.majorana (1, 1) = CC := by
  rw [FermionicModes.majorana]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, twoModes_a1]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

lemma BX_star : star BX = BX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.star_apply]; simp [BX])

lemma BX_sq : BX * BX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BX])

lemma BY_star : star BY = BY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.star_apply]; simp [BY])

lemma BY_sq : BY * BY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BY])

lemma BZ_star : star BZ = BZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.star_apply]; simp [BZ])

lemma BZ_sq : BZ * BZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ])

lemma CC_star : star CC = CC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.star_apply]; simp [CC])

lemma CC_sq : CC * CC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [CC])

lemma BX_BY : BX * BY = -(BY * BX) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BY])

lemma BY_BX : BY * BX = -(BX * BY) := by rw [BX_BY, neg_neg]

lemma BX_BZ : BX * BZ = -(BZ * BX) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BZ])

lemma BZ_BX : BZ * BX = -(BX * BZ) := by rw [BX_BZ, neg_neg]

lemma BX_CC : BX * CC = -(CC * BX) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, CC])

lemma CC_BX : CC * BX = -(BX * CC) := by rw [BX_CC, neg_neg]

lemma BY_BZ : BY * BZ = -(BZ * BY) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BY, BZ])

lemma BZ_BY : BZ * BY = -(BY * BZ) := by rw [BY_BZ, neg_neg]

lemma BY_CC : BY * CC = -(CC * BY) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BY, CC])

lemma CC_BY : CC * BY = -(BY * CC) := by rw [BY_CC, neg_neg]

lemma BZ_CC : BZ * CC = -(CC * BZ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, CC])

lemma CC_BZ : CC * BZ = -(BZ * CC) := by rw [BZ_CC, neg_neg]

/-- The four Majorana operators `b^x, b^y, b^z, c` of two fermionic modes on `ℂ⁴`: Hermitian,
squaring to `1`, pairwise anticommuting.
Catalogue: qt-def-majorana-operator. -/
theorem twoModes_isMajoranaFamily : IsMajoranaFamily twoModes.majorana where
  star_eq := by
    simp only [Prod.forall, Fin.forall_fin_two, twoModes_maj00, twoModes_maj01, twoModes_maj10,
      twoModes_maj11]
    exact ⟨⟨BX_star, BY_star⟩, BZ_star, CC_star⟩
  mul_self := by
    simp only [Prod.forall, Fin.forall_fin_two, twoModes_maj00, twoModes_maj01, twoModes_maj10,
      twoModes_maj11]
    exact ⟨⟨BX_sq, BY_sq⟩, BZ_sq, CC_sq⟩
  anticomm := by
    simp only [Prod.forall, Fin.forall_fin_two, twoModes_maj00, twoModes_maj01, twoModes_maj10,
      twoModes_maj11]
    and_intros
    all_goals intro h
    all_goals first
      | exact absurd rfl h
      | exact BX_BY
      | exact BY_BX
      | exact BX_BZ
      | exact BZ_BX
      | exact BX_CC
      | exact CC_BX
      | exact BY_BZ
      | exact BZ_BY
      | exact BY_CC
      | exact CC_BY
      | exact BZ_CC
      | exact CC_BZ

lemma DD_star : star DD = DD := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [DD])

lemma DD_sq : DD * DD = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [DD])

lemma jw_DD (m : Fin 2) : jw m * DD + DD * jw m = 0 := by
  fin_cases m <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
       simp [jw, MajoranaSanity.twoModes, DD, aX, aZ]))

lemma DD_jw_star (m : Fin 2) : DD * star (jw m) + star (jw m) * DD = 0 := by
  have h := congrArg star (jw_DD m)
  rwa [star_add, star_mul, star_mul, DD_star, star_zero] at h

lemma star_kron (X Y : Matrix (Fin 4) (Fin 4) ℂ) : star (X ⊗ₖ Y) = star X ⊗ₖ star Y := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

/-- The annihilation operators of the four modes of two spins on `ℂ⁴ ⊗ ℂ⁴`: spin `0` by
`a ⊗ 1`, spin `1` by `DD ⊗ a`. -/
def twoSpinA (p : Fin 2 × Fin 2) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  if p.1 = 0 then jw p.2 ⊗ₖ 1 else DD ⊗ₖ jw p.2

lemma twoSpinA_zero (m : Fin 2) : twoSpinA (0, m) = jw m ⊗ₖ 1 := if_pos rfl

lemma twoSpinA_one (m : Fin 2) : twoSpinA (1, m) = DD ⊗ₖ jw m := by simp [twoSpinA]

lemma twoSpinA_anticomm (p q : Fin 2 × Fin 2) :
    twoSpinA p * twoSpinA q + twoSpinA q * twoSpinA p = 0 := by
  obtain ⟨j, m⟩ := p
  obtain ⟨k, n⟩ := q
  revert j k
  simp only [Fin.forall_fin_two, twoSpinA_zero, twoSpinA_one, ← mul_kronecker_mul, one_mul,
    mul_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← add_kronecker, jw_anticomm, zero_kronecker]
  · rw [← add_kronecker, jw_DD, zero_kronecker]
  · rw [← add_kronecker, add_comm, jw_DD, zero_kronecker]
  · rw [← kronecker_add, jw_anticomm, kronecker_zero]

lemma twoSpinA_anticomm_star (p q : Fin 2 × Fin 2) :
    twoSpinA p * star (twoSpinA q) + star (twoSpinA q) * twoSpinA p =
      if p = q then 1 else 0 := by
  obtain ⟨j, m⟩ := p
  obtain ⟨k, n⟩ := q
  revert j k
  simp only [Fin.forall_fin_two, twoSpinA_zero, twoSpinA_one, star_kron, star_one, DD_star,
    ← mul_kronecker_mul, one_mul, mul_one, DD_sq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← add_kronecker, jw_anticomm_star]
    by_cases h : m = n <;> simp [h]
  · rw [← add_kronecker, jw_DD, zero_kronecker]
    simp
  · rw [← add_kronecker, DD_jw_star, zero_kronecker]
    simp
  · rw [← kronecker_add, jw_anticomm_star]
    by_cases h : m = n <;> simp [h]

/-- The four fermionic modes of two spins on the Fock space `ℂ⁴ ⊗ ℂ⁴`. -/
def fourModes : FermionicModes (Fin 2 × Fin 2) (Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) where
  a := twoSpinA
  anticomm := twoSpinA_anticomm
  anticomm_star := twoSpinA_anticomm_star

/-- Two spins-1/2 in their Majorana representation on the `16`-dimensional Fock space
`ℂ⁴ ⊗ ℂ⁴` of four modes.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
def twoSpins : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4) := ⟨fourModes, by simp⟩

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Majorana

end

