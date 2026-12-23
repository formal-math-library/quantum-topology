import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode.Sanity
import Mathlib.LinearAlgebra.Matrix.Kronecker


open Complex MajoranaSanity
open scoped Matrix Kronecker

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode


def PP : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

def mode : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![aX, aZ]

lemma mode_zero : mode 0 = aX := rfl
lemma mode_one : mode 1 = aZ := rfl

lemma PP_star : star PP = PP := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [PP])
lemma PP_sq : PP * PP = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [PP])

lemma aX_PP : aX * PP + PP * aX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [aX, PP])
lemma aZ_PP : aZ * PP + PP * aZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [aZ, PP])
lemma PP_star_aX : PP * star aX + star aX * PP = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
      Matrix.star_apply]
     simp [aX, PP])
lemma PP_star_aZ : PP * star aZ + star aZ * PP = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
      Matrix.star_apply]
     simp [aZ, PP])

lemma mode_PP (k : Fin 2) : mode k * PP + PP * mode k = 0 := by
  fin_cases k <;> simp [mode, aX_PP, aZ_PP]
lemma PP_star_mode (k : Fin 2) : PP * star (mode k) + star (mode k) * PP = 0 := by
  fin_cases k <;> simp [mode, PP_star_aX, PP_star_aZ]
lemma mode_anticomm (k l : Fin 2) : mode k * mode l + mode l * mode k = 0 := by
  fin_cases k <;> fin_cases l <;> simp [mode, aX_aX, aZ_aZ, aX_aZ, aZ_aX]
lemma mode_anticomm_star (k l : Fin 2) :
    mode k * star (mode l) + star (mode l) * mode k = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [mode, aX_star_aX, aZ_star_aZ, aX_star_aZ, aZ_star_aX]


lemma star_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

lemma sub_kronecker {m n : Type*} (A A' : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext i j; simp [sub_mul]

lemma kronecker_sub {m n : Type*} (A : Matrix m m ℂ) (B B' : Matrix n n ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext i j; simp [mul_sub]

lemma map_conj_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kronecker_apply]

lemma kronecker_mulVec_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) (w : m × n → ℂ) (i : m) (j : n) :
    ((A ⊗ₖ B) *ᵥ w) (i, j) = (A *ᵥ fun k => (B *ᵥ fun l => w (k, l)) j) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Finset.mul_sum, mul_assoc]

lemma conj_mulVec {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    (fun p => star ((M *ᵥ v) p)) = M.map (starRingEnd ℂ) *ᵥ fun p => star (v p) := by
  funext p
  exact RingHom.map_mulVec (starRingEnd ℂ) M v p


def modeTwo (p : Fin 2 × Fin 2) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  ![mode p.2 ⊗ₖ 1, PP ⊗ₖ mode p.2] p.1

lemma modeTwo_zero (k : Fin 2) : modeTwo (0, k) = mode k ⊗ₖ 1 := by simp [modeTwo]
lemma modeTwo_one (k : Fin 2) : modeTwo (1, k) = PP ⊗ₖ mode k := by simp [modeTwo]

lemma h00 (k l : Fin 2) :
    (mode k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (mode l ⊗ₖ 1) +
      (mode l ⊗ₖ 1) * (mode k ⊗ₖ 1) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker,
    mode_anticomm, Matrix.zero_kronecker]
lemma h01 (k l : Fin 2) :
    (mode k ⊗ₖ 1) * (PP ⊗ₖ mode l) + (PP ⊗ₖ mode l) * (mode k ⊗ₖ 1) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    ← Matrix.add_kronecker, mode_PP, Matrix.zero_kronecker]
lemma h10 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * (mode l ⊗ₖ 1) + (mode l ⊗ₖ 1) * (PP ⊗ₖ mode k) = 0 := by
  rw [add_comm, h01]
lemma h11 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * (PP ⊗ₖ mode l) + (PP ⊗ₖ mode l) * (PP ⊗ₖ mode k) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, PP_sq, ← Matrix.kronecker_add,
    mode_anticomm, Matrix.kronecker_zero]

lemma s00 (k l : Fin 2) :
    (mode k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * star (mode l ⊗ₖ 1) +
      star (mode l ⊗ₖ 1) * (mode k ⊗ₖ 1) = if k = l then 1 else 0 := by
  rw [star_kronecker, star_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    ← Matrix.add_kronecker, mode_anticomm_star]
  split_ifs
  · exact Matrix.one_kronecker_one
  · exact Matrix.zero_kronecker _
lemma s01 (k l : Fin 2) :
    (mode k ⊗ₖ 1) * star (PP ⊗ₖ mode l) + star (PP ⊗ₖ mode l) * (mode k ⊗ₖ 1) = 0 := by
  rw [star_kronecker, PP_star, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    mul_one, ← Matrix.add_kronecker, mode_PP, Matrix.zero_kronecker]
lemma s10 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * star (mode l ⊗ₖ 1) + star (mode l ⊗ₖ 1) * (PP ⊗ₖ mode k) = 0 := by
  rw [star_kronecker, star_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    one_mul, ← Matrix.add_kronecker, PP_star_mode, Matrix.zero_kronecker]
lemma s11 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * star (PP ⊗ₖ mode l) + star (PP ⊗ₖ mode l) * (PP ⊗ₖ mode k) =
      if k = l then 1 else 0 := by
  rw [star_kronecker, PP_star, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, PP_sq,
    ← Matrix.kronecker_add, mode_anticomm_star]
  split_ifs
  · exact Matrix.one_kronecker_one
  · exact Matrix.kronecker_zero _

def twoSpins : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4) where
  modes :=
    { a := modeTwo
      anticomm := by
        rintro ⟨j, k⟩ ⟨j', k'⟩
        fin_cases j <;> fin_cases j' <;> simp [modeTwo, h00, h01, h10, h11]
      anticomm_star := by
        rintro ⟨j, k⟩ ⟨j', k'⟩
        fin_cases j <;> fin_cases j' <;> simp [modeTwo, s00, s01, s10, s11] }
  card_eq := by simp


lemma aX_add_star : aX + star aX = BX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])
lemma aX_sub_star : (-I) • (aX - star aX) = BY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])
lemma aZ_add_star : aZ + star aZ = BZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])
lemma aZ_sub_star : (-I) • (aZ - star aZ) = CC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

lemma twoSpins_b_zero_x : twoSpins.b 0 0 = BX ⊗ₖ 1 := by
  change modeTwo (0, 0) + star (modeTwo (0, 0)) = BX ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← Matrix.add_kronecker, mode_zero, aX_add_star]
lemma twoSpins_b_zero_y : twoSpins.b 0 1 = BY ⊗ₖ 1 := by
  change (-I) • (modeTwo (0, 0) - star (modeTwo (0, 0))) = BY ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← sub_kronecker, ← Matrix.smul_kronecker, mode_zero,
    aX_sub_star]
lemma twoSpins_b_zero_z : twoSpins.b 0 2 = BZ ⊗ₖ 1 := by
  change modeTwo (0, 1) + star (modeTwo (0, 1)) = BZ ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← Matrix.add_kronecker, mode_one, aZ_add_star]
lemma twoSpins_c_zero : twoSpins.c 0 = CC ⊗ₖ 1 := by
  change (-I) • (modeTwo (0, 1) - star (modeTwo (0, 1))) = CC ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← sub_kronecker, ← Matrix.smul_kronecker, mode_one,
    aZ_sub_star]

lemma twoSpins_b_one_x : twoSpins.b 1 0 = PP ⊗ₖ BX := by
  change modeTwo (1, 0) + star (modeTwo (1, 0)) = PP ⊗ₖ BX
  rw [modeTwo_one, star_kronecker, PP_star, ← Matrix.kronecker_add, mode_zero, aX_add_star]
lemma twoSpins_b_one_y : twoSpins.b 1 1 = PP ⊗ₖ BY := by
  change (-I) • (modeTwo (1, 0) - star (modeTwo (1, 0))) = PP ⊗ₖ BY
  rw [modeTwo_one, star_kronecker, PP_star, ← kronecker_sub, ← Matrix.kronecker_smul, mode_zero,
    aX_sub_star]
lemma twoSpins_b_one_z : twoSpins.b 1 2 = PP ⊗ₖ BZ := by
  change modeTwo (1, 1) + star (modeTwo (1, 1)) = PP ⊗ₖ BZ
  rw [modeTwo_one, star_kronecker, PP_star, ← Matrix.kronecker_add, mode_one, aZ_add_star]
lemma twoSpins_c_one : twoSpins.c 1 = PP ⊗ₖ CC := by
  change (-I) • (modeTwo (1, 1) - star (modeTwo (1, 1))) = PP ⊗ₖ CC
  rw [modeTwo_one, star_kronecker, PP_star, ← kronecker_sub, ← Matrix.kronecker_smul, mode_one,
    aZ_sub_star]


def QQ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

def perm4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

def sign4 : Fin 4 → ℂ := ![1, -1, 1, -1]

lemma QQ_mulVec (v : Fin 4 → ℂ) (i : Fin 4) : (QQ *ᵥ v) i = sign4 i * v (perm4 i) := by
  fin_cases i <;> simp [QQ, sign4, perm4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma QQ_conj_BX : QQ * BX.map (starRingEnd ℂ) = BX * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BX])
lemma QQ_conj_BY : QQ * BY.map (starRingEnd ℂ) = BY * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BY])
lemma QQ_conj_BZ : QQ * BZ.map (starRingEnd ℂ) = BZ * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BZ])
lemma QQ_conj_CC : QQ * CC.map (starRingEnd ℂ) = CC * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, CC])
lemma QQ_conj_PP : QQ * PP.map (starRingEnd ℂ) = PP * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, PP])
lemma QQ_conj_one : QQ * (1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ) = 1 * QQ := by
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]

lemma kron_conj_comm {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : QQ * A.map (starRingEnd ℂ) = A * QQ)
    (hB : QQ * B.map (starRingEnd ℂ) = B * QQ) :
    (QQ ⊗ₖ QQ) * (A ⊗ₖ B).map (starRingEnd ℂ) = (A ⊗ₖ B) * (QQ ⊗ₖ QQ) := by
  rw [map_conj_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.mul_kronecker_mul]


def perm16 (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 := (perm4 p.1, perm4 p.2)

def sign16 (p : Fin 4 × Fin 4) : ℂ := sign4 p.1 * sign4 p.2

lemma perm16_perm16 : ∀ p, perm16 (perm16 p) = p := by decide

def perm16Equiv : Equiv.Perm (Fin 4 × Fin 4) := Function.Involutive.toPerm perm16 perm16_perm16

lemma norm_sign16 (p : Fin 4 × Fin 4) : ‖sign16 p‖ = 1 := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [sign16, sign4]

lemma sign16_star_sign16 (p : Fin 4 × Fin 4) : sign16 p * star (sign16 (perm16 p)) = 1 := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [sign16, sign4, perm16, perm4]

lemma sign16_star_cancel (p : Fin 4 × Fin 4) (x : ℂ) :
    sign16 p * star (sign16 (perm16 p) * star x) = x := by
  rw [star_mul', star_star]
  linear_combination x * sign16_star_sign16 p

lemma kron_QQ_mulVec (w : Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4) :
    ((QQ ⊗ₖ QQ) *ᵥ w) p = sign16 p * w (perm16 p) := by
  obtain ⟨i, j⟩ := p
  rw [kronecker_mulVec_apply, QQ_mulVec, QQ_mulVec]
  simp only [sign16, perm16, mul_assoc]

def tFun (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 ((QQ ⊗ₖ QQ) *ᵥ fun p => star (ψ p))

lemma tFun_apply (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) (p : Fin 4 × Fin 4) :
    tFun ψ p = sign16 p * star (ψ (perm16 p)) := by
  simp only [tFun, PiLp.toLp_apply, kron_QQ_mulVec]

lemma tFun_toEuclideanLin {g : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hg : (QQ ⊗ₖ QQ) * g.map (starRingEnd ℂ) = g * (QQ ⊗ₖ QQ))
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    tFun (Matrix.toEuclideanLin g ψ) = Matrix.toEuclideanLin g (tFun ψ) := by
  simp only [tFun, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, PiLp.toLp_apply]
  rw [conj_mulVec, Matrix.mulVec_mulVec _ (QQ ⊗ₖ QQ) (g.map (starRingEnd ℂ)), hg,
    ← Matrix.mulVec_mulVec]

def tOp : EuclideanSpace ℂ (Fin 4 × Fin 4) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 4) where
  toFun := tFun
  invFun := tFun
  map_add' ψ φ := by
    ext p; simp only [tFun_apply, PiLp.add_apply, star_add, mul_add]
  map_smul' c ψ := by
    ext p
    simp only [tFun_apply, PiLp.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply]
    ring
  left_inv ψ := by
    ext p; rw [tFun_apply, tFun_apply, perm16_perm16, sign16_star_cancel]
  right_inv ψ := by
    ext p; rw [tFun_apply, tFun_apply, perm16_perm16, sign16_star_cancel]
  norm_map' ψ := by
    show ‖tFun ψ‖ = ‖ψ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [tFun_apply, norm_mul, norm_star, norm_sign16, one_mul]
    exact Fintype.sum_equiv perm16Equiv _ _ fun p => rfl

lemma tOp_apply (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) : tOp ψ = tFun ψ := rfl

lemma tOp_toEuclideanLin {g : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hg : (QQ ⊗ₖ QQ) * g.map (starRingEnd ℂ) = g * (QQ ⊗ₖ QQ))
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    tOp (Matrix.toEuclideanLin g ψ) = Matrix.toEuclideanLin g (tOp ψ) := by
  rw [tOp_apply, tOp_apply]
  exact tFun_toEuclideanLin hg ψ


lemma kron_conj_b (j : Fin 2) (α : Fin 3) :
    (QQ ⊗ₖ QQ) * (twoSpins.b j α).map (starRingEnd ℂ) = twoSpins.b j α * (QQ ⊗ₖ QQ) := by
  fin_cases j <;> fin_cases α <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, twoSpins_b_zero_x,
      twoSpins_b_zero_y, twoSpins_b_zero_z, twoSpins_b_one_x, twoSpins_b_one_y, twoSpins_b_one_z]
  · exact kron_conj_comm QQ_conj_BX QQ_conj_one
  · exact kron_conj_comm QQ_conj_BY QQ_conj_one
  · exact kron_conj_comm QQ_conj_BZ QQ_conj_one
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BX
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BY
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BZ

lemma kron_conj_c (j : Fin 2) :
    (QQ ⊗ₖ QQ) * (twoSpins.c j).map (starRingEnd ℂ) = twoSpins.c j * (QQ ⊗ₖ QQ) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoSpins_c_zero, twoSpins_c_one]
  · exact kron_conj_comm QQ_conj_CC QQ_conj_one
  · exact kron_conj_comm QQ_conj_PP QQ_conj_CC

def twoSpinsTimeReversal : twoSpins.TimeReversal where
  op := tOp
  map_b j α ψ := tOp_toEuclideanLin (kron_conj_b j α) ψ
  map_c j ψ := tOp_toEuclideanLin (kron_conj_c j) ψ

theorem twoSpins_timeReversal_nonempty : Nonempty twoSpins.TimeReversal :=
  ⟨twoSpinsTimeReversal⟩

theorem twoSpinsTimeReversal_map_pauli (j : Fin 2) (α : Fin 3)
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    twoSpinsTimeReversal.op (Matrix.toEuclideanLin (twoSpins.pauli j α) ψ) =
      -Matrix.toEuclideanLin (twoSpins.pauli j α) (twoSpinsTimeReversal.op ψ) :=
  ToricCodeSanity.timeReversal_map_pauli twoSpinsTimeReversal j α ψ

theorem tOp_single_ne : tOp (EuclideanSpace.single (0, 0) 1) ≠ EuclideanSpace.single (0, 0) 1 := by
  intro h
  have h0 := congr_arg (fun φ : EuclideanSpace ℂ (Fin 4 × Fin 4) => φ (0, 0)) h
  simp only [tOp_apply, tFun_apply] at h0
  simp [perm16, perm4, sign16, sign4, PiLp.single_apply] at h0

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode

end
