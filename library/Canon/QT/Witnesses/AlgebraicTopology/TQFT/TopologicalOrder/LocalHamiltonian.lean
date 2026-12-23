import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Dist

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian

open Matrix QuantumComputing

local notation "Op[" n "]" => Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- The open chain of `n` qubits: `d(i, j) = |i - j|`, the graph distance of the path graph. -/
def chainGeometry (n : ℕ) : QubitGeometry n where
  toFun i j := Nat.dist i j
  refl' _ := Nat.dist_self _
  symm' _ _ := Nat.dist_comm _ _
  triangle' _ _ _ := Nat.dist.triangle_inequality _ _ _
  eq_of_dist_eq_zero _ _ h := Fin.ext (Nat.eq_of_dist_eq_zero h)

/-- The open chain of four qubits, `d(i, j) = |i - j|` (one-dimensional lattice, four sites). -/
def chainGeometryFour : QubitGeometry 4 := chainGeometry 4

/-- A diagonal operator whose diagonal depends only on the qubits in `T` is supported on `T`. -/
lemma isSupportedOn_diagonal {n : ℕ} (T : Finset (Fin n)) (g : (T → Fin 2) → ℂ) :
    IsSupportedOn T (diagonal fun x => g fun i => x i) := by
  refine ⟨diagonal g, fun x y => ?_⟩
  by_cases h : x = y
  · subst h
    simp
  · rw [diagonal_apply_ne _ h]
    split_ifs with hT
    · refine (diagonal_apply_ne _ fun hr => h (funext fun i => ?_)).symm
      by_cases hi : i ∈ T
      · exact congrFun hr ⟨i, hi⟩
      · exact hT i hi
    · rfl

/-- A diagonal operator with unimodular entries is unitary. -/
lemma diagonal_mem_unitaryGroup {n : ℕ} (d : (Fin n → Fin 2) → ℂ) (hd : ∀ x, star (d x) * d x = 1) :
    diagonal d ∈ unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  exact congrArg diagonal (funext hd)

/-- The controlled-`Z` gate on the qubits `a, b`: `-1` on `x_a = x_b = 1`, `1` elsewhere. -/
def czOn {n : ℕ} (a b : Fin n) : Op[n] :=
  diagonal fun x => if x a = 1 ∧ x b = 1 then -1 else 1

lemma czOn_mem_unitaryGroup {n : ℕ} (a b : Fin n) : czOn a b ∈ unitaryGroup (Fin n → Fin 2) ℂ :=
  diagonal_mem_unitaryGroup _ fun x => by split_ifs <;> simp

lemma isSupportedOn_czOn {n : ℕ} (a b : Fin n) : IsSupportedOn {a, b} (czOn a b) :=
  isSupportedOn_diagonal {a, b} fun u =>
    if u ⟨a, by simp⟩ = 1 ∧ u ⟨b, by simp⟩ = 1 then -1 else 1

/-- The supports `{0, 1}` and `{2, 3}` of the brick layer. -/
def brickSupport : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]

/-- The layer of range `1` on the four-qubit chain with the controlled-`Z` gates on the
nearest-neighbour pairs `{0, 1}` and `{2, 3}`. -/
def czBrickLayer : LocalLayer 4 1 chainGeometryFour where
  size := 2
  support := brickSupport
  gate := ![czOn 0 1, czOn 2 3]
  unitary j := by
    fin_cases j
    · exact czOn_mem_unitaryGroup 0 1
    · exact czOn_mem_unitaryGroup 2 3
  supportedOn j := by
    fin_cases j
    · exact isSupportedOn_czOn 0 1
    · exact isSupportedOn_czOn 2 3
  diam_le j x hx y hy := by
    change Nat.dist x y ≤ 1
    fin_cases j <;> simp only [brickSupport, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  disjoint i j h := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · decide
    · decide
    · exact absurd rfl h

/-- Flipping the qubits in `S`, as a function. -/
def flipFun {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i ∈ S then x i + 1 else x i

lemma flipFun_flipFun {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    flipFun S (flipFun S x) = x := by
  funext i
  simp only [flipFun]
  split_ifs
  · generalize x i = b
    revert b
    decide
  · rfl

/-- Flipping the qubits in `S` (an involution). -/
def flipPerm {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n → Fin 2) where
  toFun := flipFun S
  invFun := flipFun S
  left_inv := flipFun_flipFun S
  right_inv := flipFun_flipFun S

/-- The product `∏_{i ∈ S} σ^x_i` of Pauli `σ^x`s, the permutation matrix of `flipPerm S`. -/
def flipOp {n : ℕ} (S : Finset (Fin n)) : Op[n] :=
  (flipPerm S).toPEquiv.toMatrix

lemma flipPerm_symm {n : ℕ} (S : Finset (Fin n)) : (flipPerm S).symm = flipPerm S := rfl

lemma flipPerm_apply_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    flipPerm S (flipPerm S x) = x :=
  flipFun_flipFun S x

lemma flipOp_commute {n : ℕ} (S S' : Finset (Fin n)) : Commute (flipOp S) (flipOp S') := by
  have h : (flipPerm S).trans (flipPerm S') = (flipPerm S').trans (flipPerm S) := by
    ext x i
    simp only [Equiv.trans_apply, flipPerm, Equiv.coe_fn_mk, flipFun]
    split_ifs <;> rfl
  show _ * _ = _ * _
  rw [flipOp, flipOp, ← PEquiv.toMatrix_trans, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans,
    ← Equiv.toPEquiv_trans, h]

/-- `∏_{i ∈ S} σ^x_i` commutes with a diagonal operator invariant under flipping `S`. -/
lemma flipOp_commute_diagonal {n : ℕ} (S : Finset (Fin n)) (d : (Fin n → Fin 2) → ℂ)
    (hd : ∀ x, d (flipPerm S x) = d x) : Commute (flipOp S) (diagonal d) := by
  show _ * _ = _ * _
  rw [flipOp, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, flipPerm_symm]
  ext x y
  simp only [submatrix_apply, id, diagonal_apply]
  by_cases h : flipPerm S x = y
  · subst h
    rw [if_pos rfl, if_pos (flipPerm_apply_apply S x).symm, hd]
  · rw [if_neg h, if_neg fun h' => h (by rw [h', flipPerm_apply_apply])]

/-- The projector `Π_b[s]` onto `x_s = b` (no charge at `s` for `b = 0`, a charge for `b = 1`). -/
def siteProj {n : ℕ} (b : Fin 2) (s : Fin n) : Op[n] :=
  diagonal fun x => if x s = b then 1 else 0

lemma siteProj_commute_flipOp {n : ℕ} (b : Fin 2) (s : Fin n) (S : Finset (Fin n)) (hs : s ∉ S) :
    Commute (siteProj b s) (flipOp S) :=
  (flipOp_commute_diagonal S _ fun x => by simp [flipPerm, flipFun, hs]).symm

/-- `ℤ/2` charges on a chain of three qubits: `Π_b[s]` projects onto `x_s = b`, the vacuum is
`b = 0`; `Y = σ^x_1 σ^x_2` on `[1,2]` and `Z = σ^x_2 σ^x_3` on `[2,3]` (points `0, 1, 2`), so that
`X = Y Z = σ^x_1 σ^x_3` moves a charge from `3` to `1` through `2`. -/
def chainTransport : ParticleTransport Op[3] (Fin 2) where
  vacuum := 0
  proj := siteProj
  proj_idem b s := by
    rw [IsIdempotentElem, siteProj, diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  proj_orth b c s h := by
    rw [siteProj, siteProj, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext x
    split_ifs with h1 h2 <;> simp_all
  proj_comm b c s t _ := by
    show _ * _ = _ * _
    rw [siteProj, siteProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp_rw [mul_comm]
  size := 1
  left _ := flipOp {0, 1}
  right _ := flipOp {1, 2}
  left_comm_right _ _ := flipOp_commute _ _
  left_comm_proj b _ := (siteProj_commute_flipOp b 2 {0, 1} (by decide)).symm
  right_comm_proj b _ := (siteProj_commute_flipOp b 0 {1, 2} (by decide)).symm

/-- The localized transport `X''` of a charge is not zero: it sends `|001⟩` (a charge at `3`) to
`|100⟩` (a charge at `1`). -/
theorem chainTransport_localized_ne_zero : chainTransport.localized 1 ≠ 0 := by
  intro h
  have hX : chainTransport.operator = flipOp {0, 1} * flipOp {1, 2} := by
    show ∑ _k : Fin 1, flipOp {0, 1} * flipOp {1, 2} = _
    rw [Fin.sum_univ_one]
  have h1 : flipPerm {0, 1} ![1, 0, 0] = ![0, 1, 0] := by
    funext i; fin_cases i <;> decide
  have h2 : flipPerm {1, 2} ![0, 1, 0] = ![0, 0, 1] := by
    funext i; fin_cases i <;> decide
  have key : (chainTransport.localized 1 *ᵥ Pi.single ![0, 0, 1] 1) ![1, 0, 0] = 1 := by
    rw [ParticleTransport.localized, hX]
    simp only [chainTransport, ← mulVec_mulVec, siteProj, flipOp, mulVec_diagonal,
      PEquiv.toMatrix_toPEquiv_mulVec, Function.comp_apply, h1, h2]
    simp
  rw [h, zero_mulVec] at key
  exact zero_ne_one key

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian

end
