import Canon.Lemmas.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.Truncated
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open scoped TensorProduct Kronecker
open Matrix QuantumGroup QuantumGroup.TruncatedSl2

namespace TruncatedSl2Sanity

/-- `τ^{n/2}(E)`. -/
@[simp] lemma physicalRep_E (s : ℂˣ) (n : ℕ) : physicalRep s n (FreeAlgebra.ι ℂ Generator.E) =
    Matrix.of fun i j : Idx n => if (i : ℕ) + 1 = j then balancedInt (s ^ 2) ((n : ℤ) - i) else 0 :=
  FreeAlgebra.lift_ι_apply _ _

/-- `τ^{n/2}(F)`. -/
@[simp] lemma physicalRep_F (s : ℂˣ) (n : ℕ) : physicalRep s n (FreeAlgebra.ι ℂ Generator.F) =
    Matrix.of fun i j : Idx n => if (i : ℕ) = j + 1 then balancedInt (s ^ 2) (i : ℤ) else 0 :=
  FreeAlgebra.lift_ι_apply _ _

/-- `τ^{n/2}(K)`. -/
@[simp] lemma physicalRep_K (s : ℂˣ) (n : ℕ) : physicalRep s n (FreeAlgebra.ι ℂ Generator.K) =
    Matrix.diagonal fun j : Idx n => (((s ^ 2) ^ ((n : ℤ) - 2 * (j : ℕ)) : ℂˣ) : ℂ) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `τ^{n/2}(K⁻¹)`. -/
@[simp] lemma physicalRep_Kinv (s : ℂˣ) (n : ℕ) :
    physicalRep s n (FreeAlgebra.ι ℂ Generator.Kinv) =
      Matrix.diagonal fun j : Idx n => (((s ^ 2) ^ (2 * ((j : ℕ) : ℤ) - n) : ℂˣ) : ℂ) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `Δ_q(E)`. -/
@[simp] lemma quantumComul_E : quantumComul (FreeAlgebra.ι ℂ Generator.E) =
    1 ⊗ₜ FreeAlgebra.ι ℂ Generator.E + FreeAlgebra.ι ℂ Generator.E ⊗ₜ FreeAlgebra.ι ℂ Generator.K :=
  FreeAlgebra.lift_ι_apply _ _

/-- `Δ_q(F)`. -/
@[simp] lemma quantumComul_F : quantumComul (FreeAlgebra.ι ℂ Generator.F) =
    FreeAlgebra.ι ℂ Generator.Kinv ⊗ₜ FreeAlgebra.ι ℂ Generator.F +
      FreeAlgebra.ι ℂ Generator.F ⊗ₜ 1 :=
  FreeAlgebra.lift_ι_apply _ _

/-- `Δ_q(K)`. -/
@[simp] lemma quantumComul_K : quantumComul (FreeAlgebra.ι ℂ Generator.K) =
    FreeAlgebra.ι ℂ Generator.K ⊗ₜ FreeAlgebra.ι ℂ Generator.K :=
  FreeAlgebra.lift_ι_apply _ _

/-- `kron` on a pure tensor is the Kronecker product. -/
@[simp] lemma kron_tmul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : Matrix a a ℂ) (y : Matrix b b ℂ) : kron a b (x ⊗ₜ y) = x ⊗ₖ y := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kron, kroneckerTMulLinearEquiv_tmul]

/-- `tensorRep` on a pure tensor. -/
@[simp] lemma tensorRep_tmul (s : ℂˣ) (n m : ℕ) (x y : Words) :
    tensorRep s n m (x ⊗ₜ y) = physicalRep s n x ⊗ₖ physicalRep s m y := by
  simp [tensorRep]

/-- The blocks of `mk x` are the `τ^{n/2}(x)`. -/
@[simp] lemma coe_mk (s : ℂˣ) (p : ℕ) (x : Words) :
    ((mk s p x : truncatedSl2 s p) : PhysicalBlocks p) = fun n : Fin (p - 1) => physicalRep s n x :=
  rfl

/-- `[1] = 1`. -/
@[simp] lemma balancedInt_one (v : ℂˣ) : balancedInt v 1 = (1 : ℂ) := by simp [balancedInt]

/-- `[n] = n` at `v = 1`. -/
lemma balancedInt_one_left (n : ℕ) (hn : 0 < n) : balancedInt (1 : ℂˣ) n = n := by
  simp [balancedInt, Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < n)]

/-- `[2] = 2` at `v = 1`. -/
@[simp] lemma balancedInt_one_two : balancedInt (1 : ℂˣ) 2 = (2 : ℂ) := by
  simpa using balancedInt_one_left 2 (by norm_num)

/-- `[3] = 3` at `v = 1`. -/
@[simp] lemma balancedInt_one_three : balancedInt (1 : ℂˣ) 3 = (3 : ℂ) := by
  simpa using balancedInt_one_left 3 (by norm_num)

/-- `u(I, J)` for nonnegative spins. -/
lemma truncationBound_eq (p : ℕ) {I J : ℚ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    truncationBound p I J = min (I + J) (p - 2 - I - J) := by
  rw [truncationBound, abs_of_nonneg (add_nonneg hI hJ)]

/-- `u(0, J) = J` for every physical spin `J`: the trivial label never truncates.
Catalogue: qt-not-the-truncation-bound-u-i-j. -/
theorem truncationBound_zero_left (p : ℕ) (J : ℚ) (h0 : 0 ≤ J) (h : 2 * J ≤ p - 2) :
    truncationBound p 0 J = J := by
  rw [truncationBound, zero_add, abs_of_nonneg h0]
  exact min_eq_left (by linarith)

/-- At level `1` (`p = 3`), `u(½, ½) = 0`: `½ ⊠ ½ = 0` only.
Catalogue: qt-not-the-truncation-bound-u-i-j. -/
theorem truncationBound_level_one : truncationBound 3 (1 / 2) (1 / 2) = 0 := by
  rw [truncationBound_eq _ (by norm_num) (by norm_num)]; norm_num [min_def]

/-- At level `4` (`p = 6`), `u(1, 3/2) = 3/2`, below `I + J = 5/2`.
Catalogue: qt-not-the-truncation-bound-u-i-j. -/
theorem truncationBound_level_four : truncationBound 6 1 (3 / 2) = 3 / 2 := by
  rw [truncationBound_eq _ (by norm_num) (by norm_num)]; norm_num [min_def]

/-- At level `0` (`p = 2`) only `τ^0` is physical, so `E = 0` in `U_q^T(sl₂)`: the non-physical
`τ^{1/2}` (where `E ≠ 0`) does not factor through it.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem mk_E_level_zero (s : ℂˣ) : mk s 2 (FreeAlgebra.ι ℂ Generator.E) = 0 := by
  apply Subtype.ext; funext n; ext i j
  have hi := i.2; have hj := j.2; have hn := n.2
  simp only [coe_mk, physicalRep_E, Matrix.of_apply]
  rw [if_neg (by omega)]; rfl

/-- At level `1` (`p = 3`), `E ≠ 0` but `E² = 0` in `U_q^T(sl₂)`.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem mk_E_level_one (s : ℂˣ) : mk s 3 (FreeAlgebra.ι ℂ Generator.E) ≠ 0 ∧
    mk s 3 (FreeAlgebra.ι ℂ Generator.E) ^ 2 = 0 := by
  constructor
  · intro h
    have := congrArg (fun x : truncatedSl2 s 3 =>
      (x : PhysicalBlocks 3) ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) h
    simp at this
  · apply Subtype.ext; funext n; ext i k
    have hn := n.2; have hk := k.2
    show (physicalRep s n (FreeAlgebra.ι ℂ Generator.E) ^ 2) i k = 0
    rw [sq, Matrix.mul_apply, physicalRep_E]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Matrix.of_apply]
    split_ifs <;> first | omega | simp

/-- `K E = t² E K` in every `τ^{n/2}` (`t² = s⁴ = q`).
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem physicalRep_K_mul_E (s : ℂˣ) (n : ℕ) :
    physicalRep s n (FreeAlgebra.ι ℂ Generator.K) * physicalRep s n (FreeAlgebra.ι ℂ Generator.E) =
      ((s ^ 4 : ℂˣ) : ℂ) • (physicalRep s n (FreeAlgebra.ι ℂ Generator.E) *
        physicalRep s n (FreeAlgebra.ι ℂ Generator.K)) := by
  ext i j
  simp only [physicalRep_K, physicalRep_E, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hj : ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 := by omega
    have key : (s ^ 2) ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) =
        s ^ 4 * (s ^ 2) ^ ((n : ℤ) - 2 * (((i : ℕ) : ℤ) + 1)) := by group
    rw [hj, key, Units.val_mul]; ring
  · simp

/-- `(t - t⁻¹)[E, F] = K - K⁻¹` in `τ^{1/2}`.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem physicalRep_one_comm_E_F (s : ℂˣ) :
    (((s ^ 2 : ℂˣ) : ℂ) - ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) • physicalRep s 1
      (FreeAlgebra.ι ℂ Generator.E * FreeAlgebra.ι ℂ Generator.F -
        FreeAlgebra.ι ℂ Generator.F * FreeAlgebra.ι ℂ Generator.E) =
      physicalRep s 1 (FreeAlgebra.ι ℂ Generator.K - FreeAlgebra.ι ℂ Generator.Kinv) := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Units.val_zpow_eq_zpow_val]

/-- `τ^0 ⊠ τ^J = τ^J` for every physical `J`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem fusionChannels_zero_left (p : ℕ) (h0 : 0 < p - 1) (J : Fin (p - 1)) :
    fusionChannels p ⟨0, h0⟩ J = {J} := by
  ext l
  have hJ := J.2
  simp only [fusionChannels, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    rw [truncationBound_eq p (by positivity) (by positivity), le_min_iff] at h3
    have h4 : ((l : ℕ) : ℚ) ≤ (J : ℕ) := by push_cast at h3; linarith [h3.1]
    have h5 : (l : ℕ) ≤ J := by exact_mod_cast h4
    omega
  · intro h
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [h, truncationBound_eq p (by positivity) (by positivity), le_min_iff]
    have hJq : ((J : ℕ) : ℚ) + 2 ≤ p := by exact_mod_cast (by omega : (J : ℕ) + 2 ≤ p)
    constructor <;> push_cast <;> linarith

/-- At level `2` (`p = 4`): `½⊗½`-type fusion `1 ⊠ 1 = 0 ⊕ 2` in colours, and `2 ⊠ 2 = 0`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem fusionChannels_level_two :
    fusionChannels 4 ⟨1, by decide⟩ ⟨1, by decide⟩ = {⟨0, by decide⟩, ⟨2, by decide⟩} ∧
      fusionChannels 4 ⟨2, by decide⟩ ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
  constructor <;> ext ⟨l, hl⟩ <;>
    simp only [fusionChannels, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff] <;>
    rw [truncationBound_eq _ (by positivity) (by positivity)] <;>
    (have : l < 3 := by omega
     interval_cases l <;> norm_num)

/-- The singlet `t e₀⊗e₁ - e₁⊗e₀`, `t = s²`. -/
def singlet (s : ℂˣ) : Idx 1 × Idx 1 → ℂ := fun ab => ![![0, (s : ℂ) ^ 2], ![-1, 0]] ab.1 ab.2

/-- The singlet `t e₀⊗e₁ - e₁⊗e₀` is killed by `Δ_q(E)` and `Δ_q(F)`: `τ^0 ⊂ τ^{1/2} ⊗ τ^{1/2}`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem singlet_invariant (s : ℂˣ) :
    (tensorRep s 1 1 (quantumComul (FreeAlgebra.ι ℂ Generator.E))).mulVec (singlet s) = 0 ∧
      (tensorRep s 1 1 (quantumComul (FreeAlgebra.ι ℂ Generator.F))).mulVec (singlet s) = 0 := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  constructor <;> ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [singlet, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val]

/-- `kron` as a linear equivalence. -/
def kronEquiv (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Matrix a a ℂ ⊗[ℂ] Matrix b b ℂ ≃ₗ[ℂ] Matrix (a × b) (a × b) ℂ :=
  ((Matrix.kroneckerTMulAlgEquiv a b ℂ ℂ ℂ ℂ).trans
    (Algebra.TensorProduct.lid ℂ ℂ).mapMatrix).toLinearEquiv

/-- `kronEquiv` is `kron`. -/
lemma kronEquiv_apply (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (x : Matrix a a ℂ ⊗[ℂ] Matrix b b ℂ) : kronEquiv a b x = kron a b x := rfl

/-! ### The Clebsch–Gordan maps are determined

For `q = s⁴` a primitive `p`-th root of unity every fusion coproduct has the same Clebsch–Gordan
maps, the same `Δ` and the same re-associators. -/

section Unique

variable {s : ℂˣ} {p : ℕ}

/-- The quantum integers below `p` do not vanish. -/
lemma balancedInt_ne_zero (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) {j : ℤ} (h0 : 0 < j)
    (hj : j < p) : balancedInt (s ^ 2) j ≠ (0 : ℂ) := by
  have hs' : IsPrimitiveRoot (s ^ 4) p := IsPrimitiveRoot.coe_units_iff.1 (by simpa using hs)
  change QuantumGroup.qInt (s ^ 2) j ≠ 0
  rw [Ne, qInt_eq_zero_iff]
  · rw [← zpow_natCast, ← zpow_mul, show ((2 : ℕ) : ℤ) * (2 * j) = ((4 : ℕ) : ℤ) * j by
      push_cast; ring, zpow_mul, zpow_natCast, hs'.zpow_eq_one_iff_dvd]
    exact fun h => absurd (Int.le_of_dvd h0 h) (by omega)
  · intro h
    have h1 : (s ^ 2) * (s ^ 2) = 1 :=
      mul_eq_one_iff_eq_inv.2 (Units.ext (by simpa using sub_eq_zero.1 h))
    have h2 : s ^ 4 = 1 := by rw [← h1, ← pow_add]
    have h3 := Nat.le_of_dvd one_pos ((hs'.pow_eq_one_iff_dvd 1).1 (by rw [pow_one, h2]))
    omega

/-- The channels in terms of colours. -/
lemma mem_fusionChannels (n m l : Fin (p - 1)) : l ∈ fusionChannels p n m ↔
    (n : ℕ) ≤ m + l ∧ (m : ℕ) ≤ n + l ∧ (l : ℕ) ≤ n + m ∧ (n : ℕ) + m + l + 4 ≤ 2 * p ∧
      ((n : ℕ) + m + l) % 2 = 0 := by
  simp only [fusionChannels, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [truncationBound_eq _ (by positivity) (by positivity), le_min_iff, and_assoc]
  have h1 : ((l : ℕ) : ℚ) / 2 ≤ (n : ℕ) / 2 + (m : ℕ) / 2 ↔ (l : ℕ) ≤ n + m := by
    rw [← add_div, div_le_div_iff_of_pos_right two_pos]
    exact_mod_cast Iff.rfl
  have h2 : ((l : ℕ) : ℚ) / 2 ≤ p - 2 - (n : ℕ) / 2 - (m : ℕ) / 2 ↔
      (n : ℕ) + m + l + 4 ≤ 2 * p := by
    rw [← @Nat.cast_le ℚ]
    push_cast
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- The weights of a physical channel tell its vectors apart. -/
lemma weight_eq (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) {n m l : Fin (p - 1)}
    (h : l ∈ fusionChannels p n m) {i : Idx l} {a : Idx n} {b : Idx m}
    (h2 : (s ^ 2) ^ ((n : ℤ) - 2 * (a : ℕ)) * (s ^ 2) ^ ((m : ℤ) - 2 * (b : ℕ)) =
      (s ^ 2) ^ ((l : ℤ) - 2 * (i : ℕ))) : 2 * ((a : ℕ) + b) + l = n + m + 2 * i := by
  rw [← zpow_add, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h2
  have hs' : IsPrimitiveRoot (s ^ 4) p := IsPrimitiveRoot.coe_units_iff.1 (by simpa using hs)
  obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_fusionChannels n m l).1 h
  have ha := a.2
  have hb := b.2
  have hi' := i.2
  obtain ⟨y, hy⟩ : ∃ y : ℤ, (n : ℤ) + m + 2 * i - (2 * (a + b) + l) = 2 * y :=
    ⟨((n : ℤ) + m + 2 * i - (2 * (a + b) + l)) / 2, by omega⟩
  have h8 : (s ^ 4) ^ y = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show ((4 : ℕ) : ℤ) * y =
      ((2 : ℕ) : ℤ) * ((n : ℤ) - 2 * (a : ℕ) + (m - 2 * (b : ℕ))) -
        ((2 : ℕ) : ℤ) * ((l : ℤ) - 2 * (i : ℕ)) by push_cast; omega, zpow_sub, h2, mul_inv_cancel]
  rw [hs'.zpow_eq_one_iff_dvd] at h8
  obtain ⟨z, hz⟩ := h8
  rcases lt_trichotomy z 0 with hz' | rfl | hz'
  · nlinarith
  · omega
  · nlinarith

/-- A map of representations onto a physical channel that kills `e₀ ⊗ e_i`, `2 i = n + m - l`, is
zero. -/
lemma eq_zero_of_intertwines (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) {n m l : Fin (p - 1)}
    (h : l ∈ fusionChannels p n m) {X : Matrix (Idx l) (Idx n × Idx m) ℂ}
    (hX : ∀ g ≠ .Kinv, X * tensorRep s n m (quantumComul (FreeAlgebra.ι ℂ g)) =
      physicalRep s l (FreeAlgebra.ι ℂ g) * X)
    (h0 : ∀ i : Idx m, 2 * (i : ℕ) + l = n + m → X 0 (0, i) = 0) : X = 0 := by
  have hw : ∀ (i : Idx l) (a : Idx n) (b : Idx m), 2 * ((a : ℕ) + b) + l ≠ n + m + 2 * i →
      X i (a, b) = 0 := by
    intro i a b hi
    have h1 := congrFun (congrFun (hX .K (by decide)) i) (a, b)
    simp only [quantumComul_K, tensorRep_tmul, physicalRep_K, Matrix.diagonal_kronecker_diagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    by_contra h0
    rw [mul_comm] at h1
    have h2 := mul_right_cancel₀ h0 h1
    rw [← Units.val_mul, Units.val_inj] at h2
    exact hi (weight_eq hs h h2)
  obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_fusionChannels n m l).1 h
  have hfin : ∀ {N : ℕ} (k : ℕ) (hk : k < N) (x : Fin N), (x : ℕ) = k ↔ x = ⟨k, hk⟩ :=
    fun k hk x => by rw [Fin.ext_iff]
  have hE : ∀ (i : ℕ) (hi : i + 1 < l + 1) (b : ℕ) (hb : b + 1 < m + 1),
      X ⟨i, by omega⟩ (0, ⟨b, by omega⟩) = 0 → X ⟨i + 1, hi⟩ (0, ⟨b + 1, hb⟩) = 0 := by
    intro i hi b hb h1
    have h2 := congrFun (congrFun (hX .E (by decide)) ⟨i, by omega⟩) (0, ⟨b + 1, hb⟩)
    simp only [quantumComul_E, tensorRep_tmul, physicalRep_E, Matrix.mul_apply, map_add,
      Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, map_one,
      Matrix.one_apply, Matrix.of_apply] at h2
    simp [hfin b (by omega : b < m + 1), eq_comm (a := i + 1), hfin (i + 1) hi, h1] at h2
    exact h2.resolve_left (balancedInt_ne_zero hs (by omega) (by omega))
  have hF : ∀ (a : ℕ) (ha : a + 1 < n + 1), (∀ i b, X i (⟨a, by omega⟩, b) = 0) →
      ∀ i b, X i (⟨a + 1, ha⟩, b) = 0 := by
    intro a ha h1 i b
    have h2 := congrFun (congrFun (hX .F (by decide)) i) (⟨a, by omega⟩, b)
    simp only [quantumComul_F, tensorRep_tmul, physicalRep_F, physicalRep_Kinv, Matrix.mul_apply,
      map_add, Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, map_one,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply] at h2
    simp only [hfin (a + 1) ha, mul_add, Finset.sum_add_distrib] at h2
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_, zero_add] at h2
    · simp [h1] at h2
      exact h2.resolve_right (balancedInt_ne_zero hs (by omega) (by omega))
    · rcases eq_or_ne x ⟨a, by omega⟩ with rfl | hx
      · rw [h1, zero_mul]
      · simp [hx]
  have h00 : ∀ (i : ℕ) (hi : i < l + 1) b, X ⟨i, hi⟩ (0, b) = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi b
      by_cases hb : 2 * (b : ℕ) + l = n + m
      · exact h0 b hb
      · exact hw _ _ _ (by simpa using hb)
    | succ i ih =>
      intro hi b
      by_cases hb : 2 * (b : ℕ) + l = n + m + 2 * (i + 1)
      · obtain ⟨b', hb'⟩ : ∃ b', (b : ℕ) = b' + 1 := ⟨b - 1, by omega⟩
        have := hE i hi b' (by omega) (ih (by omega) _)
        rwa [← (hfin (b' + 1) _ b).1 hb'] at this
      · exact hw _ _ _ (by simpa using hb)
  have h1 : ∀ (a : ℕ) (ha : a < n + 1) i b, X i (⟨a, ha⟩, b) = 0 := by
    intro a
    induction a with
    | zero => exact fun _ i b => h00 i i.2 b
    | succ a ih => exact fun ha => hF a ha (ih (by omega))
  ext i ⟨a, b⟩
  exact h1 a a.2 i b

/-- A map of representations from a physical channel whose value at `e₀` has no component along
`e₀ ⊗ e_i`, `2 i = n + m - l`, is zero. -/
lemma eq_zero_of_intertwines' (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) {n m l : Fin (p - 1)}
    (h : l ∈ fusionChannels p n m) {X : Matrix (Idx n × Idx m) (Idx l) ℂ}
    (hX : ∀ g ≠ .Kinv, tensorRep s n m (quantumComul (FreeAlgebra.ι ℂ g)) * X =
      X * physicalRep s l (FreeAlgebra.ι ℂ g))
    (h0 : ∀ i : Idx m, 2 * (i : ℕ) + l = n + m → X (0, i) 0 = 0) : X = 0 := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_fusionChannels n m l).1 h
  have hfin : ∀ {N : ℕ} (k : ℕ) (hk : k < N) (x : Fin N), (x : ℕ) = k ↔ x = ⟨k, hk⟩ :=
    fun k hk x => by rw [Fin.ext_iff]
  have hw : ∀ (a : Idx n) (b : Idx m), 2 * ((a : ℕ) + b) + l ≠ n + m → X (a, b) 0 = 0 := by
    intro a b hi
    have h1 := congrFun (congrFun (hX .K (by decide)) (a, b)) 0
    simp only [quantumComul_K, tensorRep_tmul, physicalRep_K, Matrix.diagonal_kronecker_diagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    by_contra h0
    rw [mul_comm (X (a, b) 0)] at h1
    have h2 := mul_right_cancel₀ h0 h1
    rw [← Units.val_mul, Units.val_inj] at h2
    exact hi (by simpa using weight_eq hs h h2)
  have hE : ∀ (a : ℕ) (ha : a + 1 < n + 1) (b : ℕ) (hb : b + 1 < m + 1),
      X (⟨a, by omega⟩, ⟨b + 1, hb⟩) 0 = 0 → X (⟨a + 1, ha⟩, ⟨b, by omega⟩) 0 = 0 := by
    intro a ha b hb h1
    have h2 := congrFun (congrFun (hX .E (by decide)) (⟨a, by omega⟩, ⟨b, by omega⟩)) 0
    simp only [quantumComul_E, tensorRep_tmul, physicalRep_E, physicalRep_K, Matrix.mul_apply,
      map_add, Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, map_one,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply] at h2
    simp [add_mul, Finset.sum_add_distrib, eq_comm (a := a + 1), eq_comm (a := b + 1),
      hfin (a + 1) ha, hfin (b + 1) hb, h1] at h2
    exact h2.resolve_left (not_or.2 ⟨balancedInt_ne_zero hs (by omega) (by omega),
      zpow_ne_zero _ (pow_ne_zero _ s.ne_zero)⟩)
  have hF : ∀ (i : ℕ) (hi : i + 1 < l + 1), (∀ a b, X (a, b) ⟨i, by omega⟩ = 0) →
      ∀ a b, X (a, b) ⟨i + 1, hi⟩ = 0 := by
    intro i hi h1 a b
    have h2 := congrFun (congrFun (hX .F (by decide)) (a, b)) ⟨i, by omega⟩
    simp only [Matrix.mul_apply, physicalRep_F, Matrix.of_apply, h1, mul_zero,
      Finset.sum_const_zero] at h2
    simp [hfin (i + 1) hi] at h2
    exact h2.resolve_right (balancedInt_ne_zero hs (by omega) (by omega))
  have h00 : ∀ (a : ℕ) (ha : a < n + 1) b, X (⟨a, ha⟩, b) 0 = 0 := by
    intro a
    induction a with
    | zero =>
      intro ha b
      by_cases hb : 2 * (b : ℕ) + l = n + m
      · exact h0 b hb
      · exact hw _ _ (by simpa using hb)
    | succ a ih =>
      intro ha b
      by_cases hb : 2 * ((a + 1) + (b : ℕ)) + l = n + m
      · exact hE a ha b (by omega) (ih (by omega) _)
      · exact hw _ _ (by simpa using hb)
  have h1 : ∀ (i : ℕ) (hi : i < l + 1) a b, X (a, b) ⟨i, hi⟩ = 0 := by
    intro i
    induction i with
    | zero => exact fun _ a b => h00 a a.2 b
    | succ i ih => exact fun hi => hF i hi (ih (by omega))
  ext ⟨a, b⟩ i
  exact h1 i i.2 a b

/-- The Clebsch–Gordan projections onto the physical channels are determined, scale included, when
`q = s⁴` is a primitive `p`-th root of unity. -/
theorem cgProj_unique (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D D' : FusionCoproduct s p)
    {n m l : Fin (p - 1)} (h : l ∈ fusionChannels p n m) : D.cgProj n m l = D'.cgProj n m l := by
  refine sub_eq_zero.1 (eq_zero_of_intertwines hs h (fun g _ => ?_) fun i hi => ?_)
  · rw [Matrix.sub_mul, Matrix.mul_sub, D.cgProj_intertwines n m l h,
      D'.cgProj_intertwines n m l h]
  · rw [Matrix.sub_apply, D.cgProj_zero n m l h i hi, D'.cgProj_zero n m l h i hi, sub_self]

/-- So are the embeddings. -/
theorem cgEmbed_unique (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D D' : FusionCoproduct s p)
    {n m l : Fin (p - 1)} (h : l ∈ fusionChannels p n m) :
    D.cgEmbed n m l = D'.cgEmbed n m l := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := (mem_fusionChannels n m l).1 h
  obtain ⟨i, hi⟩ : ∃ i : Idx m, 2 * (i : ℕ) + l = n + m :=
    ⟨⟨((n : ℕ) + m - l) / 2, by omega⟩, by simp only; omega⟩
  have hne : ∀ D : FusionCoproduct s p, D.cgEmbed n m l (0, i) 0 ≠ 0 := by
    intro D h0
    have h1 : D.cgEmbed n m l = 0 :=
      eq_zero_of_intertwines' hs h (fun g _ => D.cgEmbed_intertwines n m l h _) fun j hj => by
        rwa [show j = i from Fin.ext (by omega)]
    have h2 := D.cgProj_mul_cgEmbed n m l h
    rw [h1, Matrix.mul_zero] at h2
    exact zero_ne_one (congrFun (congrFun h2 0) 0)
  have h1 : D'.cgEmbed n m l (0, i) 0 • D.cgEmbed n m l -
      D.cgEmbed n m l (0, i) 0 • D'.cgEmbed n m l = 0 := by
    refine eq_zero_of_intertwines' hs h (fun g _ => ?_) fun j hj => ?_
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, D.cgEmbed_intertwines n m l h, D'.cgEmbed_intertwines n m l h]
    · rw [show j = i from Fin.ext (by omega)]
      simp [mul_comm]
  have h2 := congrArg (D.cgProj n m l * ·) h1
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_zero, D.cgProj_mul_cgEmbed n m l h] at h2
  rw [cgProj_unique hs D D' h, D'.cgProj_mul_cgEmbed n m l h, ← sub_smul] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_right one_ne_zero
  rw [sub_eq_zero.1 h3, ← smul_sub] at h1
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (hne D))

/-- An element of `G ⊗ G` is determined by its blocks. -/
lemma eq_of_pairRep_eq {z w : truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p}
    (h : ∀ n m, pairRep s p n m z = pairRep s p n m w) : z = w := by
  let e : PhysicalBlocks p ⊗[ℂ] PhysicalBlocks p ≃ₗ[ℂ]
      ∀ n m : Fin (p - 1), Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
    TensorProduct.piLeft .. ≪≫ₗ LinearEquiv.piCongrRight fun _ =>
      TensorProduct.piRight .. ≪≫ₗ LinearEquiv.piCongrRight fun _ => kronEquiv _ _
  have he : ∀ z (n m : Fin (p - 1)), e (TensorProduct.map (truncatedSl2 s p).val.toLinearMap
      (truncatedSl2 s p).val.toLinearMap z) n m = pairRep s p n m z := by
    intro z n m
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [e, kronEquiv_apply, pairRep, rep, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  refine TensorProduct.map_injective_of_flat_flat (truncatedSl2 s p).val.toLinearMap
    (truncatedSl2 s p).val.toLinearMap Subtype.val_injective Subtype.val_injective
    (e.injective (funext fun n => funext fun m => ?_))
  rw [he, he, h]

/-- So is the coproduct. -/
theorem comul_unique (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D D' : FusionCoproduct s p) :
    D.comul = D'.comul := by
  have h1 : D.comul 1 = D'.comul 1 := eq_of_pairRep_eq fun n m => by
    rw [D.pairRep_comul_one, D'.pairRep_comul_one]
    exact Finset.sum_congr rfl fun l hl => by
      rw [cgProj_unique hs D D' hl, cgEmbed_unique hs D D' hl]
  refine NonUnitalAlgHom.ext fun g => ?_
  obtain ⟨x, rfl⟩ := (AlgHom.pi fun n : Fin (p - 1) => physicalRep s n).rangeRestrict_surjective g
  exact (D.comul_mk x).trans ((congrArg (· * _) h1).trans (D'.comul_mk x).symm)

/-- Every choice of Clebsch–Gordan data accepts the same re-associators. -/
theorem isSixJAssociator_iff (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D D' : FusionCoproduct s p)
    (φ : truncatedSl2 s p ⊗[ℂ] (truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p)) :
    IsSixJAssociator D φ ↔ IsSixJAssociator D' φ := by
  suffices h : ∀ D D' : FusionCoproduct s p, IsSixJAssociator D φ → IsSixJAssociator D' φ from
    ⟨h D D', h D' D⟩
  rintro D D' ⟨h1, h2⟩
  refine ⟨by rwa [comul_unique hs D' D], fun I J K L P hP hL => ?_⟩
  rw [cgProj_unique hs D' D hP, cgProj_unique hs D' D hL, h2 I J K L P hP hL]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.mem_filter] at hQ
  rw [cgProj_unique hs D' D hQ.1, cgProj_unique hs D' D hQ.2]

/-- The Clebsch–Gordan projection is the one intertwiner of the right scale. -/
lemma cgProj_eq (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D : FusionCoproduct s p)
    {n m l : Fin (p - 1)} (h : l ∈ fusionChannels p n m) {X : Matrix (Idx l) (Idx n × Idx m) ℂ}
    (hX : ∀ g ≠ .Kinv, X * tensorRep s n m (quantumComul (FreeAlgebra.ι ℂ g)) =
      physicalRep s l (FreeAlgebra.ι ℂ g) * X)
    (h1 : ∀ i : Idx m, 2 * (i : ℕ) + l = n + m → X 0 (0, i) = 1) : D.cgProj n m l = X := by
  refine sub_eq_zero.1 (eq_zero_of_intertwines hs h (fun g hg => ?_) fun i hi => ?_)
  · rw [Matrix.sub_mul, Matrix.mul_sub, D.cgProj_intertwines n m l h, hX g hg]
  · rw [Matrix.sub_apply, D.cgProj_zero n m l h i hi, h1 i hi, sub_self]

/-- The unit channel `C(0m|m)` is the canonical identification. -/
theorem cgProj_unit_left (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D : FusionCoproduct s p)
    (n m : Fin (p - 1)) (hn : (n : ℕ) = 0) :
    D.cgProj n m m = Matrix.of fun i ab => if ab.2 = i then 1 else 0 := by
  have hm := m.2
  obtain ⟨n, hn'⟩ := n
  obtain rfl : n = 0 := hn
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by simp only; omega)) (fun g hg => ?_)
    fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases a
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply, Matrix.one_apply]
    · rw [Finset.sum_eq_single 0 (by simp +contextual) (by simp),
        Finset.sum_eq_single i (by simp +contextual) (by simp)]
      simp
    · rw [Finset.sum_eq_single 0 (by simp +contextual) (by simp),
        Finset.sum_eq_single i (by simp +contextual) (by simp)]
      simp
    · rcases eq_or_ne b i with rfl | h
      · simp
      · simp [h, h.symm]
  · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    simp

/-- The unit channel `C(n0|n)` is the canonical identification. -/
theorem cgProj_unit_right (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D : FusionCoproduct s p)
    (n m : Fin (p - 1)) (hm : (m : ℕ) = 0) :
    D.cgProj n m n = Matrix.of fun i ab => if ab.1 = i then 1 else 0 := by
  have hn := n.2
  obtain ⟨m, hm'⟩ := m
  obtain rfl : m = 0 := hm
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by simp only; omega)) (fun g hg => ?_)
    fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases b
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply, Matrix.one_apply]
    · rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]
      simp
    · rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]
      simp
    · rcases eq_or_ne a i with rfl | h
      · simp
      · simp [h, h.symm]
  · simp

/-- The unit-channel embedding `e(0J|J)` is the canonical identification
`ℂ^{J+1} = ℂ ⊗ ℂ^{J+1}`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem cgEmbed_unit_left (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) p) (D : FusionCoproduct s p)
    (h0 : 0 < p - 1) (J : Fin (p - 1)) :
    D.cgEmbed ⟨0, h0⟩ J J = Matrix.of fun ab i => if ab.2 = i then 1 else 0 := by
  have h1 := D.cgProj_mul_cgEmbed ⟨0, h0⟩ J J (by rw [fusionChannels_zero_left p h0 J]; simp)
  rw [cgProj_unit_left hs D _ _ rfl] at h1
  ext ⟨a, b⟩ j
  have := congrFun (congrFun h1 b) j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply] at this
  rw [Fin.sum_univ_one] at this
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [Matrix.of_apply, this]

/-- The fusion rule `τ^0 ⊠ τ^J = τ^J` through `Δ`: for every fusion coproduct, `Δ(e)` acts as the
identity on `τ^0 ⊗ τ^J`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem pairRep_comul_one_zero_left (D : FusionCoproduct s p) (h0 : 0 < p - 1)
    (J : Fin (p - 1)) : pairRep s p ⟨0, h0⟩ J (D.comul 1) = 1 := by
  rw [D.pairRep_comul_one, fusionChannels_zero_left p h0 J, Finset.sum_singleton]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp)).1
    (D.cgProj_mul_cgEmbed _ J J (by rw [fusionChannels_zero_left p h0 J]; simp))

variable (D : FusionCoproduct s p)

/-- `pairRep ∘ (mk ⊗ mk) = tensorRep`. -/
lemma pairRep_map_mk (n m : Fin (p - 1)) (z : Words ⊗[ℂ] Words) :
    pairRep s p n m (Algebra.TensorProduct.map (mk s p) (mk s p) z) = tensorRep s n m z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [pairRep, tensorRep, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The blocks of `Δ(g)`. -/
lemma pairRep_comul (g : truncatedSl2 s p) (n m : Fin (p - 1)) :
    pairRep s p n m (D.comul g) =
      ∑ l ∈ fusionChannels p n m, D.cgEmbed n m l * rep s p l g * D.cgProj n m l := by
  obtain ⟨x, rfl⟩ := (AlgHom.pi fun n : Fin (p - 1) => physicalRep s n).rangeRestrict_surjective g
  refine (congrArg (pairRep s p n m) (D.comul_mk x)).trans ?_
  rw [map_mul, D.pairRep_comul_one, pairRep_map_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Matrix.mul_assoc, D.cgProj_intertwines n m l hl, ← Matrix.mul_assoc]
  rfl

/-- The blocks of `(id ⊗ Δ)(z)`. -/
lemma tripleRep_map_comul (z : truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p) (n m l : Fin (p - 1)) :
    tripleRep s p n m l (TensorProduct.map LinearMap.id (D.comul : truncatedSl2 s p →ₗ[ℂ] _) z) =
      ∑ c ∈ fusionChannels p m l, ((1 : Matrix (Idx n) (Idx n) ℂ) ⊗ₖ D.cgEmbed m l c) *
        pairRep s p n c z * ((1 : Matrix (Idx n) (Idx n) ℂ) ⊗ₖ D.cgProj m l c) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h : tripleRep s p n m l (a ⊗ₜ D.comul b) = rep s p n a ⊗ₖ pairRep s p m l (D.comul b) := by
      simp [tripleRep]
    refine h.trans ?_
    rw [pairRep_comul]
    simp only [pairRep, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, kron_tmul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.sum_apply, Finset.mul_sum]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_add, Matrix.mul_add, Matrix.add_mul]

end Unique

/-- Degenerate: for `p = 1` there is no physical colour, `G = 0`, and there is no fusion coproduct
(a counit `G → ℂ` cannot exist).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem isEmpty_fusionCoproduct_one (s : ℂˣ) : IsEmpty (FusionCoproduct s 1) := by
  constructor
  intro D
  have h : (1 : truncatedSl2 s 1) = 0 := by
    apply Subtype.ext; funext i; exact i.elim0
  have := congrArg D.counit h
  simp at this

/-- `R_q = 1` on `τ^0 ⊗ τ^{m/2}`.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem rMatrixRep_zero_left (s : ℂˣ) (m : ℕ) : rMatrixRep s 0 m = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a; fin_cases c
  simp [rMatrixRep, balancedFactorial, Matrix.one_apply]

/-- The braiding `flip ∘ R_q` acts on the singlet of `τ^{1/2} ⊗ τ^{1/2}` by `-s⁻³ = -q^{-3/4}`.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem rMatrixRep_singlet (s : ℂˣ) :
    (rMatrixRep s 1 1).mulVec (singlet s) = (-((s : ℂ) ^ 3)⁻¹) • (singlet s ∘ Prod.swap) := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp [rMatrixRep, Finset.sum_range_succ, balancedFactorial, singlet, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.diagonal_mul,
      Matrix.one_apply, Units.val_zpow_eq_zpow_val] <;>
    first | ring1 | field_simp

/-- `R_q Δ_q(E) = Δ_q^{op}(E) R_q` on `e₁ ⊗ e₁` in `τ^{1/2} ⊗ τ^{1/2}`.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem rMatrixRep_intertwines_E (s : ℂˣ) :
    (rMatrixRep s 1 1).mulVec ((tensorRep s 1 1 (quantumComul (FreeAlgebra.ι ℂ Generator.E))).mulVec
      (Pi.single (1, 1) 1)) = (tensorRep s 1 1 (FreeAlgebra.ι ℂ Generator.E ⊗ₜ 1 +
        FreeAlgebra.ι ℂ Generator.K ⊗ₜ FreeAlgebra.ι ℂ Generator.E)).mulVec
          ((rMatrixRep s 1 1).mulVec (Pi.single (1, 1) 1)) := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp [rMatrixRep, Finset.sum_range_succ, balancedFactorial, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.diagonal_mul,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply, Units.val_zpow_eq_zpow_val] <;>
    first | ring1 | (field_simp; done) | (field_simp; ring1)

/-- Unit law: `{1 1 0; 0 0 1}`-recoupling through the trivial label is `1`, when `[2] ≠ 0`.
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
theorem recouplingCoeff_unit (s : ℂˣ) (h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ)) :
    recouplingCoeff s 0 1 1 0 0 1 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three, h2]

/-- The `½½½ → ½` recoupling matrix `F` squares to `1` in its `(0,0)` entry at `s = 1`:
`F₀₀² + F₀₂ F₂₀ = 1`.
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
theorem recouplingCoeff_orthogonal :
    recouplingCoeff 1 1 1 1 1 0 0 ^ 2 +
      recouplingCoeff 1 1 1 1 1 0 2 * recouplingCoeff 1 1 1 1 1 2 0 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three]
  norm_num

/-- `Δ_q(K⁻¹)`. -/
@[simp] lemma quantumComul_Kinv : quantumComul (FreeAlgebra.ι ℂ Generator.Kinv) =
    FreeAlgebra.ι ℂ Generator.Kinv ⊗ₜ FreeAlgebra.ι ℂ Generator.Kinv :=
  FreeAlgebra.lift_ι_apply _ _

/-- At level one (`p = 3`): `U_q^T(sl₂)` is all of `Mat₁(ℂ) × Mat₂(ℂ)` (spanned by
`1 - EF - FE`, `EF`, `E`, `F`, `FE`), `G = ⊤`. So `G` is semisimple with exactly the two simple
modules `τ^0`, `τ^{1/2}`: its irreducible representations are exactly the physical blocks.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem truncatedSl2_three_eq_top (s : ℂˣ) : truncatedSl2 s 3 = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have key : y = y ⟨0, by decide⟩ 0 0 • ((mk s 3 (1 - FreeAlgebra.ι ℂ Generator.E *
      FreeAlgebra.ι ℂ Generator.F - FreeAlgebra.ι ℂ Generator.F *
        FreeAlgebra.ι ℂ Generator.E) : truncatedSl2 s 3) : PhysicalBlocks 3) +
      y ⟨1, by decide⟩ 0 0 • ((mk s 3 (FreeAlgebra.ι ℂ Generator.E *
        FreeAlgebra.ι ℂ Generator.F) : truncatedSl2 s 3) : PhysicalBlocks 3) +
      y ⟨1, by decide⟩ 0 1 • ((mk s 3 (FreeAlgebra.ι ℂ Generator.E) : truncatedSl2 s 3) :
        PhysicalBlocks 3) +
      y ⟨1, by decide⟩ 1 0 • ((mk s 3 (FreeAlgebra.ι ℂ Generator.F) : truncatedSl2 s 3) :
        PhysicalBlocks 3) +
      y ⟨1, by decide⟩ 1 1 • ((mk s 3 (FreeAlgebra.ι ℂ Generator.F *
        FreeAlgebra.ι ℂ Generator.E) : truncatedSl2 s 3) : PhysicalBlocks 3) := by
    funext n; fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [key]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
    exact Subalgebra.smul_mem _ (SetLike.coe_mem _) _

/-- `U_q^T(sl₂) ≃ Mat₁(ℂ) × Mat₂(ℂ)` at `p = 3`. -/
def blocksEquiv (s : ℂˣ) : truncatedSl2 s 3 ≃ₐ[ℂ] PhysicalBlocks 3 :=
  (Subalgebra.equivOfEq _ _ (truncatedSl2_three_eq_top s)).trans Subalgebra.topEquiv

/-- `G ⊗ G ≃ ∏_{n,m} Mat_{(n+1)(m+1)}(ℂ)` at `p = 3`, linearly. -/
def pairEquiv (s : ℂˣ) : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3 ≃ₗ[ℂ]
    ∀ n m : Fin (3 - 1), Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
  TensorProduct.congr (blocksEquiv s).toLinearEquiv (blocksEquiv s).toLinearEquiv ≪≫ₗ
    TensorProduct.piLeft .. ≪≫ₗ LinearEquiv.piCongrRight fun _ =>
      TensorProduct.piRight .. ≪≫ₗ LinearEquiv.piCongrRight fun _ => kronEquiv _ _

/-- The `(n, m)` block of `pairEquiv` is `pairRep`. -/
lemma pairEquiv_apply (s : ℂˣ) (z : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3)
    (n m : Fin (3 - 1)) : pairEquiv s z n m = pairRep s 3 n m z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [pairEquiv, kronEquiv_apply, pairRep, rep, blocksEquiv,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  | add a b ha hb => simp [ha, hb]

/-- `pairEquiv` as an algebra isomorphism. -/
def pairAlgEquiv (s : ℂˣ) : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3 ≃ₐ[ℂ]
    ∀ n m : Fin (3 - 1), Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
  AlgEquiv.ofLinearEquiv (pairEquiv s) (by funext n m; rw [pairEquiv_apply]; simp)
    (fun x y => by funext n m; simp only [Pi.mul_apply, pairEquiv_apply, map_mul])

/-- The `(n, m)` block of `pairAlgEquiv` is `pairRep`. -/
lemma pairAlgEquiv_apply (s : ℂˣ) (z : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3)
    (n m : Fin (3 - 1)) : pairAlgEquiv s z n m = pairRep s 3 n m z := pairEquiv_apply s z n m

/-- The unique channel `n + m mod 2` of `τ^{n/2} ⊠ τ^{m/2}` at `p = 3`. -/
def channelThree (n m : Fin (3 - 1)) : Fin (3 - 1) :=
  ⟨((n : ℕ) + m) % 2, by have := Nat.mod_lt ((n : ℕ) + m) (by norm_num : 2 > 0); omega⟩

/-- The Clebsch–Gordan projections at `p = 3`; for `1 ⊠ 1 → 0` the invariant covector
`e₀*⊗e₁* - t⁻¹ e₁*⊗e₀*`, `t = s²`. -/
def cgProj3 (s : ℂˣ) (n m l : Fin (3 - 1)) : Matrix (Idx l) (Idx n × Idx m) ℂ :=
  Matrix.of fun i ab =>
    if (n : ℕ) = 0 then (if (i : ℕ) = ab.2 then 1 else 0)
    else if (m : ℕ) = 0 then (if (i : ℕ) = ab.1 then 1 else 0)
    else if (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) = 1 then 1
      else if (ab.1 : ℕ) = 1 ∧ (ab.2 : ℕ) = 0 then -((s : ℂ) ^ 2)⁻¹ else 0

/-- The Clebsch–Gordan embeddings at `p = 3`; for `0 → 1 ⊠ 1` the multiple
`t/(t² + 1) (t e₀⊗e₁ - e₁⊗e₀)` of the singlet, `t = s²`. -/
def cgEmbed3 (s : ℂˣ) (n m l : Fin (3 - 1)) : Matrix (Idx n × Idx m) (Idx l) ℂ :=
  Matrix.of fun ab i =>
    if (n : ℕ) = 0 then (if (i : ℕ) = ab.2 then 1 else 0)
    else if (m : ℕ) = 0 then (if (i : ℕ) = ab.1 then 1 else 0)
    else (if (ab.1 : ℕ) = 0 ∧ (ab.2 : ℕ) = 1 then (s : ℂ) ^ 4
      else if (ab.1 : ℕ) = 1 ∧ (ab.2 : ℕ) = 0 then -(s : ℂ) ^ 2 else 0) / ((s : ℂ) ^ 4 + 1)

/-- `cgProj3` intertwines on the generators. -/
lemma proj_gen (s : ℂˣ) (n m l : Fin (3 - 1)) (hl : (l : ℕ) = ((n : ℕ) + m) % 2)
    (g : Generator) :
    cgProj3 s n m l * tensorRep s n m (quantumComul (FreeAlgebra.ι ℂ g)) =
      physicalRep s l (FreeAlgebra.ι ℂ g) * cgProj3 s n m l := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  fin_cases n <;> fin_cases m <;> fin_cases l <;> simp at hl <;> cases g <;> ext i ⟨a, b⟩ <;>
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [cgProj3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val]

/-- `cgEmbed3` intertwines on the generators. -/
lemma embed_gen (s : ℂˣ) (n m l : Fin (3 - 1)) (hl : (l : ℕ) = ((n : ℕ) + m) % 2)
    (g : Generator) :
    cgEmbed3 s n m l * physicalRep s l (FreeAlgebra.ι ℂ g) =
      tensorRep s n m (quantumComul (FreeAlgebra.ι ℂ g)) * cgEmbed3 s n m l := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  fin_cases n <;> fin_cases m <;> fin_cases l <;> simp at hl <;> cases g <;> ext ⟨a, b⟩ i <;>
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [cgEmbed3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val,
      Finset.filter_singleton] <;> ring

/-- A matrix intertwining two representations of the free algebra on generators
intertwines them everywhere. -/
lemma intertwines_of_gen {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Words →ₐ[ℂ] Matrix X X ℂ) (B : Words →ₐ[ℂ] Matrix Y Y ℂ) (P : Matrix Y X ℂ)
    (h : ∀ g, P * A (FreeAlgebra.ι ℂ g) = B (FreeAlgebra.ι ℂ g) * P) (x : Words) :
    P * A x = B x * P := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g => exact h g
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb, Matrix.mul_assoc]
  | add a b ha hb => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, ha, hb]

/-- `C(nm|l) · embed = 1` on the channel, when `t² + 1 ≠ 0`. -/
lemma proj_mul_embed (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) (n m l : Fin (3 - 1))
    (hl : (l : ℕ) = ((n : ℕ) + m) % 2) : cgProj3 s n m l * cgEmbed3 s n m l = 1 := by
  fin_cases n <;> fin_cases m <;> fin_cases l <;> simp at hl <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [cgProj3, cgEmbed3, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]
  field_simp

/-- The fusion channels at `p = 3`. -/
lemma mem_fusionChannels_three (n m l : Fin (3 - 1)) :
    l ∈ fusionChannels 3 n m ↔ (l : ℕ) = ((n : ℕ) + m) % 2 := by
  fin_cases n <;> fin_cases m <;> fin_cases l <;>
    simp only [fusionChannels, Finset.mem_filter, Finset.mem_univ, true_and] <;>
    rw [truncationBound_eq _ (by positivity) (by positivity)] <;> norm_num

/-- `cgProj3` intertwines `Δ_q`. -/
lemma proj_comul (s : ℂˣ) (n m l : Fin (3 - 1)) (hl : (l : ℕ) = ((n : ℕ) + m) % 2)
    (x : Words) : cgProj3 s n m l * tensorRep s n m (quantumComul x) =
      physicalRep s l x * cgProj3 s n m l :=
  intertwines_of_gen ((tensorRep s n m).comp quantumComul) (physicalRep s l) _
    (proj_gen s n m l hl) x

/-- `cgEmbed3` intertwines `Δ_q`. -/
lemma embed_comul (s : ℂˣ) (n m l : Fin (3 - 1)) (hl : (l : ℕ) = ((n : ℕ) + m) % 2)
    (x : Words) : cgEmbed3 s n m l * physicalRep s l x =
      tensorRep s n m (quantumComul x) * cgEmbed3 s n m l :=
  intertwines_of_gen (physicalRep s l) ((tensorRep s n m).comp quantumComul) _
    (embed_gen s n m l hl) x

/-- Every fusion channel set at `p = 3` is a singleton. -/
lemma fusionChannels_three (n m : Fin (3 - 1)) :
    fusionChannels 3 n m = {channelThree n m} := by
  ext l; rw [mem_fusionChannels_three, Finset.mem_singleton, Fin.ext_iff]; rfl

/-- `g ↦ (embed · τ^l(g) · C(nm|l))_{n,m}`, `l` the channel. -/
def fusionBlocks (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) : truncatedSl2 s 3 →ₙₐ[ℂ]
    ∀ n m : Fin (3 - 1), Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ where
  toFun g n m := cgEmbed3 s n m (channelThree n m) * rep s 3 (channelThree n m) g *
    cgProj3 s n m (channelThree n m)
  map_smul' c g := by funext n m; simp
  map_zero' := by funext n m; simp
  map_add' g h := by funext n m; simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' g h := by
    funext n m
    simp only [Pi.mul_apply, map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cgProj3 s n m _), proj_mul_embed s hs4 n m _ rfl, Matrix.one_mul]

/-- The coproduct `Δ` at `p = 3`. -/
def comul3 (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) :
    truncatedSl2 s 3 →ₙₐ[ℂ] truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3 :=
  { toFun g := (pairAlgEquiv s).symm (fusionBlocks s hs4 g)
    map_smul' c g := by simp
    map_zero' := by simp
    map_add' g h := by simp
    map_mul' g h := by simp }

/-- The blocks of `Δ(g)`. -/
lemma pairRep_comul3 (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) (g : truncatedSl2 s 3)
    (n m : Fin (3 - 1)) : pairRep s 3 n m (comul3 s hs4 g) =
      cgEmbed3 s n m (channelThree n m) * rep s 3 (channelThree n m) g *
        cgProj3 s n m (channelThree n m) := by
  rw [← pairAlgEquiv_apply]
  simp only [comul3, NonUnitalAlgHom.coe_mk, AlgEquiv.apply_symm_apply]; rfl

/-- The counit `ε = τ^0` at `p = 3`. -/
def counit3 (s : ℂˣ) : truncatedSl2 s 3 →ₐ[ℂ] ℂ where
  toFun g := rep s 3 ⟨0, by decide⟩ g 0 0
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_apply, Fin.sum_univ_succ]
  map_zero' := by simp
  map_add' g h := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The fusion coproduct of `U_q^T(sl₂)` at `p = 3`, for any `s` with `s⁴ ≠ -1`. -/
def fusionCoproductThree (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) : FusionCoproduct s 3 where
  comul := comul3 s hs4
  counit := counit3 s
  cgProj := cgProj3 s
  cgEmbed := cgEmbed3 s
  comul_mk x := by
    apply (pairAlgEquiv s).injective
    funext n m
    rw [pairAlgEquiv_apply, pairAlgEquiv_apply, map_mul, pairRep_comul3, pairRep_comul3,
      pairRep_map_mk, map_one, Matrix.mul_one,
      Matrix.mul_assoc (cgEmbed3 s n m _) (cgProj3 s n m _),
      proj_comul s n m _ rfl, ← Matrix.mul_assoc]
    rfl
  counit_mk x := rfl
  cgProj_mul_cgEmbed n m l h := proj_mul_embed s hs4 n m l ((mem_fusionChannels_three ..).1 h)
  cgProj_mul_cgEmbed_of_ne n m l l' h h' hne := by
    rw [mem_fusionChannels_three] at h h'
    exact absurd (Fin.ext (h.trans h'.symm)) hne
  cgProj_intertwines n m l h x :=
    proj_comul s n m l ((mem_fusionChannels_three ..).1 h) x
  cgEmbed_intertwines n m l h x :=
    (embed_comul s n m l ((mem_fusionChannels_three ..).1 h) x).symm
  pairRep_comul_one n m := by
    rw [pairRep_comul3, fusionChannels_three, Finset.sum_singleton, map_one, Matrix.mul_one]
  cgProj_zero n m l h i hi := by
    rw [mem_fusionChannels_three] at h
    fin_cases n <;> fin_cases m <;> fin_cases l <;> simp at h <;> fin_cases i <;>
      simp_all [cgProj3]

/-- `s = e^{πi/6}`, so `t = s² = e^{πi/3}` and `q = s⁴ = e^{2πi/3}`. -/
def sLevelOne : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)

/-- At `s = e^{πi/6}`, `q = s⁴` is a primitive cube root of unity: level one, `p = 3`.
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
theorem sLevelOne_isPrimitiveRoot : IsPrimitiveRoot ((sLevelOne : ℂ) ^ 4) 3 := by
  have h : (sLevelOne : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := by
    rw [sLevelOne, Units.val_mk0, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h]; exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- `q ≠ -1` at `s = e^{πi/6}`. -/
lemma sLevelOne_pow_four_add_one : (sLevelOne : ℂ) ^ 4 + 1 ≠ 0 := by
  intro h
  have h3 := sLevelOne_isPrimitiveRoot.pow_eq_one
  rw [eq_neg_of_add_eq_zero_left h] at h3; norm_num at h3

/-- The fusion coproduct `Δ = PΔ_q` of `U_q^T(sl₂)` at level one: `p = 3`, `q = s⁴ = e^{2πi/3}`,
`G = ℂ × Mat₂(ℂ)`, `½ ⊠ ½ = 0` through the singlet `t e₀⊗e₁ - e₁⊗e₀`; AGS §7.1, (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def fusionCoproductLevelOne : FusionCoproduct sLevelOne 3 :=
  fusionCoproductThree sLevelOne sLevelOne_pow_four_add_one

/-- `R Δ(e) = R` on every `τ^I ⊗ τ^J` for an R-element `R = R_q Δ(e)` (7.17), since `Δ(e)` is an
idempotent.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem isRMatrix_mul_comul_one {s : ℂˣ} {p : ℕ} (D : FusionCoproduct s p)
    (R : truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p) (h : IsRMatrix D R) (n m : Fin (p - 1)) :
    pairRep s p n m (R * D.comul 1) = pairRep s p n m R := by
  rw [map_mul, h n m, Matrix.mul_assoc, ← map_mul, ← map_mul D.comul, one_mul]

/-- The R-element exists at level one (`p = 3`, `q = e^{2πi/3}`).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem exists_isRMatrix_levelOne : ∃ R, IsRMatrix fusionCoproductLevelOne R :=
  ⟨(pairAlgEquiv sLevelOne).symm fun n m =>
      rMatrixRep sLevelOne n m * pairRep sLevelOne 3 n m (fusionCoproductLevelOne.comul 1),
    fun n m => by rw [← pairAlgEquiv_apply, AlgEquiv.apply_symm_apply]⟩

/-- `S_q(E)`. -/
@[simp] lemma quantumAntipode_E : quantumAntipode (FreeAlgebra.ι ℂ Generator.E) =
    MulOpposite.op (-(FreeAlgebra.ι ℂ Generator.E * FreeAlgebra.ι ℂ Generator.Kinv)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `S_q(F)`. -/
@[simp] lemma quantumAntipode_F : quantumAntipode (FreeAlgebra.ι ℂ Generator.F) =
    MulOpposite.op (-(FreeAlgebra.ι ℂ Generator.K * FreeAlgebra.ι ℂ Generator.F)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `S_q(K)`. -/
@[simp] lemma quantumAntipode_K : quantumAntipode (FreeAlgebra.ι ℂ Generator.K) =
    MulOpposite.op (FreeAlgebra.ι ℂ Generator.Kinv) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `S_q(K⁻¹)`. -/
@[simp] lemma quantumAntipode_Kinv : quantumAntipode (FreeAlgebra.ι ℂ Generator.Kinv) =
    MulOpposite.op (FreeAlgebra.ι ℂ Generator.K) :=
  FreeAlgebra.lift_ι_apply _ _

/-- `K⁻¹ K = 1` in every `τ^{n/2}`. -/
lemma physicalRep_Kinv_mul_K (s : ℂˣ) (n : ℕ) :
    physicalRep s n (FreeAlgebra.ι ℂ Generator.Kinv) *
      physicalRep s n (FreeAlgebra.ι ℂ Generator.K) = 1 := by
  rw [physicalRep_Kinv, physicalRep_K, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [← Units.val_mul, ← zpow_add, show 2 * ((j : ℕ) : ℤ) - n + (n - 2 * (j : ℕ)) = 0 by ring,
    zpow_zero, Units.val_one]

/-- `S_q` is an antipode for `Δ_q` in every `τ^{n/2}`: `m(S_q ⊗ id)Δ_q(ξ) = ε(ξ)` for
`ξ = E, F, K`, i.e. `E + S_q(E)K = 0`, `S_q(K⁻¹)F + S_q(F) = 0`, `S_q(K)K = 1`.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem physicalRep_quantumAntipode (s : ℂˣ) (n : ℕ) :
    physicalRep s n (FreeAlgebra.ι ℂ Generator.E) +
        physicalRep s n (quantumAntipode (FreeAlgebra.ι ℂ Generator.E)).unop *
          physicalRep s n (FreeAlgebra.ι ℂ Generator.K) = 0 ∧
      physicalRep s n (quantumAntipode (FreeAlgebra.ι ℂ Generator.Kinv)).unop *
          physicalRep s n (FreeAlgebra.ι ℂ Generator.F) +
        physicalRep s n (quantumAntipode (FreeAlgebra.ι ℂ Generator.F)).unop = 0 ∧
      physicalRep s n (quantumAntipode (FreeAlgebra.ι ℂ Generator.K)).unop *
          physicalRep s n (FreeAlgebra.ι ℂ Generator.K) = 1 := by
  simp only [quantumAntipode_E, quantumAntipode_F, quantumAntipode_K, quantumAntipode_Kinv,
    MulOpposite.unop_op, map_neg, map_mul]
  refine ⟨?_, by rw [add_neg_cancel], physicalRep_Kinv_mul_K s n⟩
  rw [neg_mul, Matrix.mul_assoc, physicalRep_Kinv_mul_K, Matrix.mul_one, add_neg_cancel]

/-- `A` with `τ^{n/2}(S_q x) = A τ^{n/2}(x)ᵀ A⁻¹` at `p = 3`; `A = [[0, -t], [1, 0]]` on
`τ^{1/2}`, `t = s²`. -/
def antipodeConj (s : ℂˣ) (n : Fin (3 - 1)) : Matrix (Idx n) (Idx n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + j = n then (if (i : ℕ) < j then -(s : ℂ) ^ 2 else 1) else 0

/-- `A⁻¹`. -/
def antipodeConjInv (s : ℂˣ) (n : Fin (3 - 1)) : Matrix (Idx n) (Idx n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + j = n then (if (j : ℕ) < i then -((s : ℂ) ^ 2)⁻¹ else 1)
    else 0

/-- `A A⁻¹ = 1` and `A⁻¹ A = 1`. -/
lemma antipodeConj_mul (s : ℂˣ) (n : Fin (3 - 1)) :
    antipodeConj s n * antipodeConjInv s n = 1 ∧ antipodeConjInv s n * antipodeConj s n = 1 := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  fin_cases n <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [antipodeConj, antipodeConjInv, Matrix.mul_apply, Fin.sum_univ_succ, hs]

/-- Every family of blocks lies in `U_q^T(sl₂)` at `p = 3`. -/
lemma mem_truncatedSl2_three (s : ℂˣ) (y : PhysicalBlocks 3) : y ∈ truncatedSl2 s 3 := by
  rw [truncatedSl2_three_eq_top]; exact Algebra.mem_top

/-- The antipode `g ↦ A gᵀ A⁻¹` of `U_q^T(sl₂)` at `p = 3`. -/
def antipode3 (s : ℂˣ) : truncatedSl2 s 3 →ₐ[ℂ] (truncatedSl2 s 3)ᵐᵒᵖ where
  toFun g := MulOpposite.op ⟨fun n => antipodeConj s n * ((g : PhysicalBlocks 3) n)ᵀ *
    antipodeConjInv s n, mem_truncatedSl2_three s _⟩
  map_one' := by
    apply MulOpposite.unop_injective; apply Subtype.ext; funext n
    simp [(antipodeConj_mul s n).1]
  map_mul' g h := by
    apply MulOpposite.unop_injective; apply Subtype.ext; funext n
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subalgebra.coe_mul, Pi.mul_apply,
      Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (antipodeConjInv s n) (antipodeConj s n), (antipodeConj_mul s n).2,
      Matrix.one_mul]
  map_zero' := by
    apply MulOpposite.unop_injective; apply Subtype.ext; funext n; simp
  map_add' g h := by
    apply MulOpposite.unop_injective; apply Subtype.ext; funext n
    simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    apply MulOpposite.unop_injective; apply Subtype.ext; funext n
    simp [Algebra.algebraMap_eq_smul_one, (antipodeConj_mul s n).1]

/-- The antipode of `U_q^T(sl₂)` exists at level one: some `S` has `S(mk x) = mk(S_q x)`.
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem exists_isAntipode_three (s : ℂˣ) :
    ∃ S : truncatedSl2 s 3 →ₐ[ℂ] (truncatedSl2 s 3)ᵐᵒᵖ, IsAntipode S := by
  refine ⟨antipode3 s, ?_⟩
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  suffices h : (antipode3 s).comp (mk s 3) = (AlgHom.op (mk s 3)).comp quantumAntipode from
    fun x => DFunLike.congr_fun h x
  refine FreeAlgebra.hom_ext (funext fun g => ?_)
  apply MulOpposite.unop_injective; apply Subtype.ext; funext n
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;> cases g <;>
    simp [antipode3, antipodeConj, antipodeConjInv, Matrix.mul_apply, Fin.sum_univ_succ,
      Units.val_zpow_eq_zpow_val, hs]

/-- Every antipode `S` of `U_q^T(sl₂)` satisfies `S²(E) = K E K⁻¹`, as `S_q² = Ad K` for Kassel's
`S_q(E) = -EK⁻¹` (the opposite side `S_q(E) = -K⁻¹E` would give `K⁻¹ E K`).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
theorem isAntipode_sq_E {s : ℂˣ} {p : ℕ} (S : truncatedSl2 s p →ₐ[ℂ] (truncatedSl2 s p)ᵐᵒᵖ)
    (hS : IsAntipode S) :
    (S (S (mk s p (FreeAlgebra.ι ℂ Generator.E))).unop).unop =
      mk s p (FreeAlgebra.ι ℂ Generator.K * FreeAlgebra.ι ℂ Generator.E *
        FreeAlgebra.ι ℂ Generator.Kinv) := by
  rw [hS, MulOpposite.unop_op, hS, MulOpposite.unop_op, quantumAntipode_E, MulOpposite.unop_op,
    map_neg, map_mul, quantumAntipode_E, quantumAntipode_Kinv]
  simp only [MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op]
  congr 1; noncomm_ring

/-- `φ = 0` is not a `6j` re-associator once there is a physical colour (`p ≥ 2`): (7.16) on the
trivial labels forces `C(00|0)(1 ⊗ C(00|0)) φ^{000} ≠ 0`.
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
theorem not_isSixJAssociator_zero (s : ℂˣ) (p : ℕ) (hp : 2 ≤ p) (D : FusionCoproduct s p) :
    ¬ IsSixJAssociator D 0 := by
  rintro ⟨-, h⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin (p - 1), (o : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have h0' : fusionChannels p o o = {o} := by
    have := fusionChannels_zero_left p (by omega) o
    rwa [show (⟨0, by omega⟩ : Fin (p - 1)) = o from Fin.ext ho.symm] at this
  have hmem : o ∈ fusionChannels p o o := by rw [h0']; simp
  have h0 := h o o o o o hmem hmem
  have hc : recouplingCoeff s o o o o o o = 1 := by
    rw [ho]
    simp [recouplingCoeff, tetrahedralCoefficient, colorWeight, trihedralCoefficient,
      balancedFactorial, balancedInt, racahQuadSum, racahFaceSum, sixJSymbol, racahSum,
      Fin.prod_univ_succ]
  rw [map_zero, Matrix.mul_zero, h0', Finset.filter_singleton, if_pos hmem, Finset.sum_singleton,
    hc, one_smul] at h0
  have hC : D.cgProj o o o * (D.cgProj o o o ⊗ₖ (1 : Matrix (Idx o) (Idx o) ℂ)) = 0 := by
    ext i j
    have := congrFun (congrFun h0 i) ((Equiv.prodAssoc _ _ _) j)
    simpa using this.symm
  have h1 := D.cgProj_mul_cgEmbed o o o hmem
  have key : D.cgProj o o o * (D.cgProj o o o ⊗ₖ (1 : Matrix (Idx o) (Idx o) ℂ)) *
      ((D.cgEmbed o o o ⊗ₖ (1 : Matrix (Idx o) (Idx o) ℂ)) * D.cgEmbed o o o) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.cgProj o o o ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      h1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, h1]
  rw [hC, Matrix.zero_mul] at key
  have := congrFun (congrFun key 0) 0
  simp at this

/-- `τ^I ⊗ τ^J ⊗ τ^K` on a pure tensor. -/
lemma tripleRep_tmul (s : ℂˣ) (n m l : Fin (3 - 1)) (a : truncatedSl2 s 3)
    (w : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3) :
    tripleRep s 3 n m l (a ⊗ₜ w) = rep s 3 n a ⊗ₖ pairRep s 3 m l w := by
  simp [tripleRep]

/-- `τ^I ⊗ τ^J` on a pure tensor. -/
lemma pairRep_tmul (s : ℂˣ) (n m : Fin (3 - 1)) (a b : truncatedSl2 s 3) :
    pairRep s 3 n m (a ⊗ₜ b) = rep s 3 n a ⊗ₖ rep s 3 m b := by
  simp [pairRep]

/-- `G^{⊗3} ≃ ∏_{n,m,l} Mat_{(n+1)(m+1)(l+1)}(ℂ)` at `p = 3`, linearly. -/
def tripleEquiv (s : ℂˣ) :
    truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3) ≃ₗ[ℂ]
      ∀ n m l : Fin (3 - 1), Matrix (Idx n × (Idx m × Idx l)) (Idx n × (Idx m × Idx l)) ℂ :=
  TensorProduct.congr (blocksEquiv s).toLinearEquiv (pairEquiv s) ≪≫ₗ
    TensorProduct.piLeft .. ≪≫ₗ LinearEquiv.piCongrRight fun _ =>
      TensorProduct.piRight .. ≪≫ₗ LinearEquiv.piCongrRight fun _ =>
        TensorProduct.piRight .. ≪≫ₗ LinearEquiv.piCongrRight fun _ => kronEquiv _ _

/-- The `(n, m, l)` block of `tripleEquiv` is `tripleRep`. -/
lemma tripleEquiv_apply (s : ℂˣ) (z : truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ]
    truncatedSl2 s 3)) (n m l : Fin (3 - 1)) : tripleEquiv s z n m l = tripleRep s 3 n m l z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, map_zero]; rfl
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [tripleEquiv, kronEquiv_apply, tripleRep, pairRep, rep, blocksEquiv,
        pairEquiv, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hb, hc]
  | add a b ha hb => simp [ha, hb]

/-- `(τ^n ⊗ τ^m ⊗ τ^l)((id ⊗ Δ) z) = (1 ⊗ e) (τ^n ⊗ τ^c)(z) (1 ⊗ C)`, `c = m ⊠ l`. -/
lemma tripleRep_map_comul_three (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0)
    (z : truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3) (n m l : Fin (3 - 1)) :
    tripleRep s 3 n m l (TensorProduct.map LinearMap.id
        ((fusionCoproductThree s hs4).comul : truncatedSl2 s 3 →ₗ[ℂ] _) z) =
      ((1 : Matrix (Idx n) (Idx n) ℂ) ⊗ₖ cgEmbed3 s m l (channelThree m l)) *
        pairRep s 3 n (channelThree m l) z *
          ((1 : Matrix (Idx n) (Idx n) ℂ) ⊗ₖ cgProj3 s m l (channelThree m l)) := by
  rw [tripleRep_map_comul, fusionChannels_three, Finset.sum_singleton]
  rfl

/-- The `P`-tree embedding `(1 ⊗ e(JK|P)) e(IP|L)`, `P = J ⊠ K`, `L = I ⊠ P`. -/
def pTreeEmbed (s : ℂˣ) (I J K : Fin (3 - 1)) :
    Matrix (Idx I × (Idx J × Idx K)) (Idx (channelThree I (channelThree J K))) ℂ :=
  ((1 : Matrix (Idx I) (Idx I) ℂ) ⊗ₖ cgEmbed3 s J K (channelThree J K)) *
    cgEmbed3 s I (channelThree J K) (channelThree I (channelThree J K))

/-- The `P`-tree `C(IP|L)(1 ⊗ C(JK|P))`. -/
def pTree (s : ℂˣ) (I J K : Fin (3 - 1)) :
    Matrix (Idx (channelThree I (channelThree J K))) (Idx I × (Idx J × Idx K)) ℂ :=
  cgProj3 s I (channelThree J K) (channelThree I (channelThree J K)) *
    ((1 : Matrix (Idx I) (Idx I) ℂ) ⊗ₖ cgProj3 s J K (channelThree J K))

/-- The `Q`-tree `C(QK|L)(C(IJ|Q) ⊗ 1)`, `Q = I ⊠ J`, on `τ^I ⊗ (τ^J ⊗ τ^K)`. -/
def qTree (s : ℂˣ) (I J K : Fin (3 - 1)) :
    Matrix (Idx (channelThree I (channelThree J K))) (Idx I × (Idx J × Idx K)) ℂ :=
  (cgProj3 s (channelThree I J) K (channelThree I (channelThree J K)) *
    (cgProj3 s I J (channelThree I J) ⊗ₖ (1 : Matrix (Idx K) (Idx K) ℂ))).submatrix id
      (Equiv.prodAssoc _ _ _).symm

/-- `pTree * pTreeEmbed = 1`. -/
lemma pTree_mul_pTreeEmbed (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) (I J K : Fin (3 - 1)) :
    pTree s I J K * pTreeEmbed s I J K = 1 := by
  rw [pTree, pTreeEmbed, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← Matrix.mul_kronecker_mul, proj_mul_embed s hs4 _ _ _ rfl, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul, proj_mul_embed s hs4 _ _ _ rfl]

/-- The blocks of `φ` at `p = 3`: `{K J P; I L Q} · (P-tree embedding) · (Q-tree)`. -/
def phiBlocks (s : ℂˣ) (I J K : Fin (3 - 1)) :
    Matrix (Idx I × (Idx J × Idx K)) (Idx I × (Idx J × Idx K)) ℂ :=
  recouplingCoeff s I J K (channelThree I (channelThree J K)) (channelThree J K)
    (channelThree I J) • (pTreeEmbed s I J K * qTree s I J K)

/-- The re-associator at `p = 3`. -/
def phi3 (s : ℂˣ) : truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3) :=
  (tripleEquiv s).symm fun I J K => phiBlocks s I J K

/-- `(τ^I ⊗ τ^J ⊗ τ^K)((id ⊗ Δ)Δ(e)) = pTreeEmbed · pTree`. -/
lemma tripleRep_comulComul_one (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) (I J K : Fin (3 - 1)) :
    tripleRep s 3 I J K (TensorProduct.map LinearMap.id
        ((fusionCoproductThree s hs4).comul : truncatedSl2 s 3 →ₗ[ℂ] _)
          ((fusionCoproductThree s hs4).comul 1)) = pTreeEmbed s I J K * pTree s I J K := by
  rw [tripleRep_map_comul_three]
  erw [pairRep_comul3]
  rw [map_one, Matrix.mul_one, pTreeEmbed, pTree]
  simp only [Matrix.mul_assoc]

/-- The second condition of `IsSixJAssociator` at `p = 3`, for any block family. -/
lemma sixJ_condition_iff (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0)
    (φ : truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3)) :
    (∀ I J K L P : Fin (3 - 1), P ∈ fusionChannels 3 J K → L ∈ fusionChannels 3 I P →
      (fusionCoproductThree s hs4).cgProj I P L *
          ((1 : Matrix (Idx I) (Idx I) ℂ) ⊗ₖ (fusionCoproductThree s hs4).cgProj J K P) *
            tripleRep s 3 I J K φ =
        ∑ Q ∈ (fusionChannels 3 I J).filter (L ∈ fusionChannels 3 · K),
          recouplingCoeff s I J K L P Q • ((fusionCoproductThree s hs4).cgProj Q K L *
            ((fusionCoproductThree s hs4).cgProj I J Q ⊗ₖ
              (1 : Matrix (Idx K) (Idx K) ℂ))).submatrix id (Equiv.prodAssoc _ _ _).symm) ↔
      ∀ I J K : Fin (3 - 1), pTree s I J K * tripleRep s 3 I J K φ =
        recouplingCoeff s I J K (channelThree I (channelThree J K)) (channelThree J K)
          (channelThree I J) • qTree s I J K := by
  have hL (I J K : Fin (3 - 1)) :
      channelThree I (channelThree J K) ∈ fusionChannels 3 (channelThree I J) K := by
    rw [mem_fusionChannels_three]
    fin_cases I <;> fin_cases J <;> fin_cases K <;> rfl
  constructor
  · intro h I J K
    have := h I J K (channelThree I (channelThree J K)) (channelThree J K)
      (by rw [fusionChannels_three]; simp) (by rw [fusionChannels_three]; simp)
    rw [fusionChannels_three I J, Finset.filter_singleton, if_pos (hL I J K),
      Finset.sum_singleton] at this
    exact this
  · intro h I J K L P hP hL'
    rw [fusionChannels_three, Finset.mem_singleton] at hP hL'
    subst hP hL'
    rw [fusionChannels_three I J, Finset.filter_singleton, if_pos (hL I J K),
      Finset.sum_singleton]
    exact h I J K

/-- The `6j` re-associator exists at every `s` with `s⁴ ≠ -1` at `p = 3`. -/
lemma isSixJAssociator_phi3 (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) :
    IsSixJAssociator (fusionCoproductThree s hs4) (phi3 s) := by
  have hφ (I J K : Fin (3 - 1)) : tripleRep s 3 I J K (phi3 s) = phiBlocks s I J K := by
    rw [← tripleEquiv_apply, phi3, LinearEquiv.apply_symm_apply]
  refine ⟨?_, (sixJ_condition_iff s hs4 _).2 fun I J K => ?_⟩
  · apply (tripleEquiv s).injective
    funext I J K
    rw [tripleEquiv_apply, tripleEquiv_apply, map_mul, tripleRep_comulComul_one, hφ, phiBlocks,
      Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (pTree s I J K),
      pTree_mul_pTreeEmbed s hs4, Matrix.one_mul]
  · rw [hφ, phiBlocks, Matrix.mul_smul, ← Matrix.mul_assoc, pTree_mul_pTreeEmbed s hs4,
      Matrix.one_mul]

/-- The `6j` re-associator exists at level one (`p = 3`, `q = e^{2πi/3}`).
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
theorem exists_isSixJAssociator_levelOne : ∃ φ, IsSixJAssociator fusionCoproductLevelOne φ :=
  ⟨phi3 sLevelOne, isSixJAssociator_phi3 sLevelOne sLevelOne_pow_four_add_one⟩

set_option maxRecDepth 20000 in
/-- At `p = 3` a `6j` re-associator is `phi3` (its blocks are pinned by (7.16) and
`φ = (id ⊗ Δ)Δ(e) φ`). -/
lemma eq_phi3_of_isSixJAssociator (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0)
    (φ : truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3))
    (h : IsSixJAssociator (fusionCoproductThree s hs4) φ) : φ = phi3 s := by
  obtain ⟨h1, h2⟩ := h
  rw [sixJ_condition_iff] at h2
  apply (tripleEquiv s).injective
  funext I J K
  rw [phi3, LinearEquiv.apply_symm_apply, tripleEquiv_apply]
  have key := (map_mul (tripleRep s 3 I J K) _ φ).symm.trans (congrArg (tripleRep s 3 I J K) h1)
  rw [tripleRep_comulComul_one] at key
  rw [← key, Matrix.mul_assoc, h2, phiBlocks, Matrix.mul_smul]

/-- `(τ^n ⊗ τ^m)((id ⊗ ε ⊗ id) z)` is the `(n, 0, m)` block of `z`. -/
lemma pairRep_counitMiddle (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0)
    (z : truncatedSl2 s 3 ⊗[ℂ] (truncatedSl2 s 3 ⊗[ℂ] truncatedSl2 s 3)) (n m : Fin (3 - 1)) :
    pairRep s 3 n m (TensorProduct.map LinearMap.id
      ((TensorProduct.lid ℂ (truncatedSl2 s 3)).toLinearMap ∘ₗ
        TensorProduct.map (fusionCoproductThree s hs4).counit.toLinearMap LinearMap.id) z) =
      (tripleRep s 3 n ⟨0, by decide⟩ m z).submatrix (fun ab => (ab.1, (0, ab.2)))
        (fun ab => (ab.1, (0, ab.2))) := by
  induction z using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => ext; simp
    | tmul b c =>
      ext ⟨i, k⟩ ⟨j, l⟩
      simp [tripleRep_tmul, pairRep_tmul, fusionCoproductThree, counit3, rep, mul_left_comm]
    | add b c hb hc =>
      rw [TensorProduct.tmul_add, map_add, map_add, hb, hc, map_add]; rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]; rfl

/-- The coproduct of `fusionCoproductThree`. -/
lemma fusionCoproductThree_comul (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) :
    (fusionCoproductThree s hs4).comul = comul3 s hs4 := rfl

/-- `[2] = s² + s⁻² ≠ 0` when `s⁴ ≠ -1`. -/
lemma balancedInt_two_ne_zero (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) :
    balancedInt (s ^ 2) 2 ≠ (0 : ℂ) := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  intro h
  apply hs4
  simp [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val] at h
  field_simp at h
  linear_combination h

/-- A sum over `τ^{L/2}`'s basis at `p = 3`, without unfolding `L`. -/
lemma sum_idx_three (L : Fin (3 - 1)) (f : Idx L → ℂ) :
    ∑ x, f x = f 0 + if (L : ℕ) = 1 then f (Fin.last L) else 0 := by
  fin_cases L <;> simp [Fin.sum_univ_succ, Fin.last]

/-- `{0 0 0; 0 0 0} = 1`, the recoupling coefficient with every label trivial. -/
lemma recouplingCoeff_zero_zero_zero (s : ℂˣ) : recouplingCoeff s 0 0 0 0 0 0 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three]

/-- The level-one coefficient `(I, J, K) = (0, 0, 1)` through the trivial middle label. -/
lemma recouplingCoeff_zero_zero_one (s : ℂˣ) (h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ)) :
    recouplingCoeff s 0 0 1 1 1 0 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three, h2]

/-- The level-one coefficient `(I, J, K) = (1, 0, 0)` through the trivial middle label. -/
lemma recouplingCoeff_one_zero_zero (s : ℂˣ) (h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ)) :
    recouplingCoeff s 1 0 0 1 0 1 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three, h2]

/-- The level-one coefficient `(I, J, K) = (1, 0, 1)` through the trivial middle label. -/
lemma recouplingCoeff_one_zero_one (s : ℂˣ) (h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ)) :
    recouplingCoeff s 1 0 1 0 1 1 = 1 := by
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three, h2]

/-- The level-one recoupling coefficients through a trivial middle label are `1`,
`{K 0 K; I L I} = 1` for `L = I ⊠ K`, when `s⁴ ≠ -1`. -/
lemma recouplingCoeff_zero_middle_three (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0)
    (I K : Fin (3 - 1)) :
    recouplingCoeff s I (⟨0, Nat.two_pos⟩ : Fin (3 - 1)) K
      (channelThree I (channelThree ⟨0, Nat.two_pos⟩ K)) (channelThree ⟨0, Nat.two_pos⟩ K)
        (channelThree I ⟨0, Nat.two_pos⟩) = 1 := by
  have h2 := balancedInt_two_ne_zero s hs4
  fin_cases I <;> fin_cases K
  exacts [recouplingCoeff_zero_zero_zero s, recouplingCoeff_zero_zero_one s h2,
    recouplingCoeff_one_zero_zero s h2, recouplingCoeff_one_zero_one s h2]

/-- The `(I, 0, K)` blocks of `phi3` carry no recoupling coefficient. -/
lemma phiBlocks_zero_middle (s : ℂˣ) (hs4 : (s : ℂ) ^ 4 + 1 ≠ 0) (I K : Fin (3 - 1)) :
    phiBlocks s I ⟨0, Nat.two_pos⟩ K =
      pTreeEmbed s I ⟨0, Nat.two_pos⟩ K * qTree s I ⟨0, Nat.two_pos⟩ K := by
  rw [phiBlocks, recouplingCoeff_zero_middle_three s hs4, one_smul]

/-- The `(0, 0, 0)` block identity of the level-one `P`- and `Q`-trees. -/
lemma pTreeEmbed_mul_qTree_zero_middle_00 (s : ℂˣ) (n m : Fin (3 - 1)) (hn : (n : ℕ) = 0)
    (hm : (m : ℕ) = 0) :
    (pTreeEmbed s n ⟨0, Nat.two_pos⟩ m * qTree s n ⟨0, Nat.two_pos⟩ m).submatrix
      (fun ab => (ab.1, (0, ab.2))) (fun ab => (ab.1, (0, ab.2))) =
        cgEmbed3 s n m (channelThree n m) * cgProj3 s n m (channelThree n m) := by
  obtain rfl : n = ⟨0, Nat.two_pos⟩ := Fin.ext hn
  obtain rfl : m = ⟨0, Nat.two_pos⟩ := Fin.ext hm
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pTreeEmbed, qTree, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, id,
    Equiv.prodAssoc_symm_apply, cgProj3, cgEmbed3, Matrix.of_apply,
    Matrix.one_apply, sum_idx_three]
  fin_cases i; fin_cases k; fin_cases j; fin_cases l
  simp [channelThree]

/-- The `(0, 0, 1)` block identity of the level-one `P`- and `Q`-trees. -/
lemma pTreeEmbed_mul_qTree_zero_middle_01 (s : ℂˣ) (n m : Fin (3 - 1)) (hn : (n : ℕ) = 0)
    (hm : (m : ℕ) = 1) :
    (pTreeEmbed s n ⟨0, Nat.two_pos⟩ m * qTree s n ⟨0, Nat.two_pos⟩ m).submatrix
      (fun ab => (ab.1, (0, ab.2))) (fun ab => (ab.1, (0, ab.2))) =
        cgEmbed3 s n m (channelThree n m) * cgProj3 s n m (channelThree n m) := by
  obtain rfl : n = ⟨0, Nat.two_pos⟩ := Fin.ext hn
  obtain rfl : m = ⟨1, Nat.one_lt_two⟩ := Fin.ext hm
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pTreeEmbed, qTree, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, id,
    Equiv.prodAssoc_symm_apply, cgProj3, cgEmbed3, Matrix.of_apply,
    Matrix.one_apply, sum_idx_three]
  fin_cases i; fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [channelThree]

/-- The `(1, 0, 0)` block identity of the level-one `P`- and `Q`-trees. -/
lemma pTreeEmbed_mul_qTree_zero_middle_10 (s : ℂˣ) (n m : Fin (3 - 1)) (hn : (n : ℕ) = 1)
    (hm : (m : ℕ) = 0) :
    (pTreeEmbed s n ⟨0, Nat.two_pos⟩ m * qTree s n ⟨0, Nat.two_pos⟩ m).submatrix
      (fun ab => (ab.1, (0, ab.2))) (fun ab => (ab.1, (0, ab.2))) =
        cgEmbed3 s n m (channelThree n m) * cgProj3 s n m (channelThree n m) := by
  obtain rfl : n = ⟨1, Nat.one_lt_two⟩ := Fin.ext hn
  obtain rfl : m = ⟨0, Nat.two_pos⟩ := Fin.ext hm
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pTreeEmbed, qTree, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, id,
    Equiv.prodAssoc_symm_apply, cgProj3, cgEmbed3, Matrix.of_apply,
    Matrix.one_apply, sum_idx_three]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [channelThree, Fin.sum_univ_succ, Finset.filter_singleton]

/-- The `(1, 0, 1)` block identity of the level-one `P`- and `Q`-trees. -/
lemma pTreeEmbed_mul_qTree_zero_middle_11 (s : ℂˣ) (n m : Fin (3 - 1)) (hn : (n : ℕ) = 1)
    (hm : (m : ℕ) = 1) :
    (pTreeEmbed s n ⟨0, Nat.two_pos⟩ m * qTree s n ⟨0, Nat.two_pos⟩ m).submatrix
      (fun ab => (ab.1, (0, ab.2))) (fun ab => (ab.1, (0, ab.2))) =
        cgEmbed3 s n m (channelThree n m) * cgProj3 s n m (channelThree n m) := by
  obtain rfl : n = ⟨1, Nat.one_lt_two⟩ := Fin.ext hn
  obtain rfl : m = ⟨1, Nat.one_lt_two⟩ := Fin.ext hm
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pTreeEmbed, qTree, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, id,
    Equiv.prodAssoc_symm_apply, cgProj3, cgEmbed3, Matrix.of_apply,
    Matrix.one_apply, sum_idx_three]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [channelThree]

/-- On `τ^n ⊗ τ^0 ⊗ τ^m` the `P`-tree embedding followed by the `Q`-tree is
`e(nm|l) C(nm|l)`, through the canonical unit channels. -/
lemma pTreeEmbed_mul_qTree_zero_middle (s : ℂˣ) (n m : Fin (3 - 1)) :
    (pTreeEmbed s n ⟨0, Nat.two_pos⟩ m * qTree s n ⟨0, Nat.two_pos⟩ m).submatrix
      (fun ab => (ab.1, (0, ab.2))) (fun ab => (ab.1, (0, ab.2))) =
        cgEmbed3 s n m (channelThree n m) * cgProj3 s n m (channelThree n m) := by
  fin_cases n <;> fin_cases m
  exacts [pTreeEmbed_mul_qTree_zero_middle_00 s _ _ rfl rfl,
    pTreeEmbed_mul_qTree_zero_middle_01 s _ _ rfl rfl,
    pTreeEmbed_mul_qTree_zero_middle_10 s _ _ rfl rfl,
    pTreeEmbed_mul_qTree_zero_middle_11 s _ _ rfl rfl]

/-- The triangle (7.2) at level one: every `6j` re-associator `φ` of `fusionCoproductLevelOne`
satisfies `(id ⊗ ε ⊗ id)φ = Δ(e)`, because the unit channels are the canonical identifications.
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
theorem isSixJAssociator_levelOne_counit
    (φ : truncatedSl2 sLevelOne 3 ⊗[ℂ] (truncatedSl2 sLevelOne 3 ⊗[ℂ] truncatedSl2 sLevelOne 3))
    (h : IsSixJAssociator fusionCoproductLevelOne φ) :
    TensorProduct.map LinearMap.id ((TensorProduct.lid ℂ (truncatedSl2 sLevelOne 3)).toLinearMap ∘ₗ
      TensorProduct.map fusionCoproductLevelOne.counit.toLinearMap LinearMap.id) φ =
        fusionCoproductLevelOne.comul 1 := by
  unfold fusionCoproductLevelOne at h ⊢
  have hs4 := sLevelOne_pow_four_add_one
  rw [eq_phi3_of_isSixJAssociator sLevelOne hs4 φ h]
  apply (pairEquiv sLevelOne).injective
  funext n m
  rw [pairEquiv_apply, pairEquiv_apply, pairRep_counitMiddle sLevelOne hs4,
    fusionCoproductThree_comul, pairRep_comul3, ← tripleEquiv_apply, phi3,
    LinearEquiv.apply_symm_apply, map_one, Matrix.mul_one, phiBlocks_zero_middle sLevelOne hs4,
    pTreeEmbed_mul_qTree_zero_middle]

/-! ### Level two

For `p = 4` nothing of spin `½` in `½ ⊗ ½ ⊗ ½` is truncated, and the re-associator is trivial there.
This needs the scale of the Clebsch–Gordan maps that belongs to the `6j`-symbols. -/

section LevelTwo

/-- `[2] = t + t⁻¹`. -/
lemma balancedInt_two (s : ℂˣ) :
    balancedInt (s ^ 2) 2 = (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ := by
  simp [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
    show Int.sign 2 = 1 from rfl]

/-- `C(½½|0)` -/
def cg110 (s : ℂˣ) : Matrix (Idx 0) (Idx 1 × Idx 1) ℂ :=
  Matrix.of fun _ ab => !![0, 1; -((s : ℂ) ^ 2)⁻¹, 0] ab.1 ab.2

/-- `C(½½|1)` -/
def cg112 (s : ℂˣ) : Matrix (Idx 2) (Idx 1 × Idx 1) ℂ :=
  Matrix.of fun i ab => if (i : ℕ) = ab.1 + ab.2 then
    !![1, (balancedInt (s ^ 2) 2)⁻¹; (s : ℂ) ^ 2 * (balancedInt (s ^ 2) 2)⁻¹, 1] ab.1 ab.2 else 0

/-- `C(½1|½)` -/
def cg121 (s : ℂˣ) : Matrix (Idx 1) (Idx 1 × Idx 2) ℂ :=
  Matrix.of fun i ab => if (i : ℕ) + 1 = ab.1 + ab.2 then
    !![0, 1, 1; -((s : ℂ) ^ 2)⁻¹, -((s : ℂ) ^ 4)⁻¹, 0] ab.1 ab.2 else 0

/-- `C(1½|½)` -/
def cg211 (s : ℂˣ) : Matrix (Idx 1) (Idx 2 × Idx 1) ℂ :=
  Matrix.of fun i ab => if (i : ℕ) + 1 = ab.1 + ab.2 then
    !![0, 1; -((s : ℂ) ^ 4)⁻¹, 1; -((s : ℂ) ^ 2)⁻¹, 0] ab.1 ab.2 else 0

variable {s : ℂˣ} (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) 4) (D : FusionCoproduct s 4)

include hs in
lemma cgProj_110 : D.cgProj ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = cg110 s := by
  have h0 : (s : ℂ) ≠ 0 := s.ne_zero
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by norm_num)) (fun g hg => ?_) fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases i; fin_cases a <;> fin_cases b <;>
        simp [cg110, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
          Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val]
  · obtain rfl : i = 1 := Fin.ext (by simpa using hi)
    simp [cg110]

include hs in
lemma cgProj_112 : D.cgProj ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ = cg112 s := by
  have h0 : (s : ℂ) ≠ 0 := s.ne_zero
  have h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ) := balancedInt_ne_zero hs (by norm_num) (by norm_num)
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by norm_num)) (fun g hg => ?_) fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [cg112, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
          Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val, h2, h0,
          Finset.filter_singleton]
    all_goals
      first | ring1 | (field_simp; done) | (field_simp; rw [balancedInt_two]; field_simp; ring1)
  · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    simp [cg112]

include hs in
lemma cgProj_121 : D.cgProj ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ = cg121 s := by
  have h0 : (s : ℂ) ≠ 0 := s.ne_zero
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by norm_num)) (fun g hg => ?_) fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [cg121, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
          Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val, h0]
    all_goals try rw [balancedInt_two]
    all_goals first | ring1 | (field_simp; done) | (field_simp; ring1)
  · obtain rfl : i = 1 := Fin.ext (by simpa using hi)
    simp [cg121]

include hs in
lemma cgProj_211 : D.cgProj ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ = cg211 s := by
  have h0 : (s : ℂ) ≠ 0 := s.ne_zero
  refine cgProj_eq hs D ((mem_fusionChannels _ _ _).2 (by norm_num)) (fun g hg => ?_) fun i hi => ?_
  · cases g <;> first | exact absurd rfl hg | skip
    all_goals
      ext i ⟨a, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [cg211, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
          Matrix.diagonal_apply, Matrix.one_apply, Units.val_zpow_eq_zpow_val, h0]
    all_goals try rw [balancedInt_two]
    all_goals first | ring1 | (field_simp; done) | (field_simp; ring1)
  · obtain rfl : i = 1 := Fin.ext (by simpa using hi)
    simp [cg211]

lemma fusionChannels_four :
    fusionChannels 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ = {⟨0, by norm_num⟩, ⟨2, by norm_num⟩} ∧
    fusionChannels 4 ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = {⟨1, by norm_num⟩} ∧
    fusionChannels 4 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ = {⟨1, by norm_num⟩} ∧
    fusionChannels 4 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ = {⟨1, by norm_num⟩} ∧
    fusionChannels 4 ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ = {⟨1, by norm_num⟩} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext l <;> rw [mem_fusionChannels] <;> fin_cases l <;> simp

/-- The coefficients of the recoupling on `½ ⊗ ½ ⊗ ½`. -/
lemma recouplingCoeff_one (s : ℂˣ) (h2 : balancedInt (s ^ 2) 2 ≠ (0 : ℂ))
    (h3 : balancedInt (s ^ 2) 3 ≠ (0 : ℂ)) :
    recouplingCoeff s 1 1 1 1 0 0 = -(balancedInt (s ^ 2) 2)⁻¹ ∧
    recouplingCoeff s 1 1 1 1 0 2 = 1 ∧
    recouplingCoeff s 1 1 1 1 2 0 = balancedInt (s ^ 2) 3 / balancedInt (s ^ 2) 2 ^ 2 ∧
    recouplingCoeff s 1 1 1 1 2 2 = (balancedInt (s ^ 2) 2)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [recouplingCoeff, tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, trihedralCoefficient, colorWeight, balancedFactorial, Finset.prod_range_succ,
    Fin.prod_univ_four, Fin.prod_univ_three, h2, h3]
  all_goals field_simp

/-- `[3] = t² + 1 + t⁻²`. -/
lemma balancedInt_three (s : ℂˣ) :
    balancedInt (s ^ 2) 3 = (s : ℂ) ^ 4 + 1 + ((s : ℂ) ^ 4)⁻¹ := by
  simp [balancedInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val,
    show Int.sign 3 = 1 from rfl]
  ring

include hs in
/-- The recoupling identity on `½ ⊗ ½ ⊗ ½`. -/
lemma recoupling_four (P : Fin (4 - 1))
    (hP : P ∈ fusionChannels 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) :
    ∑ Q ∈ (fusionChannels 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩).filter
        (⟨1, by norm_num⟩ ∈ fusionChannels 4 · ⟨1, by norm_num⟩),
      recouplingCoeff s 1 1 1 1 P Q • (D.cgProj Q ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ *
        (D.cgProj ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ Q ⊗ₖ
          (1 : Matrix (Idx 1) (Idx 1) ℂ))).submatrix id (Equiv.prodAssoc _ _ _).symm =
      D.cgProj ⟨1, by norm_num⟩ P ⟨1, by norm_num⟩ * ((1 : Matrix (Idx 1) (Idx 1) ℂ) ⊗ₖ
        D.cgProj ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fusionChannels_four
  have hfilter : (fusionChannels 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩).filter
      (⟨1, by norm_num⟩ ∈ fusionChannels 4 · ⟨1, by norm_num⟩) =
        {⟨0, by norm_num⟩, ⟨2, by norm_num⟩} := by
    rw [h1, Finset.filter_insert, Finset.filter_singleton, h4, h5]
    simp
  rw [hfilter, Finset.sum_pair (by simp)]
  rw [h1] at hP
  have h0 : (s : ℂ) ≠ 0 := s.ne_zero
  have h2' : balancedInt (s ^ 2) 2 ≠ (0 : ℂ) := balancedInt_ne_zero hs (by norm_num) (by norm_num)
  have h3' : balancedInt (s ^ 2) 3 ≠ (0 : ℂ) := balancedInt_ne_zero hs (by norm_num) (by norm_num)
  obtain ⟨r1, r2, r3, r4⟩ := recouplingCoeff_one s h2' h3'
  have b2 : balancedInt (s ^ 2) 2 = ((s : ℂ) ^ 4 + 1) / (s : ℂ) ^ 2 := by
    rw [balancedInt_two]
    field_simp
  have b3 : balancedInt (s ^ 2) 3 = ((s : ℂ) ^ 8 + (s : ℂ) ^ 4 + 1) / (s : ℂ) ^ 4 := by
    rw [balancedInt_three]
    field_simp
  have hq : (s : ℂ) ^ 4 + 1 ≠ 0 := fun h => h2' (by rw [b2, h, zero_div])
  rcases Finset.mem_insert.1 hP with rfl | hP
  · simp only [r1, r2]
    rw [cgProj_110 hs D, cgProj_112 hs D, cgProj_211 hs D,
      cgProj_unit_left hs D ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ rfl,
      cgProj_unit_right hs D ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ rfl]
    ext i ⟨a, b, c⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [cg110, cg112, cg211, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
        Matrix.one_apply]
    all_goals
      simp only [b2]
      field_simp
      try ring1
  · obtain rfl := Finset.mem_singleton.1 hP
    simp only [r3, r4]
    rw [cgProj_110 hs D, cgProj_112 hs D, cgProj_211 hs D, cgProj_121 hs D,
      cgProj_unit_left hs D ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ rfl]
    ext i ⟨a, b, c⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [cg110, cg112, cg121, cg211, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
        Matrix.one_apply]
    all_goals
      simp only [b2, b3]
      field_simp
      try ring1

include hs in
/-- At level two the re-associator is trivial on `½ ⊗ ½ ⊗ ½`: it is the projector onto the part that
is not truncated. -/
theorem tripleRep_isSixJAssociator_levelTwo
    (φ : truncatedSl2 s 4 ⊗[ℂ] (truncatedSl2 s 4 ⊗[ℂ] truncatedSl2 s 4))
    (h : IsSixJAssociator D φ) :
    tripleRep s 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ φ =
      tripleRep s 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
        (TensorProduct.map LinearMap.id (D.comul : truncatedSl2 s 4 →ₗ[ℂ] _) (D.comul 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fusionChannels_four
  have hL : ∀ P ∈ fusionChannels 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩,
      fusionChannels 4 ⟨1, by norm_num⟩ P = {⟨1, by norm_num⟩} := by
    intro P hP
    rw [h1] at hP
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact h2
    · obtain rfl := Finset.mem_singleton.1 hP
      exact h3
  have key := congrArg (tripleRep s 4 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) h.1
  rw [map_mul] at key
  rw [← key, tripleRep_map_comul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP => ?_
  have h6 := h.2 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ P hP
    (by rw [hL P hP]; exact Finset.mem_singleton_self _)
  rw [recoupling_four hs D P hP] at h6
  rw [D.pairRep_comul_one, hL P hP, Finset.sum_singleton]
  simp only [Matrix.mul_assoc] at h6 ⊢
  rw [h6]

end LevelTwo

end TruncatedSl2Sanity

namespace TruncatedSl2Sanity

/-- `E F ≠ F E` in `Words` (seen in `τ^{1/2}` at `s = 1`, entry `(0,0)`: `1 ≠ 0`), so `Words` has
two distinct explicit elements: it is neither the empty, nor the one-point, nor a commutative type.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem words_E_mul_F_ne_F_mul_E :
    (FreeAlgebra.ι ℂ Generator.E * FreeAlgebra.ι ℂ Generator.F : Words) ≠
      FreeAlgebra.ι ℂ Generator.F * FreeAlgebra.ι ℂ Generator.E := by
  intro h
  have := congrArg (fun x : Words => physicalRep 1 1 x 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at this

/-- The weight bases of `τ^{1/2}` and `τ^1` have `2` and `3` elements, not `0` or `1` (the empty
and one-point fallbacks) and not the off-by-one `n`.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem card_idx_one_two : Fintype.card (Idx 1) = 2 ∧ Fintype.card (Idx 2) = 3 := by
  simp [Idx]

/-- At level one (`p = 3`) the blocks are `Mat₁(ℂ) × Mat₂(ℂ)`, of dimension `1 + 4 = 5`: not the
one-point fallback (dimension `0`), nor a wrong range of colours.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem finrank_physicalBlocks_three : Module.finrank ℂ (PhysicalBlocks 3) = 5 := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, Fin.sum_univ_succ, Idx]

/-- The physical block `τ^{1/2}` of `U_q^T(sl₂)` at `p = 3`, `s = 1`, sends `mk E` to the raising
matrix (entry `(0,1)` is `1`, entry `(1,0)` is `0`): not the zero map, not a scalar matrix.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
theorem rep_mk_E_level_one :
    rep 1 3 ⟨1, by norm_num⟩ (mk 1 3 (FreeAlgebra.ι ℂ Generator.E)) 0 1 = 1 ∧
      rep 1 3 ⟨1, by norm_num⟩ (mk 1 3 (FreeAlgebra.ι ℂ Generator.E)) 1 0 = 0 := by
  simp [rep]

end TruncatedSl2Sanity
