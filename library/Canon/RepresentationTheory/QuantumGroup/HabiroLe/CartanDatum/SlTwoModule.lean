import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.Hopf
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open scoped Matrix

namespace QuantumGroup.SlTwoModule

open DrinfeldJimbo

variable {k : Type*} [Field k]

/-- `[0]_w = 0` for the balanced integer.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_zero_eq (w : (RatFunc k)ˣ) : balancedInt w 0 = 0 := by
  simp [balancedInt]

/-- `{1} [i] = {i}`: `(w - w⁻¹) [i]_w = w^i - w^{-i}` for the balanced integer `[i]_w`, at every
unit `w` of `k(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem sub_inv_mul_balancedInt (w : (RatFunc k)ˣ) (i : ℤ) :
    ((w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k)) * balancedInt w i =
      ((w ^ i : (RatFunc k)ˣ) : RatFunc k) - ((w ^ (-i) : (RatFunc k)ˣ) : RatFunc k) := by
  have hu : (w : RatFunc k) ≠ 0 := w.ne_zero
  have key : ∀ n : ℕ, ((w : RatFunc k) - (w : RatFunc k)⁻¹) *
      ∑ j ∈ Finset.range n, (w : RatFunc k) ^ ((n : ℤ) - 1 - 2 * j) =
        (w : RatFunc k) ^ (n : ℤ) - (w : RatFunc k) ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs : ∑ j ∈ Finset.range n, (w : RatFunc k) ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * j) =
          (w : RatFunc k) * ∑ j ∈ Finset.range n, (w : RatFunc k) ^ ((n : ℤ) - 1 - 2 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← zpow_one_add₀ hu]
        congr 1
        push_cast
        ring
      have e : ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((n : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
      rw [hs, e, mul_add, mul_left_comm, ih]
      push_cast
      simp only [zpow_add₀ hu, zpow_one, neg_add, zpow_neg_one]
      ring
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, balancedInt]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rcases n with _ | n
    · simp
    · rw [Int.sign_eq_one_of_pos (by omega), Int.natAbs_natCast, Int.cast_one, one_mul]
      exact key (n + 1)
  · rcases n with _ | n
    · simp
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.natAbs_neg, Int.natAbs_natCast, neg_neg]
      linear_combination (-1 : RatFunc k) * key (n + 1)

/-- Away from `w = w⁻¹`, the balanced integer is the quotient `[i]_w = (w^i - w^{-i})/(w - w⁻¹)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_eq_div (w : (RatFunc k)ˣ)
    (hx : (w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0) (i : ℤ) :
    balancedInt w i =
      (((w ^ i : (RatFunc k)ˣ) : RatFunc k) - ((w ^ (-i) : (RatFunc k)ˣ) : RatFunc k)) /
        ((w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k)) := by
  rw [eq_div_iff hx, mul_comm, sub_inv_mul_balancedInt]

/-- `[m+1][n-1] - [m][n] = [n-m-1]` for the balanced integers at a unit `w ≠ w⁻¹`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_succ_mul_sub (w : (RatFunc k)ˣ)
    (hx : (w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0) (m n : ℤ) :
    balancedInt w (m + 1) * balancedInt w (n - 1) - balancedInt w m * balancedInt w n =
      balancedInt w (n - m - 1) := by
  have hu : (w : RatFunc k) ≠ 0 := w.ne_zero
  simp only [balancedInt_eq_div w hx, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  simp only [Units.val_inv_eq_inv_val] at hx
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hx hx) hx]
  simp only [zpow_add₀ hu, zpow_sub₀ hu, zpow_neg, zpow_one, neg_add, neg_sub]
  field_simp
  ring

/-- The weight `N - 1 - 2j` of the basis vector `e_j` of `V_N`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def weight (N : ℕ) (j : Fin N) : ℤ := (N : ℤ) - 1 - 2 * (j : ℤ)

/-- The matrix of `K_μ` on `V_N`: diagonal, `e_j ↦ w^{μ (N-1-2j)} e_j`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def kMat (w : (RatFunc k)ˣ) (N : ℕ) (m : ℤ) : Matrix (Fin N) (Fin N) (RatFunc k) :=
  Matrix.diagonal fun j => ((w ^ (m * weight N j) : (RatFunc k)ˣ) : RatFunc k)

/-- The matrix of `E` on `V_N`: `e_j ↦ [j] [N-j] e_{j-1}`, entry `(i, j)` nonzero only for
`j = i + 1`, `[n]` the balanced integer `balancedInt w n`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def eMat (w : (RatFunc k)ˣ) (N : ℕ) : Matrix (Fin N) (Fin N) (RatFunc k) :=
  Matrix.of fun i j =>
    if (j : ℕ) = i + 1 then balancedInt w (j : ℤ) * balancedInt w ((N : ℤ) - j) else 0

/-- The matrix of `F` on `V_N`: `e_j ↦ e_{j+1}`, entry `(i, j)` equal to `1` for `i = j + 1`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def fMat (N : ℕ) : Matrix (Fin N) (Fin N) (RatFunc k) :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

/-- `K_0` acts by the identity.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kMat_zero (w : (RatFunc k)ˣ) (N : ℕ) : kMat w N 0 = 1 := by
  simp [kMat]

/-- `K_m K_n = K_{m+n}` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kMat_mul_kMat (w : (RatFunc k)ˣ) (N : ℕ) (m n : ℤ) :
    kMat w N m * kMat w N n = kMat w N (m + n) := by
  simp only [kMat, Matrix.diagonal_mul_diagonal, ← Units.val_mul, ← zpow_add, add_mul]

/-- `K_m E = w^{2m} E K_m` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kMat_mul_eMat (w : (RatFunc k)ˣ) (N : ℕ) (m : ℤ) :
    kMat w N m * eMat w N =
      ((w ^ (2 * m) : (RatFunc k)ˣ) : RatFunc k) • (eMat w N * kMat w N m) := by
  ext a b
  simp only [kMat, eMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · have e : m * weight N a = 2 * m + m * weight N b := by
      simp only [weight]
      have h' : ((b : ℕ) : ℤ) = (a : ℤ) + 1 := by exact_mod_cast h
      rw [h']
      ring
    rw [e, zpow_add, Units.val_mul]
    ring
  · simp

/-- `K_m F = w^{-2m} F K_m` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kMat_mul_fMat (w : (RatFunc k)ˣ) (N : ℕ) (m : ℤ) :
    kMat w N m * fMat N =
      ((w ^ (-(2 * m)) : (RatFunc k)ˣ) : RatFunc k) • (fMat N * kMat w N m) := by
  ext a b
  simp only [kMat, fMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · have e : m * weight N a = -(2 * m) + m * weight N b := by
      simp only [weight]
      have h' : ((a : ℕ) : ℤ) = (b : ℤ) + 1 := by exact_mod_cast h
      rw [h']
      ring
    rw [e, zpow_add, Units.val_mul]
    ring
  · simp

/-- `E F` on `V_N` is diagonal: `e_a ↦ [a+1] [N-a-1] e_a`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eMat_mul_fMat (w : (RatFunc k)ˣ) (N : ℕ) :
    eMat w N * fMat N = Matrix.diagonal fun a : Fin N =>
      balancedInt w ((a : ℤ) + 1) * balancedInt w ((N : ℤ) - ((a : ℤ) + 1)) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hb : (b : ℕ) + 1 < N
  · rw [Finset.sum_eq_single_of_mem (⟨(b : ℕ) + 1, hb⟩ : Fin N) (Finset.mem_univ _)]
    · by_cases hab : a = b
      · subst hab
        simp [eMat, fMat]
      · simp only [eMat, fMat, Matrix.of_apply, hab, if_false, if_true]
        split_ifs with h
        · exact absurd (Fin.ext (by omega)) hab
        · simp
    · intro x _ hx
      have hne : ¬ ((x : ℕ) = (b : ℕ) + 1) := fun h => hx (Fin.ext h)
      simp [fMat, hne]
  · rw [Finset.sum_eq_zero]
    · split_ifs with hab
      · subst hab
        have h0 : (N : ℤ) - ((a : ℤ) + 1) = 0 := by have := a.isLt; omega
        rw [h0, balancedInt_zero_eq, mul_zero]
      · rfl
    · intro x _
      have hne : ¬ ((x : ℕ) = (b : ℕ) + 1) := by have := x.isLt; omega
      simp [fMat, hne]

/-- `F E` on `V_N` is diagonal: `e_a ↦ [a] [N-a] e_a`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem fMat_mul_eMat (w : (RatFunc k)ˣ) (N : ℕ) :
    fMat N * eMat w N = Matrix.diagonal fun a : Fin N =>
      balancedInt w (a : ℤ) * balancedInt w ((N : ℤ) - (a : ℤ)) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases ha : 0 < (a : ℕ)
  · rw [Finset.sum_eq_single_of_mem (⟨(a : ℕ) - 1, by omega⟩ : Fin N) (Finset.mem_univ _)]
    · by_cases hab : a = b
      · subst hab
        have e : (a : ℕ) = (a : ℕ) - 1 + 1 := by omega
        simp [eMat, fMat, ← e]
      · have hne : ¬ ((b : ℕ) = (a : ℕ) - 1 + 1) := fun h => hab (Fin.ext (by omega))
        simp [eMat, fMat, hne, hab]
    · intro x _ hx
      have hne : ¬ ((a : ℕ) = (x : ℕ) + 1) := fun h => hx (Fin.ext (by simp; omega))
      simp [fMat, hne]
  · rw [Finset.sum_eq_zero]
    · split_ifs with hab
      · subst hab
        have h0 : ((a : ℕ) : ℤ) = 0 := by exact_mod_cast (by omega : (a : ℕ) = 0)
        rw [h0, balancedInt_zero_eq, zero_mul]
      · rfl
    · intro x _
      have hne : ¬ ((a : ℕ) = (x : ℕ) + 1) := by omega
      simp [fMat, hne]

/-- `E F - F E = (K - K⁻¹)/(w - w⁻¹)` on `V_N`, for a unit `w ≠ w⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eMat_fMat_commutator (w : (RatFunc k)ˣ)
    (hx : (w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0) (N : ℕ) :
    eMat w N * fMat N - fMat N * eMat w N =
      ((w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k))⁻¹ •
        (kMat w N 1 - kMat w N (-1)) := by
  rw [eMat_mul_fMat, fMat_mul_eMat]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, kMat, smul_eq_mul]
  split_ifs with hab
  · have h := balancedInt_succ_mul_sub w hx (a : ℤ) ((N : ℤ) - a)
    have e1 : (N : ℤ) - (a : ℤ) - 1 = (N : ℤ) - ((a : ℤ) + 1) := by ring
    rw [e1] at h
    rw [h, show (N : ℤ) - a - a - 1 = N - 1 - 2 * a by ring, balancedInt_eq_div w hx]
    simp only [weight, one_mul, neg_mul, div_eq_inv_mul]
  · simp

/-- The parameter `v_i = v^{(i · i)/2}` of a Cartan datum on one vertex.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def param (D : CartanDatum Unit) : (RatFunc k)ˣ := ratParam k ^ ((Matrix.of D.pairing) () () / 2)

/-- The entry `i · i` of a Cartan datum is even.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gram_div_two_mul_two (D : CartanDatum Unit) : (Matrix.of D.pairing) () () / 2 * 2 = (Matrix.of D.pairing) () () := by
  obtain ⟨n, -, hn⟩ := D.exists_form_single_self ()
  simp only [CartanDatum.pairing, Matrix.of_apply, hn]
  omega

/-- `v_i - v_i⁻¹ ≠ 0` in `k(v)`: `v_i = v^d` with `d = (i · i)/2 > 0`, and `v^{2d} ≠ 1`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sub_inv_ne_zero (D : CartanDatum Unit) :
    ((param D : (RatFunc k)ˣ) : RatFunc k) - (((param D)⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := by
  obtain ⟨n, hn, hf⟩ := D.exists_form_single_self ()
  have hg : (Matrix.of D.pairing) () () / 2 = (n : ℤ) := by
    simp only [CartanDatum.pairing, Matrix.of_apply, hf]
    omega
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  simp only [param, hg, Units.val_inv_eq_inv_val, ratParam, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_mk0]
  intro h
  have h1 : (RatFunc.X : RatFunc k) ^ n * (RatFunc.X : RatFunc k) ^ n = 1 := by
    rw [sub_eq_zero] at h
    have h' := mul_inv_cancel₀ (pow_ne_zero n hX)
    rw [← h] at h'
    exact h'
  have h2 : (RatFunc.X : RatFunc k) ^ (2 * n) - 1 = 0 := by
    rw [two_mul, pow_add, h1, sub_self]
  have hp : (Polynomial.X ^ (2 * n) - Polynomial.C 1 : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  apply hp
  apply RatFunc.algebraMap_injective k
  simpa [RatFunc.algebraMap_X] using h2

/-- `v^{(μ ᵥ* (i · i)) ()} = v_i^{2 μ ()}` for a datum on one vertex.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem ratParam_vecMul_gram (D : CartanDatum Unit) (μ : Unit → ℤ) :
    ratParam k ^ (μ ᵥ* (Matrix.of D.pairing)) () = param D ^ (2 * μ ()) := by
  rw [param, ← zpow_mul]
  congr 1
  simp only [Matrix.vecMul, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  have := gram_div_two_mul_two D
  rw [show (default : Unit) = () from rfl]
  linear_combination (-(μ ())) * this

variable (k) in
/-- The `N`-dimensional representation of `U_q(sl₂)` of a Cartan datum `D` on one vertex, as
matrices over `k(v)`: `K_μ ↦ diag(v_i^{μ (N-1-2j)})`, `E ↦ (e_j ↦ [j][N-j] e_{j-1})`,
`F ↦ (e_j ↦ e_{j+1})`, `[n]` the quantum integer at `v_i = v^{(i · i)/2}`. The relations of the
presentation are checked on these matrices; the Serre relations are void on one vertex.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def matRep (D : CartanDatum Unit) (N : ℕ) :
    UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Matrix (Fin N) (Fin N) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E _ => eMat (param D) N
    | Generator.F _ => fMat N
    | Generator.K μ => kMat (param D) N (μ ())), by
      intro a b h
      induction h with
      | K_zero => simp [kMat_zero]
      | K_add μ ν => simp [kMat_mul_kMat]
      | K_E μ i =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, kMat_mul_eMat]
        rw [ratParam_vecMul_gram]
      | K_F μ i =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, kMat_mul_fMat]
        rw [zpow_neg, Subsingleton.elim i (), zpow_neg, ratParam_vecMul_gram]
      | E_F i j =>
        simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply,
          eMat_fMat_commutator _ (param_sub_inv_ne_zero D)]
        rw [Subsingleton.elim i ()]
        simp [param, Matrix.one_apply_eq, zpow_neg]
      | serre_E i j hij => exact absurd (Subsingleton.elim i j) hij
      | serre_F i j hij => exact absurd (Subsingleton.elim i j) hij⟩

/-- `E` acts by `eMat`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem matRep_E (D : CartanDatum Unit) (N : ℕ) (i : Unit) :
    matRep k D N (E i) = eMat (param D) N :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `F` acts by `fMat`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem matRep_F (D : CartanDatum Unit) (N : ℕ) (i : Unit) :
    matRep k D N (F i) = fMat N :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `K_μ` acts by `kMat` at `μ ()`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem matRep_K (D : CartanDatum Unit) (N : ℕ) (μ : Unit → ℤ) :
    matRep k D N (K μ) = kMat (param D) N (μ ()) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (k) in
/-- The `N`-dimensional representation `ρ_N : U_q(sl₂) → End(V_N)`, `V_N = k(v)^N`, of the quantum
group of a Cartan datum `D` on one vertex: `matRep` read as endomorphisms of `k(v)^N`. It is the
quantum deformation of the `N`-dimensional irreducible representation of `sl₂` that the print
uses for the colored Jones polynomial (its `V := ℂ^N`, here over `k(v)`, `v` generic).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rep (D : CartanDatum Unit) (N : ℕ) :
    UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) (Fin N → RatFunc k) :=
  (Matrix.toLinAlgEquiv' (R := RatFunc k) (n := Fin N)).toAlgHom.comp (matRep k D N)

end QuantumGroup.SlTwoModule
