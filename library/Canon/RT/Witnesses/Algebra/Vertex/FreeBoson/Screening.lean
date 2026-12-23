import Canon.Algebra.Vertex.FreeBoson.Screening
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.OfAssociative

open Complex MvPolynomial

noncomputable section

namespace RT.Witnesses.Algebra.Vertex.FreeBoson.Screening

open MultiBoson

theorem κ₂_apply (x y : ℂ) : κ₂ x y = 2 * (x * y) := by
  simp only [κ₂, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]

/-- The operator `c • x_i + d • ∂/∂x_i` on `ℂ[x_1, x_2, …]`. -/
def polyOp (i : ℕ) (c d : ℂ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  c • LinearMap.mulLeft ℂ (X i) + d • ((pderiv i : Derivation ℂ _ _) : _ →ₗ[ℂ] MvPolynomial ℕ ℂ)

theorem polyOp_apply (i : ℕ) (c d : ℂ) (f : MvPolynomial ℕ ℂ) :
    polyOp i c d f = C c * (X i * f) + C d * pderiv i f := by
  simp only [polyOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, smul_eq_C_mul]

theorem pderiv_X_eq (k l : ℕ) :
    pderiv k (X l : MvPolynomial ℕ ℂ) = C (if k = l then 1 else 0) := by
  by_cases h : k = l
  · subst h; rw [pderiv_X_self, if_pos rfl, C_1]
  · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), C_0]

theorem lie_polyOp (i j : ℕ) (c d c' d' : ℂ) :
    ⁅polyOp i c d, polyOp j c' d'⁆ = if i = j then (d * c' - c * d') • 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  have hcomm : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
    have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation ℂ (MvPolynomial ℕ ℂ) _) :=
      MvPolynomial.derivation_ext fun k => by
        rw [Derivation.commutator_apply, pderiv_X_eq, pderiv_X_eq, pderiv_C, pderiv_C, sub_zero]
        rfl
    have := congrArg (fun D : Derivation ℂ (MvPolynomial ℕ ℂ) _ => D f) h
    simp only [Derivation.commutator_apply] at this
    exact sub_eq_zero.mp this
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    polyOp_apply, polyOp_apply, polyOp_apply, polyOp_apply]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_eq, hcomm, pderiv_C,
    mul_zero, add_zero]
  by_cases h : i = j
  · subst h
    simp only [if_true, map_one, mul_one]
    show _ = (d * c' - c * d') • f
    rw [smul_eq_C_mul, map_sub, map_mul, map_mul]
    ring
  · simp only [if_neg h, if_neg (Ne.symm h), map_zero, LinearMap.zero_apply]
    ring

/-- The uncharged rank-one modes: `b_{-n} = x_n`, `b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = 0`. -/
def bMode₀ (n : ℤ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  polyOp (n.natAbs - 1) (if n < 0 then 1 else 0) (if 0 < n then -2 * n else 0)

theorem lie_bMode₀ (n m : ℤ) :
    ⁅bMode₀ n, bMode₀ m⁆ = if n + m = 0 then (-2 * n : ℂ) • 1 else 0 := by
  rw [bMode₀, bMode₀, lie_polyOp]
  by_cases h : n.natAbs - 1 = m.natAbs - 1
  · rw [if_pos h]
    by_cases hs : n + m = 0
    · rw [if_pos hs, show (m : ℂ) = -n by rw [show m = -n by omega]; push_cast; ring]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [if_neg (by omega), if_pos hn, if_neg (by omega), if_pos (by omega)]; congr 1; ring
      · simp only [lt_self_iff_false, if_false, zero_mul, sub_self, zero_smul, Int.cast_zero,
          mul_zero]
      · rw [if_pos hn, if_pos (show m < 0 by omega), if_neg (show ¬n < 0 by omega),
          if_neg (show ¬0 < m by omega)]
        congr 1
        ring
    · rw [if_neg hs]
      rcases lt_trichotomy n 0 with hn | hn | hn <;> rcases lt_trichotomy m 0 with hm | hm | hm <;>
        first | (exfalso; omega) |
          (subst hn; simp only [lt_self_iff_false, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self,
            neg_mul, mul_neg, zero_mul, neg_zero, sub_self, zero_smul]) |
          (subst hm; simp only [neg_mul, lt_self_iff_false, ↓reduceIte, mul_zero, sub_self,
            zero_smul]) |
          (rw [if_neg (by omega), if_pos hm, if_pos hn, if_neg (by omega)];
            simp only [mul_one, mul_zero, sub_self, zero_smul]) |
          (rw [if_pos hn, if_neg (by omega), if_neg (by omega), if_pos hm];
            simp only [neg_mul, mul_zero, mul_neg, zero_mul, neg_zero, sub_self, zero_smul])
  · rw [if_neg h, if_neg (by omega)]

/-- The degree `D = ∑_n n x_n ∂/∂x_n` on `ℂ[x_1, x_2, …]`. -/
def eulerDer : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  mkDerivation ℂ fun k => ((k : ℂ) + 1) • X k

theorem lie_eulerDer_polyOp (i : ℕ) (c d : ℂ) :
    ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), polyOp i c d⁆ =
      polyOp i (c * ((i : ℂ) + 1)) (-(d * ((i : ℂ) + 1))) := by
  have hd : ⁅eulerDer, pderiv i⁆ = (-((i : ℂ) + 1)) • (pderiv i : Derivation ℂ _ _) :=
    MvPolynomial.derivation_ext fun j => by
      rw [Derivation.commutator_apply, eulerDer, mkDerivation_X, pderiv_X_eq, Derivation.smul_apply,
        Derivation.map_smul, pderiv_X_eq, MvPolynomial.derivation_C]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, C_1, smul_eq_C_mul, smul_eq_C_mul, mul_one, mul_one, zero_sub,
          map_neg]
      · rw [if_neg h, C_0, smul_zero, smul_zero, sub_zero]
  have hP : ∀ f, eulerDer (pderiv i f) = pderiv i (eulerDer f) + (-((i : ℂ) + 1)) • pderiv i f :=
    fun f => by
      have := congrArg (fun D : Derivation ℂ (MvPolynomial ℕ ℂ) _ => D f) hd
      simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
      exact sub_eq_iff_eq_add'.mp this
  have hC : ∀ (a : ℂ) (g : MvPolynomial ℕ ℂ), eulerDer (C a * g) = C a * eulerDer g := fun a g => by
    rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]
  have hX : ∀ f, eulerDer (X i * f) = X i * eulerDer f + ((i : ℂ) + 1) • (X i * f) := fun f => by
    rw [Derivation.leibniz, eulerDer, mkDerivation_X, smul_eq_mul, smul_eq_mul, smul_eq_C_mul,
      smul_eq_C_mul]
    ring
  refine LinearMap.ext fun f => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    Derivation.coeFn_coe, polyOp_apply, polyOp_apply, polyOp_apply, map_add,
    hC, hC, hX, hP]
  simp only [smul_eq_C_mul, map_mul, map_neg]
  ring

theorem lie_eulerDer_bMode₀ (n : ℤ) :
    ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), bMode₀ n⁆ = -(n : ℂ) • bMode₀ n := by
  rw [bMode₀, lie_eulerDer_polyOp, polyOp, polyOp, smul_add, smul_smul, smul_smul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h : (((n.natAbs - 1 : ℕ) : ℂ) + 1) = -n := by
      have : ((n.natAbs - 1 : ℕ) : ℤ) + 1 = -n := by omega
      exact_mod_cast this
    rw [h, if_pos hn, if_neg (by omega)]; simp only [one_mul, mul_one, zero_mul, mul_zero, neg_zero]
  · simp only [lt_self_iff_false, if_false, zero_mul, neg_zero, mul_zero, Int.cast_zero]
  · have h : (((n.natAbs - 1 : ℕ) : ℂ) + 1) = n := by
      have : ((n.natAbs - 1 : ℕ) : ℤ) + 1 = n := by omega
      exact_mod_cast this
    rw [h, if_neg (by omega), if_pos hn, zero_mul, mul_zero,
      show -(-2 * (n : ℂ) * n) = -n * (-2 * n) by ring]

/-- The rank-one modes of `π_a`: those of `bMode₀`, with `b_0 = -2a`. -/
def bMode (a : ℂ) (n : ℤ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  bMode₀ n + (if n = 0 then -2 * a else 0) • 1

theorem lie_scalar_right (A : Module.End ℂ (MvPolynomial ℕ ℂ)) (c : ℂ) :
    ⁅A, c • (1 : Module.End ℂ (MvPolynomial ℕ ℂ))⁆ = 0 := by
  rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]

theorem lie_bMode (a b : ℂ) (n m : ℤ) :
    ⁅bMode a n, bMode b m⁆ = if n + m = 0 then (-2 * n : ℂ) • 1 else 0 := by
  rw [← lie_bMode₀, bMode, bMode, Ring.lie_def, Ring.lie_def]
  generalize (if n = 0 then -2 * a else 0) = s
  generalize (if m = 0 then -2 * b else 0) = t
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    smul_add, mul_comm s t]
  abel

theorem lie_eulerDer_bMode (a : ℂ) (n : ℤ) :
    ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), bMode a n⁆ = -(n : ℂ) • bMode a n := by
  have h : ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), bMode a n⁆ =
      ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), bMode₀ n⁆ := by
    rw [bMode, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  rw [h, lie_eulerDer_bMode₀, bMode, smul_add]
  split_ifs with h
  · subst h; simp
  · rw [zero_smul, smul_zero, add_zero]

theorem bMode_neg (a : ℂ) (i : ℕ) (f : MvPolynomial ℕ ℂ) :
    bMode a (-(i + 1 : ℕ)) f = X i * f := by
  rw [bMode, LinearMap.add_apply, bMode₀, polyOp_apply, if_pos (by omega), if_neg (by omega),
    if_neg (by omega), show (-((i + 1 : ℕ) : ℤ)).natAbs - 1 = i by omega, C_1, C_0, one_mul,
    zero_mul, add_zero, zero_smul, LinearMap.zero_apply, add_zero]

theorem bMode_pos (a : ℂ) (i : ℕ) (f : MvPolynomial ℕ ℂ) :
    bMode a (i + 1 : ℕ) f = C (-2 * ((i : ℂ) + 1)) * pderiv i f := by
  rw [bMode, LinearMap.add_apply, bMode₀, polyOp_apply, if_neg (by omega), if_pos (by omega),
    if_neg (by omega), show ((i + 1 : ℕ) : ℤ).natAbs - 1 = i by omega, C_0, zero_mul, zero_add,
    zero_smul, LinearMap.zero_apply, add_zero]
  push_cast; ring_nf

theorem bMode_zero (a : ℂ) (f : MvPolynomial ℕ ℂ) : bMode a 0 f = C (-2 * a) * f := by
  rw [bMode, LinearMap.add_apply, bMode₀, polyOp_apply]
  simp [smul_eq_C_mul]

/-- The rank-one Fock module `π_a` over `(ℂ, κ₂)`: `ℂ[x_1, x_2, …]` with `b_n(x) = x b_n`,
`b_{-n} = x_n`, `b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = -2a`, `|0⟩ = 1`, `D = ∑ n x_n ∂/∂x_n`. -/
def fockModule (a : ℂ) : FockModule (MvPolynomial ℕ ℂ) κ₂ where
  mode n := LinearMap.smulRight LinearMap.id (bMode a n)
  charge := (-2 * a) • LinearMap.id
  vacuum := 1
  degree := eulerDer
  vacuum_ne_zero := one_ne_zero
  lie_mode n m x y := by
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, ← smul_sub,
      ← Ring.lie_def, lie_bMode, κ₂_apply]
    split_ifs
    · rw [smul_smul]
      congr 1
      ring
    · rw [smul_zero]
  mode_zero x := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, bMode_zero,
      Module.End.one_apply, LinearMap.id_apply, smul_eq_mul, smul_eq_C_mul, map_mul]
    ring
  mode_vacuum n hn x := by
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i + 1 : ℕ) := ⟨n.toNat - 1, by omega⟩
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, bMode_pos,
      pderiv_one, mul_zero, smul_zero]
  span_vacuum p h0 hcl := by
    refine eq_top_iff.mpr fun f _ => ?_
    induction f using MvPolynomial.induction_on with
    | C a => rw [← mul_one (C a), ← smul_eq_C_mul]; exact p.smul_mem a h0
    | add f g hf hg => exact p.add_mem (hf trivial) (hg trivial)
    | mul_X f k hf =>
      have := hcl (-(k + 1 : ℕ)) 1 f (hf trivial)
      simp only [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, bMode_neg] at this
      rwa [mul_comm]
  lie_degree_mode n x := by
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def,
      lie_eulerDer_bMode, smul_comm]
  degree_vacuum := Derivation.map_one_eq_zero _

theorem fockModule_mode_apply (a x : ℂ) (n : ℤ) (f : MvPolynomial ℕ ℂ) :
    (fockModule a).mode n x f = x • bMode a n f := rfl

section Creation

variable (l : ℂ)

/-- The coefficient `H_N` of `zᴺ` in `exp(l ∑_{n ≥ 1} x_n zⁿ/n)`, by `N H_N = ∑ l x_m H_{N-m}`. -/
def H : ℕ → MvPolynomial ℕ ℂ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ i : Fin (k + 1), C l * X (i : ℕ) * H (k - i)

theorem H_zero : H l 0 = 1 := by rw [H]

theorem smul_H (M : ℕ) :
    (M : ℂ) • H l M = ∑ m ∈ Finset.range M, C l * X m * H l (M - 1 - m) := by
  cases M with
  | zero => simp
  | succ k =>
    rw [H, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k), one_smul,
      Fin.sum_univ_eq_sum_range (fun i => C l * X i * H l (k - i))]
    rfl

theorem pderiv_H (i : ℕ) : ∀ N : ℕ, pderiv i (H l N) =
    if i + 1 ≤ N then C (l / ((i : ℂ) + 1)) * H l (N - (i + 1)) else 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  cases N with
  | zero => rw [H_zero, pderiv_one, if_neg (by omega)]
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    refine smul_right_injective _ hk ?_
    simp only
    rw [← Derivation.map_smul, smul_H, show k + 1 - 1 = k by omega, map_sum]
    have hterm : ∀ m ∈ Finset.range (k + 1), pderiv i (C l * X m * H l (k - m)) =
        (if i = m then C l * H l (k - m) else 0) +
          (if i + 1 ≤ k - m then C l * X m * (C (l / ((i : ℂ) + 1)) * H l (k - m - (i + 1)))
            else 0) := by
      intro m hm
      rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X_eq, ih (k - m) (by omega)]
      split_ifs <;> simp only [map_one, one_mul, map_zero, zero_mul, mul_zero, add_zero, zero_add,
        mul_add, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
    by_cases hi : i + 1 ≤ k + 1
    · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hi]
      obtain ⟨M, rfl⟩ : ∃ M, k = M + i := ⟨k - i, by omega⟩
      rw [show M + i + 1 = M + (i + 1) by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (s := Finset.range (i + 1)) (fun m _ => if_neg (by omega)), add_zero,
        Finset.sum_congr rfl (fun m (hm : m ∈ Finset.range M) => if_pos (by
          rw [Finset.mem_range] at hm; omega)),
        show M + (i + 1) - (i + 1) = M by omega, show M + i - i = M by omega]
      have hs := smul_H l M
      have hsum : ∑ m ∈ Finset.range M, C l * X m * (C (l / ((i : ℂ) + 1)) *
          H l (M + i - m - (i + 1))) = C (l / ((i : ℂ) + 1)) * ((M : ℂ) • H l M) := by
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [show M + i - m - (i + 1) = M - 1 - m by omega]
        ring
      have hi1 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      have key : C (((M + (i + 1) : ℕ) : ℂ)) * C (l / ((i : ℂ) + 1)) =
          (C l + C (l / ((i : ℂ) + 1)) * C (M : ℂ) : MvPolynomial ℕ ℂ) := by
        rw [← map_mul, ← map_mul, ← map_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [hsum, smul_eq_C_mul, smul_eq_C_mul]
      linear_combination (-H l M) * key
    · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg hi, smul_zero, zero_add]
      exact Finset.sum_eq_zero fun m _ => if_neg (by omega)

theorem eulerDer_X_mul (k : ℕ) (f : MvPolynomial ℕ ℂ) :
    eulerDer (X k * f) = X k * eulerDer f + C ((k : ℂ) + 1) * (X k * f) := by
  rw [Derivation.leibniz, eulerDer, mkDerivation_X, smul_eq_mul, smul_eq_mul, smul_eq_C_mul]
  ring

theorem eulerDer_C_mul (a : ℂ) (f : MvPolynomial ℕ ℂ) : eulerDer (C a * f) = C a * eulerDer f := by
  rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]

theorem eulerDer_H : ∀ N : ℕ, eulerDer (H l N) = C (N : ℂ) * H l N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  cases N with
  | zero => rw [H_zero, Derivation.map_one_eq_zero, mul_one, Nat.cast_zero, C_0]
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    refine smul_right_injective _ hk ?_
    simp only
    rw [← Derivation.map_smul, ← mul_smul_comm, smul_H, show k + 1 - 1 = k by omega, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [mul_assoc, eulerDer_C_mul, eulerDer_X_mul, ih (k - m) (by omega)]
    have : ((k + 1 : ℕ) : ℂ) = ((k - m : ℕ) : ℂ) + ((m : ℂ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    simp only [map_add, map_one]
    ring

/-- `H_N` extended by `0` to negative `N`. -/
def Hz (N : ℤ) : MvPolynomial ℕ ℂ := if 0 ≤ N then H l N.toNat else 0

theorem Hz_neg {N : ℤ} (h : N < 0) : Hz l N = 0 := if_neg (by omega)

theorem Hz_zero : Hz l 0 = 1 := by rw [Hz, if_pos le_rfl]; exact H_zero l

theorem pderiv_Hz (i : ℕ) (N : ℤ) :
    pderiv i (Hz l N) = C (l / ((i : ℂ) + 1)) * Hz l (N - (i + 1 : ℕ)) := by
  by_cases hN : 0 ≤ N
  · rw [Hz, if_pos hN, pderiv_H]
    by_cases h : i + 1 ≤ N.toNat
    · rw [if_pos h, Hz, if_pos (by omega), show (N - (i + 1 : ℕ)).toNat = N.toNat - (i + 1) by
        omega]
    · rw [if_neg h, Hz_neg l (by omega), mul_zero]
  · rw [Hz_neg l (by omega), Hz_neg l (by omega), map_zero, mul_zero]

theorem eulerDer_Hz (N : ℤ) : eulerDer (Hz l N) = C (N : ℂ) * Hz l N := by
  by_cases hN : 0 ≤ N
  · rw [Hz, if_pos hN, eulerDer_H]
    congr 2
    exact_mod_cast Int.toNat_of_nonneg hN
  · rw [Hz_neg l (by omega), map_zero, mul_zero]

end Creation

section Annihilation

variable (l : ℂ)

/-- The substitution `x_n ↦ x_n + 2l wⁿ` (`w = z⁻¹`), which is `exp(2l ∑_n wⁿ ∂/∂x_n)`. -/
def shiftHom : MvPolynomial ℕ ℂ →ₐ[ℂ] Polynomial (MvPolynomial ℕ ℂ) :=
  aeval fun i => Polynomial.C (X i) + Polynomial.C (C (2 * l)) * Polynomial.X ^ (i + 1)

/-- The coefficient of `z⁻ʲ` in `E₊(z) f`. -/
def T (j : ℕ) (f : MvPolynomial ℕ ℂ) : MvPolynomial ℕ ℂ := (shiftHom l f).coeff j

theorem T_C (j : ℕ) (a : ℂ) : T l j (C a) = if j = 0 then C a else 0 := by
  rw [T, shiftHom, aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_C]

theorem T_zero (j : ℕ) : T l j 0 = 0 := by rw [T, map_zero, Polynomial.coeff_zero]

theorem T_add (j : ℕ) (f g : MvPolynomial ℕ ℂ) : T l j (f + g) = T l j f + T l j g := by
  rw [T, T, T, map_add, Polynomial.coeff_add]

theorem T_mul_C (j : ℕ) (f : MvPolynomial ℕ ℂ) (a : ℂ) : T l j (f * C a) = T l j f * C a := by
  rw [T, T, map_mul, shiftHom, aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.coeff_mul_C]

theorem T_mul_X (j k : ℕ) (f : MvPolynomial ℕ ℂ) : T l j (f * X k) =
    T l j f * X k + (if k + 1 ≤ j then C (2 * l) * T l (j - (k + 1)) f else 0) := by
  rw [T, T, T, map_mul]
  conv_lhs => rw [shiftHom, aeval_X, ← shiftHom]
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, mul_left_comm,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  split_ifs <;> ring

theorem T_one (j : ℕ) : T l j 1 = if j = 0 then 1 else 0 := by
  rw [T, map_one, Polynomial.coeff_one]

theorem T_eventually (f : MvPolynomial ℕ ℂ) : ∃ B : ℕ, ∀ j, B ≤ j → T l j f = 0 :=
  ⟨(shiftHom l f).natDegree + 1, fun _ hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

theorem pderiv_T (i : ℕ) (f : MvPolynomial ℕ ℂ) :
    ∀ j, pderiv i (T l j f) = T l j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro j
    rw [T_C, pderiv_C, T_zero]
    split_ifs <;> simp
  | add f g hf hg => intro j; rw [T_add, map_add, hf, hg, map_add, T_add]
  | mul_X f k hf =>
    intro j
    rw [T_mul_X, pderiv_mul, T_add, T_mul_X, pderiv_X_eq, T_mul_C, map_add, pderiv_mul,
      pderiv_X_eq, hf]
    split_ifs <;> simp only [pderiv_C_mul, hf, map_zero] <;> ring

theorem eulerDer_X (k : ℕ) : eulerDer (X k : MvPolynomial ℕ ℂ) = C ((k : ℂ) + 1) * X k := by
  rw [eulerDer, mkDerivation_X, smul_eq_C_mul]

theorem eulerDer_mul_X (f : MvPolynomial ℕ ℂ) (k : ℕ) :
    eulerDer (f * X k) = eulerDer f * X k + f * X k * C ((k : ℂ) + 1) := by
  rw [Derivation.leibniz, eulerDer_X, smul_eq_mul, smul_eq_mul]
  ring

theorem eulerDer_T (f : MvPolynomial ℕ ℂ) :
    ∀ j, eulerDer (T l j f) = T l j (eulerDer f) - C (j : ℂ) * T l j f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro j
    rw [T_C, MvPolynomial.derivation_C, T_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | add f g hf hg =>
    intro j
    rw [T_add, map_add, hf, hg, map_add, T_add]
    ring
  | mul_X f k hf =>
    intro j
    rw [T_mul_X, map_add, eulerDer_mul_X (T l j f), eulerDer_mul_X f, hf j]
    simp only [T_add, T_mul_C, T_mul_X]
    split_ifs with h
    · rw [eulerDer_C_mul, hf, Nat.cast_sub h]
      simp only [map_sub, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [map_zero, add_zero]
      ring

end Annihilation

section Vertex

variable (l : ℂ)

/-- The coefficient `V_k = ∑_j H_{k+j} · (coefficient of z⁻ʲ in E₊(z))` of `:e^{lφ(z)}:`. -/
def Vk (k : ℤ) : MvPolynomial ℕ ℂ →ₗ[ℂ] MvPolynomial ℕ ℂ :=
  (Polynomial.lsum fun j => LinearMap.mulLeft ℂ (Hz l (k + j))) ∘ₗ (shiftHom l).toLinearMap

theorem Vk_eq (k : ℤ) (f : MvPolynomial ℕ ℂ) (B : ℕ) (hB : ∀ j, B ≤ j → T l j f = 0) :
    Vk l k f = ∑ j ∈ Finset.range B, Hz l (k + j) * T l j f := by
  rw [Vk, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply,
    Polynomial.sum_def]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · rw [Finset.mem_range]
    by_contra h
    exact Polynomial.mem_support_iff.mp hj (hB j (by omega))
  · rw [Polynomial.notMem_support_iff.mp hj, map_zero]

theorem Vk_one (k : ℤ) : Vk l k 1 = Hz l k := by
  rw [Vk_eq l k 1 1 (fun j hj => by rw [T_one, if_neg (by omega)]), Finset.sum_range_one, T_one,
    if_pos rfl, mul_one, Nat.cast_zero, add_zero]

theorem Vk_mul_X (k : ℤ) (i : ℕ) (f : MvPolynomial ℕ ℂ) :
    Vk l k (f * X i) = Vk l k f * X i + C (2 * l) * Vk l (k + (i + 1 : ℕ)) f := by
  obtain ⟨B, hB⟩ := T_eventually l f
  have hB' : ∀ j, (i + 1) + B ≤ j → T l j (f * X i) = 0 := by
    intro j hj
    rw [T_mul_X, hB j (by omega), if_pos (by omega), hB _ (by omega)]
    simp
  rw [Vk_eq l k (f * X i) ((i + 1) + B) hB',
    Vk_eq l k f ((i + 1) + B) (fun j hj => hB j (by omega)), Vk_eq l _ f B hB]
  simp only [T_mul_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => by
    rw [Finset.mem_range] at hj; rw [if_neg (by omega), mul_zero]), zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (by omega), show i + 1 + j - (i + 1) = j by omega]
  push_cast
  rw [show k + ((i : ℤ) + 1 + j) = k + ((i : ℤ) + 1) + j by ring]
  ring

theorem Vk_pderiv (k : ℤ) (i : ℕ) (f : MvPolynomial ℕ ℂ) :
    pderiv i (Vk l k f) - Vk l k (pderiv i f) =
      (l / ((i : ℂ) + 1)) • Vk l (k - (i + 1 : ℕ)) f := by
  obtain ⟨B, hB⟩ := T_eventually l f
  rw [Vk_eq l k f B hB, Vk_eq l k (pderiv i f) B (fun j hj => by rw [← pderiv_T, hB j hj,
    map_zero]), Vk_eq l _ f B hB, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_mul, pderiv_Hz, pderiv_T, smul_eq_C_mul,
    show k + (j : ℤ) - ((i + 1 : ℕ) : ℤ) = k - ((i + 1 : ℕ) : ℤ) + j by ring]
  ring

theorem Vk_eulerDer (k : ℤ) (f : MvPolynomial ℕ ℂ) :
    eulerDer (Vk l k f) - Vk l k (eulerDer f) = (k : ℂ) • Vk l k f := by
  obtain ⟨B, hB⟩ := T_eventually l f
  have hE : ∀ j, B ≤ j → T l j (eulerDer f) = 0 := fun j hj => by
    have := eulerDer_T l f j
    rw [hB j hj, map_zero, mul_zero, sub_zero] at this
    exact this.symm
  rw [Vk_eq l k f B hB, Vk_eq l k (eulerDer f) B hE, map_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, eulerDer_Hz, eulerDer_T, smul_eq_mul, smul_eq_mul, smul_eq_C_mul]
  push_cast
  simp only [map_add, map_natCast, map_intCast]
  ring

theorem Vk_support (f : MvPolynomial ℕ ℂ) : (Function.support fun k => Vk l k f).IsPWO := by
  obtain ⟨B, hB⟩ := T_eventually l f
  refine (BddBelow.isWF ⟨-(B : ℤ), fun k hk => ?_⟩).isPWO
  by_contra h
  apply Function.mem_support.mp hk
  rw [Vk_eq l k f B hB]
  exact Finset.sum_eq_zero fun j hj => by
    rw [Finset.mem_range] at hj
    rw [Hz_neg l (by omega), zero_mul]

theorem bMode_Vk (k n : ℤ) (f : MvPolynomial ℕ ℂ) :
    bMode l n (Vk l k f) - Vk l k (bMode 0 n f) = (-2 * l) • Vk l (k - n) f := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i + 1 : ℕ) := ⟨(-n).toNat - 1, by omega⟩
    rw [bMode_neg, bMode_neg, mul_comm (X i) f, Vk_mul_X, sub_neg_eq_add, smul_eq_C_mul]
    simp only [map_mul, map_neg, map_ofNat]
    ring
  · rw [bMode_zero, bMode_zero, mul_zero, C_0, zero_mul, map_zero, sub_zero, sub_zero,
      smul_eq_C_mul]
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i + 1 : ℕ) := ⟨n.toNat - 1, by omega⟩
    rw [bMode_pos, bMode_pos, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, ← smul_sub,
      Vk_pderiv, smul_smul]
    congr 1
    have hi1 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp

/-- The normally ordered exponential `:e^{lφ(z)}: : π_0 → π_l((z))` of the rank-one boson,
`V(z) = exp(l ∑_{n ≥ 1} x_n zⁿ/n) exp(2l ∑_{n ≥ 1} z⁻ⁿ ∂/∂x_n)`, for every `l ∈ ℂ`. -/
def expVertex : ExpVertexOperator κ₂ (fockModule 0) (fockModule l) l where
  field := HVertexOperator.of_coeff (fun k => Vk l k) (Vk_support l)
  source_charge := by simp [fockModule]
  lie_mode n k x := by
    rw [HVertexOperator.coeff_of_coeff]
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      fockModule_mode_apply, map_smul, κ₂_apply]
    rw [← smul_sub, bMode_Vk, smul_smul]
    congr 1
    ring
  coeff_vacuum_neg k hk := by
    rw [HVertexOperator.coeff_of_coeff]
    exact (Vk_one l k).trans (Hz_neg l hk)
  coeff_zero_vacuum := by
    rw [HVertexOperator.coeff_of_coeff]
    exact (Vk_one l 0).trans (Hz_zero l)
  lie_degree k := by
    rw [HVertexOperator.coeff_of_coeff]
    exact LinearMap.ext fun f => Vk_eulerDer l k f

end Vertex

/-- The vacuum Fock module `π_0` of the rank-one free boson: `ℂ[x_1, x_2, …]`, `|0⟩ = 1`,
`b_{-n} = x_n`, `b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = 0`, `D = ∑ n x_n ∂/∂x_n`.
See more: Frenkel, Lectures on the Langlands program and CFT, §8.6, formulas (8.23)-(8.24). -/
def fockVacuum : FockModule (MvPolynomial ℕ ℂ) κ₂ := fockModule 0

/-- The magnetic screening current `V_{-1/ν}(z) = :e^{-(i/ν)φ(z)}: : π_0 → π_{-i}((z))` at
`ν = 1`, `V(z) = exp(-i ∑ x_n zⁿ/n) exp(-2i ∑ z⁻ⁿ ∂/∂x_n)`; its residue is the screening
operator `∫ V_{-1}(z) dz`. The `0` is the source charge, which `source_charge` forces; the
source is the full polynomial Fock space `ℂ[x_1, x_2, …]` and the target has charge `-i ≠ 0`.
See more: Frenkel, Lectures on the Langlands program and CFT, §8.5, formula (8.19).
Catalogue: rt-con-screening-operator-3. -/
def scrV : ExpVertexOperator κ₂ (fockModule 0) (fockModule (-I)) (-I) :=
  expVertex (-I)

/-- The family `μ ↦ π_{iμ}` of rank-one Fock modules, `b_0 = -2iμ` on the `μ`-th, each on
`ℂ[x_1, x_2, …]`: the chiral Fock modules of the compactified boson.
See more: Frenkel, Lectures on the Langlands program and CFT, §8.6, unnumbered. -/
def fockFamily : CompactifiedBoson.FockFamily (fun _ : ℂ => MvPolynomial ℕ ℂ) where
  fock μ := fockModule (I * μ)
  charge_fock μ := by
    simp only [fockModule, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
    ring

end RT.Witnesses.Algebra.Vertex.FreeBoson.Screening

