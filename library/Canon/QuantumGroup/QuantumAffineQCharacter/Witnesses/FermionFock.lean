/-
A module over quantum affine `sl(2)` at `q² = -1` on an exterior algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Fermions for quantum affine `sl(2)` at `q² = -1`

For `q² = -1` the modes of `x^+` anticommute among themselves, as do those of `x^-`, and the `h_r`
are central.  The exterior algebra on vectors `e_l`, `l : ℤ`, becomes a module: `k` is the parity,
`x^-_l` the exterior product with `e_l` and `x^+_r` a contraction.  All `h_r` with `r > 0` act by
zero and `h_{-1}` does not, so that the series `φ^+` and `φ^-` at the vacuum are unrelated.
-/

open CliffordAlgebra

namespace QuantumGroup.QuantumAffine.FermionFock

/-- The exterior algebra on the vectors `e_l`, `l : ℤ`. -/
abbrev Space : Type := CliffordAlgebra (0 : QuadraticForm ℂ (ℤ →₀ ℂ))

/-- The parity. -/
noncomputable def parity : Module.End ℂ Space := involute.toLinearMap

/-- The exterior product with `e_l`. -/
noncomputable def wedge (l : ℤ) : Module.End ℂ Space :=
  LinearMap.mulLeft ℂ (ι 0 (Finsupp.single l 1))

/-- The parity is an involution. -/
theorem parity_mul_parity : parity * parity = 1 :=
  LinearMap.ext involute_involute

/-- The parity anticommutes with exterior products. -/
theorem parity_mul_wedge (l : ℤ) : parity * wedge l = -(wedge l * parity) :=
  LinearMap.ext fun x => by simp [parity, wedge]

/-- The parity anticommutes with contractions. -/
theorem parity_mul_contract (d : Module.Dual ℂ (ℤ →₀ ℂ)) :
    parity * contractLeft d = -(contractLeft d * parity) :=
  LinearMap.ext fun x => by
    change involute (contractLeft d x) = -contractLeft d (involute x)
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => simp [contractLeft_algebraMap]
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
    | ι_mul x m hx => simp [contractLeft_ι_mul, hx]

/-- Exterior products anticommute. -/
theorem wedge_mul_wedge (l m : ℤ) : wedge l * wedge m = -(wedge m * wedge l) :=
  LinearMap.ext fun x => by
    have := ι_mul_ι_add_swap_of_isOrtho (Q := (0 : QuadraticForm ℂ (ℤ →₀ ℂ)))
      (a := Finsupp.single l 1) (b := Finsupp.single m 1) (by simp [QuadraticMap.IsOrtho])
    rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero]
    simp [wedge, ← mul_assoc, ← add_mul, this]

/-- The commutator of a contraction with the parity times an exterior product. -/
theorem contract_mul_parity_mul_wedge (d : Module.Dual ℂ (ℤ →₀ ℂ)) (l : ℤ) :
    contractLeft d * (parity * wedge l) - parity * wedge l * contractLeft d =
      -d (Finsupp.single l 1) • parity :=
  LinearMap.ext fun x => by
    have h := LinearMap.congr_fun (parity_mul_contract d) (wedge l x)
    change parity (contractLeft d (wedge l x)) = -contractLeft d (parity (wedge l x)) at h
    change contractLeft d (parity (wedge l x)) - parity (wedge l (contractLeft d x)) = _
    rw [← neg_eq_iff_eq_neg.2 h]
    simp [wedge, contractLeft_ι_mul]

variable (C : CartanDatum (Fin 1)) (q : ℂˣ)

/-- The difference `q_0 - q_0⁻¹`. -/
noncomputable def diff : ℂ := (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)

/-- The coefficients of the exponential series, from the index `1` on. -/
noncomputable def pairing (n : ℤ) : ℂ :=
  if n < 0 then expCoeff (fun m => if m = 1 then 1 else 0) (-n).toNat else 0

/-- The functional of the contraction `x^+_r`. -/
noncomputable def functional (r : ℤ) : Module.Dual ℂ (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun l => (diff C q)⁻¹ * pairing (r + l)

/-- The values on the generators. -/
noncomputable def gen : Gen (Fin 1) → Module.End ℂ Space
  | .inl (s, _, r) => if s = 1 then contractLeft (functional C q r) else parity * wedge r
  | .inr (.inl (_, r)) => if (r : ℤ) = -1 then (-(diff C q)⁻¹) • 1 else 0
  | .inr (.inr (.inl _)) => parity
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem lift_gen_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ (gen C q) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [gen]

variable {C q}

/-- The coefficients see only the terms of positive index. -/
theorem expCoeff_congr {A : Type*} [Ring A] [Algebra ℂ A] {a b : ℕ → A}
    (h : ∀ m, m ≠ 0 → a m = b m) (n : ℕ) : expCoeff a n = expCoeff b n := by
  have : (fun m => if m = 0 then 0 else a m) = fun m => if m = 0 then 0 else b m :=
    funext fun m => by split_ifs with hm <;> simp [h m, *]
  unfold expCoeff
  rw [this]

/-- The exponential of zero is `1`. -/
theorem expCoeff_const_zero {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (hn : n ≠ 0) :
    expCoeff (fun _ => (0 : A)) n = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [show (PowerSeries.mk fun m => if m = 0 then (0 : A) else 0) = 0 by ext; simp]
  rcases l with _ | l <;> simp [PowerSeries.coeff_one, hn]

/-- The modes `φ^+_n` act as the parity for `n = 0` and as zero otherwise. -/
theorem lift_gen_freePhi_one (n : ℤ) :
    FreeAlgebra.lift ℂ (gen C q) (freePhi C q 1 0 n) = if n = 0 then parity else 0 := by
  rw [freePhi]
  split_ifs with h h' h'
  · simp [h', expCoeff_zero, freeK, gen]
  · rw [map_mul, map_expCoeff, expCoeff_congr (b := fun _ => 0) fun m hm => ?_,
      expCoeff_const_zero (by simp at h ⊢; omega), mul_zero]
    simp [hm, freeH, gen]
  · simp [h'] at h
  · rw [map_zero]

/-- The modes `φ^-_{-n}` act as multiples of the parity by the coefficients of the exponential
series. -/
theorem lift_gen_freePhi_neg_one (hq : diff C q ≠ 0) (n : ℤ) :
    FreeAlgebra.lift ℂ (gen C q) (freePhi C q (-1) 0 n) =
      if n = 0 then parity else pairing n • parity := by
  rw [freePhi]
  split_ifs with h h' h'
  · simp [h', expCoeff_zero, freeK, gen]
  · have hn : n < 0 := by simp at h; omega
    rw [map_mul, map_expCoeff, expCoeff_congr
      (b := fun m => Algebra.ofId ℂ (Module.End ℂ Space) (if m = 1 then 1 else 0)) fun m hm => ?_,
      ← map_expCoeff, pairing, if_pos hn]
    · simp [freeK, gen, Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def]
    · rw [dif_neg hm, map_smul, freeH, FreeAlgebra.lift_ι_apply]
      by_cases h1 : m = 1
      · subst h1
        rw [gen, if_pos (by simp), if_pos rfl, map_one, smul_smul]
        change ((((-1 : ℤˣ) : ℤ) : ℂ) * diff C q * -(diff C q)⁻¹) • (1 : Module.End ℂ Space) = 1
        rw [show (((-1 : ℤˣ) : ℤ) : ℂ) * diff C q * -(diff C q)⁻¹ = 1 by simp [hq], one_smul]
      · simp [gen, h1]
  · simp [h'] at h
  · rw [map_zero, pairing, if_neg (by simp at h; omega), zero_smul]

section Relations

variable (hq : (qPow C q 0 : ℂ) ^ 2 = -1)
include hq

/-- The difference `q_0 - q_0⁻¹` is not zero. -/
theorem diff_ne_zero : diff C q ≠ 0 := by
  intro h
  have := congrArg (· * (qPow C q 0 : ℂ)) h
  simp [diff, sub_mul, ← pow_two, hq] at this
  norm_num at this

/-- The factors `q_0^{±2}` of the relations are `-1`. -/
theorem qPow_zpow_cartan (s : ℤˣ) (i j : Fin 1) :
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) = -1 := by
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero j
  rw [C.cartan_diag]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hq
  · have h : ((qPow C q 0 ^ (2 : ℤ) : ℂˣ) : ℂ) = -1 := by simpa using hq
    rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg, Units.val_inv_eq_inv_val, h]
    norm_num

/-- The even quantum integers vanish. -/
theorem qInt_mul_cartan (r : ℤ) (i j : Fin 1) : qInt (qPow C q i) (r * C.cartan i j) = (0 : ℂ) := by
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero j
  rw [C.cartan_diag]
  have h := sub_inv_mul_qInt (qPow C q 0) (r * 2)
  have h2 : (qPow C q 0 ^ (2 : ℤ) : ℂˣ) = -1 := Units.ext (by simpa using hq)
  rw [mul_comm r 2, ← mul_neg, zpow_mul, zpow_mul, h2, zpow_neg, ← inv_zpow, inv_neg_one,
    sub_self] at h
  rw [mul_comm r 2]
  exact (mul_eq_zero.1 h).resolve_left (diff_ne_zero hq)

end Relations

/-- The modes of `x^±` anticommute. -/
theorem gen_mul_gen (s : ℤˣ) (i j : Fin 1) (r l : ℤ) :
    gen C q (.inl (s, i, r)) * gen C q (.inl (s, j, l)) =
      -(gen C q (.inl (s, j, l)) * gen C q (.inl (s, i, r))) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact LinearMap.ext fun x => contractLeft_comm _ _ x
  · have h (a b : ℤ) : parity * wedge a * (parity * wedge b) = -(wedge a * wedge b) :=
      LinearMap.ext fun x => by simp [parity, wedge]
    change parity * wedge r * (parity * wedge l) = -(parity * wedge l * (parity * wedge r))
    rw [h, h, wedge_mul_wedge]

/-- The representation. -/
noncomputable def rep (hq : (qPow C q 0 : ℂ) ^ 2 = -1) :
    QuantumAffine C q →ₐ[ℂ] Module.End ℂ Space :=
  QuantumAffine.lift (gen C q) (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, gen]
    · simp [freeC, gen]
    · simp [freeK, gen, parity_mul_parity]
    · simp [freeK, gen]
    · simp only [freeK, freeH, gen, map_mul, FreeAlgebra.lift_ι_apply]
      split_ifs <;> simp
    · rw [qPow_zpow_cartan hq, neg_one_smul, map_neg, map_mul, map_mul, freeK, freeX,
        FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact parity_mul_contract _
      · exact LinearMap.ext fun x => by simp [gen, parity, wedge]
    · rw [map_sub, map_mul, map_mul, freeH, freeH, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      have h : gen C q (.inr (.inl (i, r))) * gen C q (.inr (.inl (j, t))) -
          gen C q (.inr (.inl (j, t))) * gen C q (.inr (.inl (i, r))) = 0 := by
        simp only [gen]
        split_ifs <;> simp
      rw [h]
      split_ifs <;> simp [lift_gen_freeCPow]
    · rw [qInt_mul_cartan hq, mul_zero, zero_smul, map_zero, map_sub, map_mul, map_mul, freeH,
        FreeAlgebra.lift_ι_apply]
      simp only [gen]
      split_ifs <;> simp
    · rw [qPow_zpow_cartan hq]
      simp only [freeX, map_sub, map_smul, map_mul, FreeAlgebra.lift_ι_apply]
      rw [gen_mul_gen s i j, gen_mul_gen s i j r]
      module
    · obtain rfl := Fin.eq_zero i
      rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, lift_gen_freeCPow,
        lift_gen_freeCPow, lift_gen_freePhi_one, lift_gen_freePhi_neg_one (diff_ne_zero hq),
        one_mul, one_mul, freeX, freeX, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      change contractLeft (functional C q r) * (parity * wedge l) -
        parity * wedge l * contractLeft (functional C q r) = (diff C q)⁻¹ • _
      rw [contract_mul_parity_mul_wedge, functional, Finsupp.linearCombination_single, one_smul]
      split_ifs with h
      · simp [h, pairing]
      · module
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij)

/-- Every `φ^+_n` acts on the vacuum as on the trivial module. -/
theorem rep_phi_one (hq : (qPow C q 0 : ℂ) ^ 2 = -1) (n : ℤ) :
    rep hq (phi C q 1 0 n) 1 = if n = 0 then 1 else 0 := by
  rw [rep, phi, lift_mk, lift_gen_freePhi_one]
  split_ifs <;> simp [parity]

/-- The mode `φ^-_{-1}` fixes the vacuum. -/
theorem rep_phi_neg_one (hq : (qPow C q 0 : ℂ) ^ 2 = -1) : rep hq (phi C q (-1) 0 (-1)) 1 = 1 := by
  rw [rep, phi, lift_mk, lift_gen_freePhi_neg_one (diff_ne_zero hq), if_neg (by decide)]
  simp [pairing, expCoeff, Finset.sum_range_succ, PowerSeries.coeff_one, parity]

end QuantumGroup.QuantumAffine.FermionFock
