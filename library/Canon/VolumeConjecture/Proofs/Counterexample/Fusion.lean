import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPowerRel
import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir
import Canon.VolumeConjecture.Proofs.Counterexample.Sites

/-!
# The tensor square of a Weyl module

The tensor square of the Weyl module of highest weight `n` is the sum of the Weyl modules of
highest weights `0, 2, …, 2 n`, and the braiding acts on each of them by a scalar.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.fusion`: the matrix of the change of basis.
* `ConjectureProofs.VolumeConjecture.Cable.theta`: the eigenvalues of the braiding.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.intertwines_fusion`: it is an intertwiner.
* `ConjectureProofs.VolumeConjecture.Cable.exists_fusion_inverse`: it is invertible.
* `ConjectureProofs.VolumeConjecture.Cable.braiding_mul_fusion`: it diagonalises the braiding.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

variable {𝕜 : Type*} [Field 𝕜] (u s : 𝕜ˣ) (n : ℕ)

/-- The index set of the sum of the Weyl modules of highest weights `0, 2, …, 2 n`. -/
abbrev Summands :=
  (k : Fin (n + 1)) × Fin (2 * (k : ℕ) + 1)

/-- The weights of the sum of the Weyl modules. -/
def sumWt (a : Summands n) : ℤ :=
  weylWt (2 * (a.1 : ℕ)) a.2

/-- The action of `E` on the sum of the Weyl modules. -/
def sumOpE : Matrix (Summands n) (Summands n) 𝕜 :=
  Matrix.blockDiagonal' fun k : Fin (n + 1) => Sl2Weyl.E u (2 * (k : ℕ))

/-- The action of `F` on the sum of the Weyl modules. -/
def sumOpF : Matrix (Summands n) (Summands n) 𝕜 :=
  Matrix.blockDiagonal' fun k : Fin (n + 1) => Sl2Weyl.F u (2 * (k : ℕ))

/-- The coefficients of the highest weight vector of weight `2 (n - p)` of the tensor square,
normalised to start with `1`. -/
def hwCoeff (p a : ℕ) : 𝕜 :=
  ∏ i ∈ Finset.range a, -(((u ^ ((n : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) *
    qInt u ((n : ℤ) - p + 1 + i) / qInt u ((n : ℤ) - i))

/-- The highest weight vector of weight `2 k` of the tensor square. -/
def hwVec (k : ℕ) (α : Fin 2 → Fin (n + 1)) : 𝕜 :=
  if (α 0 : ℕ) + (α 1 : ℕ) + k = n then hwCoeff u n (n - k) (α 0) else 0

/-- The vectors `F ^ x e / [x]!` for the highest weight vector `e` of weight `2 k`. -/
def fusionCol (k x : ℕ) : (Fin 2 → Fin (n + 1)) → 𝕜 :=
  (qFactorial u x)⁻¹ • ((fAll u n 2) ^ x).mulVec (hwVec u n k)

/-- The change of basis from the sum of the Weyl modules to the tensor square. -/
def fusion : Matrix (Fin 2 → Fin (n + 1)) (Summands n) 𝕜 :=
  Matrix.of fun α a => fusionCol u n a.1 a.2 α

/-- The eigenvalue of the braiding on the summand of highest weight `2 k`. -/
def theta (k : Fin (n + 1)) : 𝕜 :=
  (-1) ^ (n - (k : ℕ)) *
    ((s ^ ((n : ℤ) ^ 2 + 2 * n - 2 * ((k : ℕ) : ℤ) ^ 2 - 2 * ((k : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜)

variable {u s n}

/-- The action of `E` on the tensor square, in coordinates. -/
theorem eAll_two_mulVec (x : (Fin 2 → Fin (n + 1)) → 𝕜) (X : ℕ → ℕ → 𝕜)
    (hX : ∀ α, x α = X (α 0) (α 1)) (α : Fin 2 → Fin (n + 1)) :
    (eAll u n 2).mulVec x α =
      qInt u ((n - (α 0 : ℕ) : ℕ) : ℤ) * X ((α 0 : ℕ) + 1) (α 1) +
        ((u ^ ((n : ℤ) - 2 * ((α 0 : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜) *
          (qInt u ((n - (α 1 : ℕ) : ℕ) : ℤ) * X (α 0) ((α 1 : ℕ) + 1)) := by
  have hs : ∀ (r : Fin 2) (y : (Fin 2 → Fin (n + 1)) → 𝕜) (Y : ℕ → 𝕜),
      (∀ z, y (Function.update α r z) = Y z) →
        (single r (Sl2Weyl.E u n)).mulVec y α =
          qInt u ((n - (α r : ℕ) : ℕ) : ℤ) * Y ((α r : ℕ) + 1) := by
    intro r y Y hy
    simp only [Matrix.mulVec, dotProduct, single_apply, ite_mul, zero_mul]
    refine (Eq.trans ?_
      (sum_agree_eq_sum_update r α fun c => Sl2Weyl.E u n (α r) (c r) * y c)).trans ?_
    · exact Finset.sum_congr rfl fun c _ => @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
    simp only [Function.update_self, hy, Sl2Weyl.E_apply, ite_mul, zero_mul]
    rw [Sl2Weyl.sum_ite_val_eq]
    by_cases h : (α r : ℕ) + 1 < n + 1
    · rw [dif_pos h]
    · rw [dif_neg h, show n - (α r : ℕ) = 0 by omega]
      simp
  rw [eAll_two, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, Sl2Weyl.K,
    single_diagonal, Matrix.mulVec_diagonal,
    hs 0 x (fun z => X z (α 1)) fun z => by simp [hX],
    hs 1 x (fun z => X (α 0) z) fun z => by simp [hX]]

/-- The highest weight vectors have their weights and are killed by `E`. -/
theorem hwVec_mem {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2)) (k : Fin (n + 1)) :
    hwVec u n k ∈ hwSpace (weight n 2) (eAll u n 2) (2 * ((k : ℕ) : ℤ)) := by
  refine ⟨fun α hα => if_neg fun hs => hα ?_, ?_⟩
  · rw [weight, Fin.sum_univ_two]
    omega
  change (eAll u n 2).mulVec (hwVec u n k) = 0
  funext α
  have hk := k.isLt
  rw [eAll_two_mulVec (hwVec u n k)
    (fun a b => if a + b + (k : ℕ) = n then hwCoeff u n (n - k) a else 0) fun _ => rfl]
  by_cases hs : (α 0 : ℕ) + (α 1 : ℕ) + 1 + (k : ℕ) = n
  · rw [if_pos (by omega), if_pos (by omega), hwCoeff, Finset.prod_range_succ, ← hwCoeff]
    have hne : qInt u ((n : ℤ) - ((α 0 : ℕ) : ℤ)) ≠ 0 := h.qInt_ne_zero (by omega)
    have e1 : ((n - (α 0 : ℕ) : ℕ) : ℤ) = (n : ℤ) - ((α 0 : ℕ) : ℤ) := by omega
    have e2 : ((n - (α 1 : ℕ) : ℕ) : ℤ) =
        (n : ℤ) - ((n - (k : ℕ) : ℕ) : ℤ) + 1 + ((α 0 : ℕ) : ℤ) := by omega
    rw [e1, e2, Pi.zero_apply]
    field_simp
    ring
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

/-- The highest weight vector of weight `2 k` has the first coordinate `1`. -/
theorem hwVec_zero (k : Fin (n + 1)) {α : Fin 2 → Fin (n + 1)} (h0 : (α 0 : ℕ) = 0)
    (h1 : (α 1 : ℕ) + (k : ℕ) = n) : hwVec u n k α = 1 := by
  rw [hwVec, if_pos (by omega), h0, hwCoeff, Finset.prod_range_zero]

/-- A highest weight vector of weight `2 k` is a multiple of the standard one. -/
theorem eq_smul_hwVec {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (k : Fin (n + 1)) {x : (Fin 2 → Fin (n + 1)) → 𝕜}
    (hx : x ∈ hwSpace (weight n 2) (eAll u n 2) (2 * ((k : ℕ) : ℤ))) :
    x = x ![0, ⟨n - k, by omega⟩] • hwVec u n k := by
  have hk := k.isLt
  set c := x ![0, ⟨n - k, by omega⟩]
  let X : ℕ → ℕ → 𝕜 := fun a b =>
    if hab : a < n + 1 ∧ b < n + 1 then x ![⟨a, hab.1⟩, ⟨b, hab.2⟩] else 0
  have hX : ∀ α, x α = X (α 0) (α 1) := fun α => by
    simp only [X, dif_pos (And.intro (α 0).isLt (α 1).isLt)]
    congr 1
    funext r
    fin_cases r <;> rfl
  have key : ∀ a b : ℕ, a + b + (k : ℕ) = n → X a b = c * hwCoeff u n (n - k) a := by
    intro a
    induction a with
    | zero =>
      intro b hb
      obtain rfl : b = n - k := by omega
      rw [hwCoeff, Finset.prod_range_zero, mul_one]
      simp only [X, dif_pos (And.intro (Nat.succ_pos n) (show n - (k : ℕ) < n + 1 by omega))]
      rfl
    | succ a ih =>
      intro b hb
      have he := congrFun (show (eAll u n 2).mulVec x = 0 from hx.2) ![⟨a, by omega⟩, ⟨b, by omega⟩]
      rw [eAll_two_mulVec x X hX] at he
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at he
      rw [ih (b + 1) (by omega)] at he
      have hne : qInt u ((n : ℤ) - (a : ℤ)) ≠ 0 := h.qInt_ne_zero (by omega)
      have e1 : ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) := by omega
      have e2 : ((n - b : ℕ) : ℤ) = (n : ℤ) - ((n - (k : ℕ) : ℕ) : ℤ) + 1 + (a : ℤ) := by omega
      rw [e1, e2] at he
      rw [hwCoeff, Finset.prod_range_succ, ← hwCoeff]
      field_simp
      linear_combination he
  funext α
  rw [Pi.smul_apply, smul_eq_mul, hwVec]
  by_cases hs : (α 0 : ℕ) + (α 1 : ℕ) + (k : ℕ) = n
  · rw [if_pos hs, hX, key _ _ hs]
  · rw [if_neg hs, mul_zero]
    refine hx.1 α fun hw => hs ?_
    rw [weight, Fin.sum_univ_two] at hw
    omega

/-- The braiding multiplies the highest weight vector of weight `2 k` by `theta k`. -/
theorem braiding_mulVec_hwVec {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (hs : s ^ 2 = u) (k : Fin (n + 1)) :
    (((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • braiding u n (0 : Fin 2) 1).mulVec (hwVec u n k) =
      theta s n k • hwVec u n k := by
  have hk := k.isLt
  have hx := hwVec_mem h k
  have hB := mulVec_mem_hwSpace h (M := braiding u n (0 : Fin 2) 1)
    (braiding_commute_eAll u n 2 rfl)
    (by rw [← kSet_univ_eq_kMat]; exact braiding_commute_kSet_univ u n 2 u (by decide)) _ _ hx
  rw [Matrix.mulVecLin_apply] at hB
  rw [Matrix.smul_mulVec, eq_smul_hwVec h k hB, smul_smul]
  congr 1
  set p : Fin (n + 1) := ⟨n - k, by omega⟩
  have hrow : ∀ α : Fin 2 → Fin (n + 1), braiding u n (0 : Fin 2) 1 ![0, p] α =
      if α = ![p, 0] then cartanFun u n p 0 else 0 := by
    intro α
    have ha : ∀ l : Fin 2, l ≠ 0 → l ≠ 1 → (![0, p] : Fin 2 → Fin (n + 1)) l = α l := by
      intro l h0 h1
      fin_cases l <;> simp at h0 h1
    rw [braiding_apply u n (by decide), if_pos ha, braidingPair, Matrix.of_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_eq_single 0]
    · rw [dcoeff, pow_zero, Nat.choose_zero_succ, pow_zero, pow_zero, qFactorial_zero,
        Sl2Weyl.EDiv_zero, Sl2Weyl.FDiv_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases hα : α = ![p, 0]
      · subst hα
        simp
      · rw [if_neg hα]
        by_cases h0 : p = α 0
        · by_cases h1 : (0 : Fin (n + 1)) = α 1
          · refine absurd ?_ hα
            funext r
            fin_cases r
            · exact h0.symm
            · exact h1.symm
          · simp [h1]
        · simp [h0]
    · intro r _ hr
      rw [Sl2Weyl.FDiv_apply, if_neg (by rw [Fin.val_zero]; omega), mul_zero, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h0
  simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [hwVec, if_pos (by simp [p]; omega)]
  simp only [Matrix.cons_val_zero, p]
  have hnum : ∏ i ∈ Finset.range (n - k), qInt u ((n : ℤ) - ((n - (k : ℕ) : ℕ) : ℤ) + 1 + i) =
      ∏ i ∈ Finset.range (n - k), qInt u ((n : ℤ) - i) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  have hden : ∏ i ∈ Finset.range (n - k), qInt u ((n : ℤ) - i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    exact h.qInt_ne_zero (by omega)
  have hsum : ∀ a : ℕ, ∏ i ∈ Finset.range a, -((u ^ ((n : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) =
      (-1) ^ a * ((u ^ ((a : ℤ) * ((n : ℤ) + 1 - a)) : 𝕜ˣ) : 𝕜) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.prod_range_succ, ih, pow_succ, mul_assoc, mul_assoc, mul_neg, neg_one_mul,
        ← Units.val_mul, ← zpow_add]
      congr 4
      push_cast
      ring
  have hg : hwCoeff u n (n - k) (n - k) =
      (-1) ^ (n - (k : ℕ)) *
        ((u ^ (((n - (k : ℕ) : ℕ) : ℤ) * ((n : ℤ) + 1 - ((n - (k : ℕ) : ℕ) : ℤ))) : 𝕜ˣ) : 𝕜) := by
    rw [hwCoeff]
    simp only [← neg_div, ← neg_mul]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hsum, hnum, mul_div_assoc,
      div_self hden, mul_one]
  rw [hg, theta, cartanFun, ← hs]
  simp only [Fin.val_zero, Nat.cast_zero]
  rw [← mul_assoc, ← Units.val_mul, mul_left_comm, ← Units.val_mul]
  congr 2
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
  congr 1
  push_cast [Nat.cast_sub (show (k : ℕ) ≤ n by omega)]
  ring

/-- The weights of the columns of the change of basis. -/
theorem fusionCol_mem {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (k : Fin (n + 1)) (x : ℕ) :
    fusionCol u n k x ∈ weightSpace 𝕜 (weight n 2) (2 * ((k : ℕ) : ℤ) - 2 * x) :=
  Submodule.smul_mem _ _ (mulVec_F_pow_mem h x (hwVec_mem h k).1)

/-- `E` on the columns of the change of basis. -/
theorem eAll_mulVec_fusionCol {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (k : Fin (n + 1)) (x : ℕ) :
    (eAll u n 2).mulVec (fusionCol u n k (x + 1)) =
      qInt u (2 * ((k : ℕ) : ℤ) - x) • fusionCol u n k x := by
  have hq := h.qFactorial_ne_zero x
  have hx : qInt u ((x : ℤ) + 1) ≠ 0 := h.qInt_ne_zero (by omega)
  rw [fusionCol, fusionCol, Matrix.mulVec_smul,
    mulVec_E_mulVec_F_pow_succ h (hwVec_mem h k) x, smul_smul, smul_smul, qFactorial_succ]
  congr 1
  field_simp

/-- `F` on the columns of the change of basis. -/
theorem fAll_mulVec_fusionCol {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (k : Fin (n + 1)) (x : ℕ) :
    (fAll u n 2).mulVec (fusionCol u n k x) =
      qInt u ((x : ℤ) + 1) • fusionCol u n k (x + 1) := by
  have hq := h.qFactorial_ne_zero x
  have hx : qInt u ((x : ℤ) + 1) ≠ 0 := h.qInt_ne_zero (by omega)
  rw [fusionCol, fusionCol, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_smul,
    qFactorial_succ]
  congr 1
  field_simp

/-- A product with the change of basis, column by column. -/
theorem mul_fusion_apply (A : Matrix (Fin 2 → Fin (n + 1)) (Fin 2 → Fin (n + 1)) 𝕜)
    (α : Fin 2 → Fin (n + 1)) (a : Summands n) :
    (A * fusion u n) α a = A.mulVec (fusionCol u n a.1 a.2) α :=
  rfl

/-- The change of basis is an intertwiner. -/
theorem intertwines_fusion {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2)) :
    Intertwines (weight n 2) (eAll u n 2) (fAll u n 2) (sumWt n) (sumOpE u n) (sumOpF u n)
      (fusion u n) where
  wt α a hα := by
    by_contra hne
    refine hα (fusionCol_mem h a.1 a.2 α ?_)
    rwa [sumWt, weylWt, Nat.cast_mul, Nat.cast_ofNat] at hne
  hE := by
    ext α ⟨k, x⟩
    rw [mul_fusion_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp only [sumOpE, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.E_apply, fusion, Matrix.of_apply,
        mul_ite, mul_zero]
      obtain ⟨x, hx⟩ := x
      cases x with
      | zero =>
        rw [fusionCol, pow_zero, Matrix.one_mulVec, Matrix.mulVec_smul,
          show (eAll u n 2).mulVec (hwVec u n k) = 0 from (hwVec_mem h k).2]
        simp
      | succ x =>
        rw [eAll_mulVec_fusionCol h k x, Pi.smul_apply, smul_eq_mul,
          Finset.sum_eq_single (⟨x, by omega⟩ : Fin (2 * (k : ℕ) + 1))]
        · rw [if_pos rfl, mul_comm]
          congr 2
          push_cast [Nat.cast_sub (show x ≤ 2 * (k : ℕ) by omega)]
          ring
        · intro y _ hy
          rw [if_neg fun he => hy (Fin.ext (by simpa using he))]
        · exact fun hy => absurd (Finset.mem_univ _) hy
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun y _ => by
        rw [sumOpE, Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]
    · exact fun hk' => absurd (Finset.mem_univ _) hk'
  hF := by
    ext α ⟨k, x⟩
    rw [mul_fusion_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp only [sumOpF, Matrix.blockDiagonal'_apply_eq, Sl2Weyl.F_apply, fusion, Matrix.of_apply,
        mul_ite, mul_zero]
      rw [fAll_mulVec_fusionCol h k x, Pi.smul_apply, smul_eq_mul]
      by_cases hx : (x : ℕ) < 2 * (k : ℕ)
      · rw [Finset.sum_eq_single (⟨x + 1, by omega⟩ : Fin (2 * (k : ℕ) + 1))]
        · rw [if_pos rfl, mul_comm]
          push_cast
          rfl
        · intro y _ hy
          rw [if_neg fun he => hy (Fin.ext (by simpa using he))]
        · exact fun hy => absurd (Finset.mem_univ _) hy
      · have h0 := (mulVec_E_pow_mul_F_pow (l := 2 * (k : ℕ)) h
          (by exact_mod_cast hwVec_mem h k)).2
        have hz : fusionCol u n k ((x : ℕ) + 1) = 0 := by
          rw [fusionCol, show (x : ℕ) + 1 = 2 * (k : ℕ) + 1 by omega, h0, smul_zero]
        rw [hz, Pi.zero_apply, mul_zero]
        exact (Finset.sum_eq_zero fun y _ => if_neg (by have := y.isLt; omega)).symm
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun y _ => by
        rw [sumOpF, Matrix.blockDiagonal'_apply_ne _ _ _ hk', mul_zero]
    · exact fun hk' => absurd (Finset.mem_univ _) hk'

/-- Powers of `E` on the columns of the change of basis. -/
theorem eAll_pow_mulVec_fusionCol {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (k : Fin (n + 1)) (x : ℕ) :
    (eAll u n 2 ^ x).mulVec (fusionCol u n k x) =
        (∏ j ∈ Finset.range x, qInt u (2 * ((k : ℕ) : ℤ) - j)) • hwVec u n k ∧
      ∀ y, y < x → (eAll u n 2 ^ x).mulVec (fusionCol u n k y) = 0 := by
  induction x with
  | zero => simp [fusionCol]
  | succ x ih =>
    constructor
    · rw [pow_succ, ← Matrix.mulVec_mulVec, eAll_mulVec_fusionCol h, Matrix.mulVec_smul, ih.1,
        smul_smul, Finset.prod_range_succ, mul_comm]
    · intro y hy
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      cases y with
      | zero =>
        rw [fusionCol, pow_zero, Matrix.one_mulVec, Matrix.mulVec_smul (eAll u n 2),
          show (eAll u n 2).mulVec (hwVec u n k) = 0 from (hwVec_mem h k).2, smul_zero,
          Matrix.mulVec_zero]
      | succ y =>
        rw [eAll_mulVec_fusionCol h, Matrix.mulVec_smul, ih.2 y (by omega), smul_zero]

/-- The tensor square has as many labellings as the sum of the Weyl modules has indices. -/
theorem card_summands : Fintype.card (Summands n) = Fintype.card (Fin 2 → Fin (n + 1)) := by
  rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * i + 1)]
  induction n + 1 with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih]; ring

/-- The change of basis is invertible. -/
theorem exists_fusion_inverse {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2)) :
    ∃ G : Matrix (Summands n) (Fin 2 → Fin (n + 1)) 𝕜, fusion u n * G = 1 ∧ G * fusion u n = 1 := by
  classical
  have hinj : Function.Injective (fusion u n).mulVec := by
    intro c c' hcc
    by_contra hne
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hne
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun a : Summands n => c a ≠ c' a) (fun a => (a.2 : ℕ)) ⟨a₀, by simpa⟩
    rw [Finset.mem_filter] at ha
    set x := (a.2 : ℕ)
    have h0 : (fusion u n).mulVec (c - c') = 0 := by rw [Matrix.mulVec_sub, hcc, sub_self]
    have h1 : ∑ b : Summands n, (c b - c' b) •
        (eAll u n 2 ^ x).mulVec (fusionCol u n b.1 b.2) = 0 := by
      have h2 := congrArg (eAll u n 2 ^ x).mulVec h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h2
      rw [← h2]
      funext α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_fusion_apply, Pi.sub_apply, mul_comm]
    have h3 := congrFun h1 ![0, ⟨n - (a.1 : ℕ), by omega⟩]
    rw [Finset.sum_apply, Finset.sum_eq_single a] at h3
    · rw [Pi.smul_apply, (eAll_pow_mulVec_fusionCol h a.1 x).1, Pi.smul_apply,
        hwVec_zero a.1 rfl (by simp; omega), smul_eq_mul, smul_eq_mul, mul_one, Pi.zero_apply,
        mul_eq_zero, sub_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact ha.2 h3
      · rw [Finset.prod_eq_zero_iff] at h3
        obtain ⟨j, hj, hz⟩ := h3
        have := a.2.isLt
        rw [Finset.mem_range] at hj
        exact h.qInt_ne_zero (by omega) hz
    · intro b _ hb
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hcb : c b = c' b
      · rw [hcb, sub_self, zero_mul]
      have hle : (b.2 : ℕ) ≤ x := hmax b (by simpa using hcb)
      rcases hle.lt_or_eq with hlt | heq
      · rw [(eAll_pow_mulVec_fusionCol h b.1 x).2 _ hlt, Pi.zero_apply, mul_zero]
      · rw [heq, (eAll_pow_mulVec_fusionCol h b.1 x).1, Pi.smul_apply, hwVec, if_neg, smul_zero,
          mul_zero]
        intro hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero] at hs
        have hk : b.1 = a.1 := Fin.ext (by have := a.1.isLt; omega)
        refine hb ?_
        obtain ⟨b₁, b₂⟩ := b
        obtain ⟨a₁, a₂⟩ := a
        obtain rfl : b₁ = a₁ := hk
        exact congrArg _ (Fin.ext heq)
    · exact fun hm => absurd (Finset.mem_univ _) hm
  let e := Fintype.equivOfCardEq (card_summands (n := n))
  have hsq : Function.Injective ((fusion u n).submatrix id e.symm).mulVec := by
    intro c c' hcc
    rw [show ((fusion u n).submatrix id e.symm).mulVec c = (fusion u n).mulVec (c ∘ e) from ?_,
      show ((fusion u n).submatrix id e.symm).mulVec c' = (fusion u n).mulVec (c' ∘ e) from ?_]
      at hcc
    · funext α
      simpa using congrFun (hinj hcc) (e.symm α)
    all_goals
      funext α
      exact Fintype.sum_equiv e.symm _ _ fun γ => by simp
  obtain ⟨B, hB⟩ := (Matrix.mulVec_injective_iff_isUnit.1 hsq).exists_left_inv
  refine ⟨B.submatrix e id, ?_, ?_⟩
  · have h1 : (fusion u n).submatrix id e.symm * B = 1 := mul_eq_one_comm.mp hB
    rw [← h1]
    ext α β
    exact Fintype.sum_equiv e _ _ fun γ => by simp
  · ext a b
    have := congrFun (congrFun hB (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.symm_apply_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp [e.injective.eq_iff]

/-- The braiding is diagonal in the basis of the Weyl modules. -/
theorem braiding_mul_fusion {d : 𝕜} (h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2))
    (hs : s ^ 2 = u) :
    (((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • braiding u n (0 : Fin 2) 1) * fusion u n =
      fusion u n * Matrix.diagonal fun a : Summands n => theta s n a.1 := by
  have hF : Commute (((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • braiding u n (0 : Fin 2) 1)
      (fAll u n 2) := (braiding_commute_fAll u n 2 rfl).smul_left _
  ext α ⟨k, x⟩
  rw [mul_fusion_apply, Matrix.mul_diagonal, fusion, Matrix.of_apply, fusionCol,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hF.pow_right (x : ℕ)).eq, ← Matrix.mulVec_mulVec,
    braiding_mulVec_hwVec h hs, Matrix.mulVec_smul, smul_comm]
  simp [mul_comm]

end ConjectureProofs.VolumeConjecture.Cable
