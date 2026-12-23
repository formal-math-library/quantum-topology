import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.WeilKernel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Sectors

/-!
# The lattice sum in terms of the kernels

Up to a quadratic factor the kernel of `(p, q)` in the sector `j` is the factor of a fibre of the
sector data. For Euler number zero the quadratic factors cancel, translations by `r β` permute
the sectors and the sum over the sectors is periodic.

## Main results

* `Canon.SeifertSumData.weilKernel_eq_fibreFactor`
* `Canon.SeifertSumData.isPeriodicFamily_sector`
* `Canon.SeifertSumData.latticeSum_sector_eq`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

theorem cast_tracelessForm {n : ℕ} (a b : Fin n → ℤ) :
    (tracelessForm a b : ℝ) = ∑ i, (a i : ℝ) * ((b i : ℝ) - ((∑ k, b k : ℤ) : ℝ) / n) := by
  simp only [tracelessForm, mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  ring

theorem sum_weylVector (n : ℕ) : ∑ k, weylVector n k = 0 := by
  have h := Equiv.sum_comp Fin.revPerm (weylVector n)
  have e : ∀ k : Fin n, weylVector n (Fin.revPerm k) = -weylVector n k := fun k => by
    have hk := k.isLt
    simp only [weylVector, Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [e, sum_neg_distrib] at h
  linarith

theorem staircaseWeight_sub_mean (n : ℕ) (k : Fin n) :
    (staircaseWeight n k : ℝ) - ((∑ i, staircaseWeight n i : ℤ) : ℝ) / n = weylVector n k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt k.isLt)
  have e : ∀ i, (staircaseWeight n i : ℝ) = weylVector n i + ((n : ℝ) - 1) / 2 := fun i => by
    simp only [staircaseWeight, weylVector]
    push_cast
    ring
  rw [Int.cast_sum]
  simp only [e, sum_add_distrib, sum_weylVector, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem sectorVector_finFunctionFinEquiv {p : ℕ} (j : ℤ) (x : Fin m → Fin p) :
    sectorVector (m + 1) p j (finFunctionFinEquiv x) = vectorOfSum j fun i => (x i : ℤ) := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [sectorVector, vectorOfSum, Fin.snoc_last, Fin.val_last]
    rw [dif_neg (by simp)]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply])
  | cast k =>
    simp only [sectorVector, vectorOfSum, Fin.snoc_castSucc, Fin.val_castSucc]
    rw [dif_pos (by simp)]
    exact congrArg (fun u : Fin p => (u : ℤ)) (congrFun (Equiv.symm_apply_apply _ _) k)

theorem expPiI_eq_exp (q : ℚ) : expPiI q = Complex.exp ((Real.pi * (q : ℝ) : ℝ) * Complex.I) := by
  rw [expPiI_apply]
  push_cast
  ring_nf

theorem alternant_expTorus (l : Fin (m + 1) → ℤ) (u : Fin (m + 1) → ℝ) :
    alternant l (expTorus u) = ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) *
      Complex.exp ((2 * Real.pi * ∑ i, (l (σ i) : ℝ) * u i : ℝ) * Complex.I) := by
  rw [alternant_eq_sum]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  push_cast
  rw [mul_sum, sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [expTorus, Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast
  ring_nf

namespace SeifertSumData

variable {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (h : ℕ) (hs : 2 ≤ s + 2 * h)

/-- The kernel is a quadratic factor times the factor of the fibre, up to the sign of the sector. -/
theorem weilKernel_eq_fibreFactor (j : Fin (m + 1)) (i : Fin s) (hp : 0 < p i) {r : ℕ}
    (hr : 0 < r) (l : Fin (m + 1) → ℤ) :
    (-1 : ℂ) ^ (m * (j : ℕ)) * weilKernel (p i) (q i) (j : ℕ) r l =
      expPiI (-(q i * tracelessForm l l / (p i * r))) *
        (sector (m + 1) h p q hs j).fibreFactor i r l := by
  have hperm : ∀ σ : Equiv.Perm (Fin (m + 1)), ∑ x : Fin m → Fin (p i),
      weilWave (p i) (q i) r (l + (r : ℤ) • vectorOfSum (j : ℕ) fun k => (x k : ℤ))
        (staircaseWeight (m + 1) ∘ σ) =
      ∑ x : Fin m → Fin (p i),
        weilWave (p i) (q i) r (l + (r : ℤ) • (vectorOfSum (j : ℕ) (fun k => (x k : ℤ)) ∘ σ))
          (staircaseWeight (m + 1) ∘ σ) := fun σ =>
    (sum_vectorOfSum_comp_perm hp _ σ (f := fun v => weilWave (p i) (q i) r (l + (r : ℤ) • v) _)
      fun v b hb => weilWave_add_smul (q i) hp hr l _ v b hb).symm
  rw [weilKernel, sum_congr rfl fun σ _ => by rw [hperm σ], ← Equiv.sum_comp (Equiv.inv _)]
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  rw [show (sector (m + 1) h p q hs j).fibreFactor i r l = ∑ t : Fin (p i ^ m),
      ((-1 : ℂ) ^ (m * (j : ℕ)) * (Circle.exp (-(2 * Real.pi) / p i *
          ∑ k, sectorPoint (m + 1) (p i) ((j : ℕ) : ℤ) t k * weylVector (m + 1) k) : ℂ)) *
        (Circle.exp (2 * Real.pi * (-(q i : ℝ) / (2 * p i) *
          ∑ k, sectorPoint (m + 1) (p i) ((j : ℕ) : ℤ) t k ^ 2)) : ℂ) ^ r *
        alternant l (expTorus ((fun k => -(q i : ℝ) / p i *
          sectorPoint (m + 1) (p i) ((j : ℕ) : ℤ) t k) +
            (r : ℝ)⁻¹ • fun k => -weylVector (m + 1) k / p i)) from rfl]
  simp only [alternant_expTorus, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv finFunctionFinEquiv _ _ fun x => sum_congr rfl fun σ _ => ?_
  have hv := sectorVector_finFunctionFinEquiv (m := m) ((j : ℕ) : ℤ) x
  simp only [weilWave, expPiI_eq_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  set v : Fin (m + 1) → ℤ := vectorOfSum ((j : ℕ) : ℤ) fun k => (x k : ℤ)
  have hpt : sectorPoint (m + 1) (p i) ((j : ℕ) : ℤ) (finFunctionFinEquiv x) =
      fun k => (v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    funext k
    simp only [sectorPoint, hv, Int.cast_natCast]
  simp only [hpt]
  rw [mul_left_comm ((-1 : ℂ) ^ _), mul_left_comm (Complex.exp _) ((-1 : ℂ) ^ _ * _ * _)]
  rw [show ∀ a b c d : ℂ, ((-1 : ℂ) ^ (m * (j : ℕ)) * a * b) * (c * ((σ.sign : ℂ) * d)) =
    (σ.sign : ℂ) * ((-1 : ℂ) ^ (m * (j : ℕ)) * (c * a * b * d)) from fun a b c d => by ring]
  congr 2
  simp only [← Complex.exp_add]
  congr 1
  have hP : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hsv : ∑ k, v k = ((j : ℕ) : ℤ) := sum_vectorOfSum _ _
  set w := staircaseWeight (m + 1) ∘ ⇑σ⁻¹
  have hlv : (tracelessForm l (v ∘ ⇑σ⁻¹) : ℝ) =
      ∑ k, (l (σ k) : ℝ) * ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    rw [cast_tracelessForm, ← Equiv.sum_comp σ]
    simp only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.sum_comp σ.symm v, hsv,
      Equiv.symm_apply_apply]
    simp
  have hlw : (tracelessForm l w : ℝ) = ∑ k, (l (σ k) : ℝ) * weylVector (m + 1) k := by
    rw [cast_tracelessForm, ← Equiv.sum_comp σ]
    refine sum_congr rfl fun k _ => ?_
    simp only [w, Function.comp_apply, Equiv.Perm.inv_def,
      Equiv.sum_comp σ.symm (staircaseWeight (m + 1)), staircaseWeight_sub_mean,
      Equiv.symm_apply_apply]
  have hvv : (tracelessForm v v : ℝ) =
      ∑ k, ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
    have h0 : ∑ k, ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = 0 := by
      rw [sum_sub_distrib, ← Int.cast_sum, hsv, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      ring
    rw [cast_tracelessForm, hsv, Int.cast_natCast, ← sub_eq_zero, ← sum_sub_distrib]
    conv_rhs => rw [← mul_zero (((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)), ← h0, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hvw : (tracelessForm v (staircaseWeight (m + 1)) : ℝ) =
      ∑ k, ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * weylVector (m + 1) k := by
    rw [cast_tracelessForm]
    simp only [staircaseWeight_sub_mean, sub_mul, sum_sub_distrib, ← mul_sum, sum_weylVector,
      mul_zero, sub_zero]
  have e1 : tracelessForm (l + (r : ℤ) • (v ∘ ⇑σ⁻¹)) (l + (r : ℤ) • (v ∘ ⇑σ⁻¹)) =
      tracelessForm l l + 2 * r * tracelessForm l (v ∘ ⇑σ⁻¹) + r * r * tracelessForm v v := by
    simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
      tracelessForm_smul_right, tracelessForm_comm (v ∘ _) l, tracelessForm_comp_perm]
    push_cast
    ring
  have e2 : tracelessForm (l + (r : ℤ) • (v ∘ ⇑σ⁻¹)) w =
      tracelessForm l w + r * tracelessForm v (staircaseWeight (m + 1)) := by
    simp only [w, tracelessForm_add_left, tracelessForm_smul_left, tracelessForm_comp_perm,
      Int.cast_natCast]
  rw [e1, e2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_add,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_intCast, hlv, hlw, hvv, hvw]
  simp only [mul_add, sum_add_distrib]
  have s1 : ∀ (c : ℝ) (f g : Fin (m + 1) → ℝ), ∑ k, f k * (c * g k) = c * ∑ k, f k * g k :=
    fun c f g => by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
  have s2 : ∑ k, (l (σ k) : ℝ) * ((r : ℝ)⁻¹ * (-weylVector (m + 1) k / (p i : ℝ))) =
      -((r : ℝ)⁻¹ / (p i : ℝ)) * ∑ k, (l (σ k) : ℝ) * weylVector (m + 1) k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [← mul_sum]
  rw [s1 (-(q i : ℝ) / p i), s2]
  generalize ∑ k, (l (σ k) : ℝ) * ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = A
  generalize ∑ k, ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 = B
  generalize ∑ k, (l (σ k) : ℝ) * weylVector (m + 1) k = G
  generalize ∑ k, ((v k : ℝ) - ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * weylVector (m + 1) k = H
  push_cast
  have hPc : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hRc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  field_simp
  ring

end SeifertSumData

/-- The product of `(-1) ^ (β a - β b)` over `a < b` is `(-1) ^ (m ∑ β)`. -/
theorem prod_neg_one_zpow_sub (β : Fin (m + 1) → ℤ) :
    ∏ a ∈ univ.filter (fun a : Fin (m + 1) × Fin (m + 1) => a.1 < a.2),
      (-1 : ℂ) ^ (β a.1 - β a.2) = (-1) ^ ((m : ℤ) * ∑ k, β k) := by
  set f : Fin (m + 1) → ℂ := fun k => (-1) ^ β k
  have e : ∀ a b : ℤ, (-1 : ℂ) ^ (a - b) = (-1) ^ a * (-1) ^ b := fun a b => by
    rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero),
      show a + b = a - b + 2 * b by ring, zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
    norm_num
  have hswap : ∏ a ∈ univ.filter (fun a : Fin (m + 1) × Fin (m + 1) => a.1 < a.2), f a.2 =
      ∏ a ∈ univ.filter (fun a : Fin (m + 1) × Fin (m + 1) => a.2 < a.1), f a.1 :=
    prod_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [e, prod_mul_distrib]
  rw [hswap, ← prod_union (disjoint_filter.2 fun a _ h1 h2 => lt_asymm h1 h2), ← filter_or,
    prod_filter, Fintype.prod_prod_type]
  have e2 : ∀ a : Fin (m + 1), ∏ b, (if a < b ∨ b < a then f a else 1) = f a ^ m := fun a => by
    rw [← prod_filter, prod_const, show univ.filter (fun b => a < b ∨ b < a) = univ.erase a by
      ext b
      simp [lt_or_lt_iff_ne, eq_comm], card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have e3 : ∀ (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → ℤ),
      ∏ k ∈ S, (-1 : ℂ) ^ g k = (-1) ^ ∑ k ∈ S, g k := fun S g => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  simp only [e2, f, ← zpow_natCast, ← zpow_mul, e3]
  rw [mul_sum]
  exact congrArg ((-1 : ℂ) ^ ·) (sum_congr rfl fun k _ => mul_comm _ _)

/-- An integral translation multiplies the Weyl denominator by a sign. -/
theorem weylSine_add_intCast (t : Fin (m + 1) → ℝ) (β : Fin (m + 1) → ℤ) :
    weylSine (t + fun k => (β k : ℝ)) = (-1) ^ ((m : ℤ) * ∑ k, β k) * weylSine t := by
  rw [← prod_neg_one_zpow_sub, weylSine, weylSine, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [show Real.pi * ((t + fun k => (β k : ℝ)) a.1 - (t + fun k => (β k : ℝ)) a.2) =
    Real.pi * (t a.1 - t a.2) + (β a.1 - β a.2 : ℤ) * Real.pi by
      simp only [Pi.add_apply]; push_cast; ring, Real.sin_add_int_mul_pi]
  push_cast
  ring

/-- The kernel depends on the sector modulo `n`. -/
theorem weilKernel_congr {p : ℕ} (hp : 0 < p) (q : ℤ) {r : ℕ} (hr : 0 < r) {j j' : ℤ}
    (h : ((m + 1 : ℕ) : ℤ) ∣ j' - j) (l : Fin (m + 1) → ℤ) :
    weilKernel p q j' r l = weilKernel p q j r l := by
  obtain ⟨z, hz⟩ := h
  have hs : ∑ _k : Fin (m + 1), z = j' - j := by
    rw [hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show j' = j + ∑ _k : Fin (m + 1), z by linarith,
    ← weilKernel_add_smul q j hp hr l fun _ => z]
  exact weilKernel_add_const q j l ((r : ℤ) * z)

namespace SeifertSumData

variable {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (h : ℕ) (hs : 2 ≤ s + 2 * h)
  (hp : ∀ i, 0 < p i) (he : ∑ i, (q i : ℚ) / p i = 0)

include hp he in
/-- For Euler number zero the summand of a sector is the product of the kernels over a power of
the Weyl denominator, up to the sign of the sector. -/
theorem summand_sector (j : Fin (m + 1)) {r : ℕ} (hr : 0 < r) (l : Fin (m + 1) → ℤ) :
    (sector (m + 1) h p q hs j).summand r l = (-1) ^ (m * (j : ℕ) * s) *
      (∏ i, weilKernel (p i) (q i) (j : ℕ) r l) /
        weylSine ((r : ℝ)⁻¹ • fun k => (l k : ℝ)) ^ (s + 2 * h - 2) := by
  have h1 : ∏ i, expPiI (-(q i * tracelessForm l l / (p i * r))) = 1 := by
    rw [prod_expPiI, show ∑ i, -((q i : ℚ) * tracelessForm l l / (p i * r)) =
      (∑ i, (q i : ℚ) / p i) * (-(tracelessForm l l / r)) by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring, he, zero_mul, AddChar.map_zero_eq_one]
  have h2 := prod_congr rfl fun i (_ : i ∈ univ) =>
    weilKernel_eq_fibreFactor p q h hs j i (hp i) hr l
  rw [prod_mul_distrib, prod_mul_distrib, h1, one_mul, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul] at h2
  rw [h2]
  rfl

include hp he in
/-- A translation by `r β` moves a sector to that translated by the coordinate sum of `β`. -/
theorem summand_sector_add_smul {j j' : Fin (m + 1)} {r : ℕ} (hr : 0 < r)
    (l β : Fin (m + 1) → ℤ)
    (hj : ((m + 1 : ℕ) : ℤ) ∣ (j : ℤ) + ∑ k, β k - (j' : ℤ)) :
    (sector (m + 1) h p q hs j).summand r (l + (r : ℤ) • β) =
      (sector (m + 1) h p q hs j').summand r l := by
  rw [summand_sector p q h hs hp he j hr, summand_sector p q h hs hp he j' hr]
  have hK : ∀ i, weilKernel (p i) (q i) (j : ℕ) r (l + (r : ℤ) • β) =
      weilKernel (p i) (q i) (j' : ℕ) r l := fun i => by
    rw [weilKernel_add_smul (q i) _ (hp i) hr]
    exact weilKernel_congr (hp i) (q i) hr hj l
  have hW : weylSine ((r : ℝ)⁻¹ • fun k => (((l + (r : ℤ) • β) k : ℤ) : ℝ)) =
      (-1) ^ ((m : ℤ) * ∑ k, β k) * weylSine ((r : ℝ)⁻¹ • fun k => (l k : ℝ)) := by
    rw [← weylSine_add_intCast]
    congr 1
    funext k
    have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [prod_congr rfl fun i _ => hK i, hW, mul_pow, div_mul_eq_div_div]
  congr 1
  rw [mul_div_right_comm]
  congr 1
  rw [div_eq_iff (pow_ne_zero _ (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))), ← zpow_natCast,
    ← zpow_natCast _ (m * (j' : ℕ) * s), ← zpow_natCast _ (s + 2 * h - 2), ← zpow_mul,
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  obtain ⟨z, hz⟩ := hj
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ (m : ℤ) * (m + 1 : ℕ) := by
    push_cast
    exact (Int.even_mul_succ_self _).two_dvd
  have e : ((m * (j : ℕ) * s : ℕ) : ℤ) = (m * (j' : ℕ) * s : ℕ) +
      (m : ℤ) * (∑ k, β k) * ((s + 2 * h - 2 : ℕ) : ℤ) +
      2 * (c * z * s - (m : ℤ) * (∑ k, β k) * (s + h - 1)) := by
    rw [Nat.cast_sub (by omega)]
    push_cast at hc hz ⊢
    linear_combination (m : ℤ) * (s : ℤ) * hz + (z * (s : ℤ)) * hc
  rw [e, zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
  norm_num

include hp he in
/-- The family of the sectors is periodic. -/
theorem isPeriodicFamily_sector :
    IsPeriodicFamily fun j : Fin (m + 1) => sector (m + 1) h p q hs j := by
  intro r hr l β
  rw [familySummand, familySummand]
  let z : Fin (m + 1) := ⟨((∑ k, β k) % (m + 1 : ℕ)).toNat, by
    have h1 := Int.emod_nonneg (∑ k, β k) (show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (∑ k, β k) (show 0 < ((m + 1 : ℕ) : ℤ) by omega)
    omega⟩
  rw [← Equiv.sum_comp (Equiv.addRight z) fun j => (sector (m + 1) h p q hs j).summand r l]
  refine sum_congr rfl fun j _ => summand_sector_add_smul p q h hs hp he hr l β ?_
  have hz : ((z : ℕ) : ℤ) = (∑ k, β k) % ((m + 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega))
  rw [Equiv.coe_addRight, Fin.val_add, Int.natCast_mod, Nat.cast_add (j : ℕ), hz,
    Int.add_emod_emod]
  exact Int.dvd_self_sub_emod

include hp he in
/-- The sum over the sectors is, up to `n ^ (n - 1)`, the sum of sector zero over the box of
side `n r`. -/
theorem latticeSum_sector_eq {r : ℕ} (hr : 0 < r) :
    ((m + 1 : ℕ) : ℂ) ^ m * latticeSum (fun j : Fin (m + 1) => sector (m + 1) h p q hs j) r =
      ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
        (∏ i, weilKernel (p i) (q i) 0 r fun k => (l k : ℤ)) /
          weylSine ((r : ℝ)⁻¹ • fun k => ((l k : ℕ) : ℝ)) ^ (s + 2 * h - 2) := by
  have h0 : ∀ l : Fin (m + 1) → ℤ, (sector (m + 1) h p q hs 0).summand r l =
      (∏ i, weilKernel (p i) (q i) 0 r l) /
        weylSine ((r : ℝ)⁻¹ • fun k => (l k : ℝ)) ^ (s + 2 * h - 2) := fun l => by
    rw [summand_sector p q h hs hp he 0 hr]
    simp
  symm
  calc _ = ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
        (sector (m + 1) h p q hs 0).summand r fun k => ((l k : ℕ) : ℤ) :=
        sum_congr rfl fun l _ => by rw [h0]; norm_num
    _ = ∑ a : Fin (m + 1) → Fin (m + 1), ∑ b : Fin (m + 1) → Fin r,
          (sector (m + 1) h p q hs (∑ k, a k)).summand r fun k => (b k : ℤ) := by
        rw [sum_box_split]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
          summand_sector_add_smul p q h hs hp he hr _ _ ?_
        have : ((∑ k, a k : Fin (m + 1)) : ℕ) = (∑ k, (a k : ℕ)) % (m + 1) := by
          induction (univ : Finset (Fin (m + 1))) using Finset.induction_on with
          | empty => simp
          | insert x S hx ih => rw [sum_insert hx, sum_insert hx, Fin.val_add, ih, Nat.add_mod_mod]
        rw [this, Fin.val_zero, Nat.cast_zero, zero_add, Int.natCast_mod, Nat.cast_sum]
        exact Int.dvd_self_sub_emod
    _ = ((m + 1 : ℕ) : ℂ) ^ m * _ := by
        rw [latticeSum, ← Equiv.sum_comp (Fin.snocEquiv fun _ => Fin (m + 1)),
          Fintype.sum_prod_type_right]
        have key : ∀ (x : Fin (m + 1)) (y : Fin m → Fin (m + 1)),
            ∑ k, Fin.snocEquiv (fun _ => Fin (m + 1)) (x, y) k = ∑ k, y k + x := fun x y => by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snocEquiv_apply]
        simp only [key]
        rw [sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (∑ k : Fin m, x k))
          fun j => ∑ b : Fin (m + 1) → Fin r,
            (sector (m + 1) h p q hs j).summand r fun k => (b k : ℤ)]
        simp only [familySummand, sum_const, card_univ, Fintype.card_pi_const, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        rw [sum_comm]

end SeifertSumData

end Canon
