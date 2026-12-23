import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansionQuasiPolynomial
import Canon.Other.Proofs.Lemmas.Combinatorics.PiecewiseQuasiPolynomial.CyclotomicSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ResidueSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Sectors

/-!
# The expansion of a lattice sum with rational data

For rational points, shifts and phases the lattice sum of a periodic family is, up to a power of
the level, quasi-polynomial: over a box of side a multiple of the level each term is a sum of a
character of rational frequency divided by products of `1 - exp (2πi (lᵢ - lⱼ) / r)`. Hence it has
a terminating expansion in integral powers with rational phases.

## Main results

* `Canon.SeifertSumData.exists_hasPhaseExpansion_latticeSum`
* `Canon.SeifertSumData.exists_hasPhaseExpansion_latticeSum_sector`
-/

noncomputable section

open Complex Finset

namespace Canon

variable {n : ℕ}

theorem exp_intCast_mul_div_mem_piecewiseQuasiPolynomial {P : ℕ} (hP : 0 < P) (u : ℤ) :
    (fun x : ℤ => exp (2 * Real.pi * I * (u * x : ℤ) / P)) ∈ piecewiseQuasiPolynomial ℤ := by
  have h := piecewiseQuasiPolynomial.emod_mem (Int.natCast_pos.2 hP) (AffineMap.id ℤ ℤ)
    fun x => exp (2 * Real.pi * I * (u * x : ℤ) / P)
  convert h using 1
  funext x
  have hx : ((x : ℤ) : ℂ) = (P : ℂ) * ((x / P : ℤ) : ℂ) + ((x % P : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod x P).symm
  have hPz : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨u * (x / P), ?_⟩
  simp only [AffineMap.id_apply]
  push_cast
  rw [hx]
  field_simp
  ring

/-- The inverse of a power of the product of sines through the `1 - exp (2πi (tᵢ - tⱼ))`. -/
theorem inv_weylSine_pow_eq_prod (t : Fin n → ℝ) (m : ℕ) :
    (weylSine t ^ m)⁻¹ =
      ((I ^ #(univ.filter fun p : Fin n × Fin n => p.1 < p.2)) ^ m)⁻¹ *
        exp (Real.pi * I * m * (∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (t p.1 - t p.2) : ℝ)) *
        ∏ x : (univ.filter fun p : Fin n × Fin n => p.1 < p.2) × Fin m,
          (1 - exp (2 * Real.pi * I * (t x.1.1.1 - t x.1.1.2 : ℝ)))⁻¹ := by
  set S := univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have e : ∀ x : ℝ, ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) =
      I * exp (-(Real.pi * I * x)) * (1 - exp (2 * Real.pi * I * x)) := fun x => by
    push_cast
    rw [Complex.two_sin, mul_sub, mul_one, mul_assoc _ _ (exp (2 * Real.pi * I * x)), ← exp_add]
    ring_nf
  rw [weylSine, prod_congr rfl fun p _ => e (t p.1 - t p.2), prod_mul_distrib, prod_mul_distrib,
    prod_const, ← exp_sum, mul_pow, mul_pow, mul_inv, mul_inv, ← exp_nat_mul, ← exp_neg,
    Fintype.prod_prod_type]
  congr 1
  · congr 2
    push_cast
    simp only [Finset.sum_neg_distrib, mul_neg, neg_neg, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  · rw [← prod_pow, ← prod_coe_sort S, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun p _ => by simp [prod_const]

/-- The sum over a box of side `2 P r` of a character of rational frequency divided by a power of
the product of sines is quasi-polynomial up to a power of `r`. -/
theorem exists_mem_piecewiseQuasiPolynomial_sum_box {P : ℕ} (hP : 0 < P) (m : ℕ)
    (b c : Fin n → ℤ) :
    ∃ f ∈ piecewiseQuasiPolynomial ℤ, ∀ r : ℕ, 0 < r →
      (r : ℂ) ^ (#(univ.filter fun p : Fin n × Fin n => p.1 < p.2) * m) *
        ∑ l : Fin n → Fin (2 * P * r),
          exp (2 * Real.pi * I * (∑ k, (l k : ℤ) * (b k * r + c k) : ℤ) / (2 * P * r : ℕ)) *
            (weylSine ((r : ℝ)⁻¹ • fun k => (((l k : ℕ) : ℤ) : ℝ)) ^ m)⁻¹ = f r := by
  set S := univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let α : Fin n × Fin n → Fin n → ℤ := fun p => Pi.single p.1 1 - Pi.single p.2 1
  have hα : ∀ (p : Fin n × Fin n) (v : Fin n → ℤ), ∑ k, v k * α p k = v p.1 - v p.2 :=
    fun p v => by simp [α, mul_sub, sum_sub_distrib, Pi.single_apply]
  let c' : Fin n → ℤ := fun k => c k + P * m * ∑ p ∈ S, α p k
  obtain ⟨g, hg, hg'⟩ := exists_mem_piecewiseQuasiPolynomial_cyclotomicSum
    (ι := S × Fin m) (Nat.mul_pos two_pos hP) (fun x => α x.1.1) b c'
  refine ⟨_, mul_mem (piecewiseQuasiPolynomial.const_mem ((I ^ S.card) ^ m)⁻¹) hg, fun r hr => ?_⟩
  have hbox : (Fintype.piFinset fun _ : Fin n => range (2 * P * r)) =
      univ.image fun (l : Fin n → Fin (2 * P * r)) k => (l k : ℕ) := by
    ext v
    simp only [Fintype.mem_piFinset, mem_range, mem_image, mem_univ, true_and]
    exact ⟨fun h => ⟨fun k => ⟨v k, h k⟩, rfl⟩, by rintro ⟨l, rfl⟩ k; exact (l k).isLt⟩
  have h := hg' r hr
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hbox,
    sum_image fun x _ y _ e => funext fun k => Fin.ext (congrFun e k)] at h
  simp only [Pi.mul_apply]
  rw [← h, mul_left_comm _ ((r : ℂ) ^ _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hprod : ∏ x : S × Fin m, (1 - exp (2 * Real.pi * I *
      ((((r : ℝ)⁻¹ • fun k => (((l k : ℕ) : ℤ) : ℝ)) x.1.1.1 -
        ((r : ℝ)⁻¹ • fun k => (((l k : ℕ) : ℤ) : ℝ)) x.1.1.2 : ℝ) : ℂ)))⁻¹ =
      ∏ x : S × Fin m,
        (1 - exp (2 * Real.pi * I * (∑ k, (l k : ℤ) * α x.1.1 k : ℤ) / r))⁻¹ :=
    prod_congr rfl fun x _ => by
      rw [hα x.1.1 fun k => (l k : ℤ)]
      congr 3
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  rw [inv_weylSine_pow_eq_prod, hprod]
  simp only [← mul_assoc]
  congr 1
  rw [mul_comm (exp _) ((I ^ _) ^ m)⁻¹, mul_assoc, ← exp_add]
  congr 2
  have hc : ∑ k, (l k : ℤ) * (b k * r + c' k) = ∑ k, (l k : ℤ) * (b k * r + c k) +
      P * m * ∑ p ∈ S, ((l p.1 : ℤ) - (l p.2 : ℤ)) := by
    simp only [c', ← hα _ fun k => (l k : ℤ), mul_sum]
    rw [sum_comm (s := S), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_add, mul_add, ← add_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_sum]
  push_cast
  field_simp
  congr 1
  exact sum_congr rfl fun k _ => by ring

namespace SeifertSumData

/-- The points, shifts and phases are multiples of `1 / P`. -/
def HasDenominator (d : SeifertSumData n) (P : ℕ) : Prop :=
  ∀ i t, (∃ u : ℤ, (P : ℝ) * d.phase i t = u) ∧
    ∀ k, (∃ u : ℤ, (P : ℝ) * d.point i t k = u) ∧ ∃ u : ℤ, (P : ℝ) * d.shift i t k = u

/-- The product over the fibres of the alternants as a combination of characters of frequency in
`1 / P`. -/
theorem prod_alternant_eq_sum {s : ℕ} {P : ℕ} (hP : 0 < P) (x δ : Fin s → Fin n → ℝ)
    (b c : Fin s → Fin n → ℤ) (hb : ∀ i k, (P : ℝ) * x i k = b i k)
    (hc : ∀ i k, (P : ℝ) * δ i k = c i k) {r : ℕ} (hr : 0 < r) (l : Fin n → ℤ) :
    ∏ i, alternant l (expTorus (x i + (r : ℝ)⁻¹ • δ i)) =
      ∑ σ : Fin s → Equiv.Perm (Fin n), (∏ i, ((σ i).sign : ℂ)) *
        exp (2 * Real.pi * I * (∑ k, l k *
          ((∑ i, b i ((σ i).symm k)) * r + ∑ i, c i ((σ i).symm k)) : ℤ) / (P * r : ℕ)) := by
  simp only [alternant_eq_sum, Fintype.prod_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]
  congr 1
  simp only [expTorus, Circle.coe_exp, ← exp_int_mul, ← exp_sum]
  congr 1
  have e : ∑ k, l k * ((∑ i, b i ((σ i).symm k)) * r + ∑ i, c i ((σ i).symm k)) =
      ∑ i, ∑ j, l (σ i j) * (b i j * r + c i j) := by
    simp only [sum_mul, ← sum_add_distrib, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (σ i)]
    simp
  rw [e, Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hx : (P : ℂ) * (x i j : ℂ) = (b i j : ℂ) := by exact_mod_cast hb i j
  have hδ : (P : ℂ) * (δ i j : ℂ) = (c i j : ℂ) := by exact_mod_cast hc i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← hx, ← hδ]
  field_simp

/-- Up to a power of the level the lattice sum of a periodic family with rational data is
quasi-polynomial. -/
theorem exists_mem_piecewiseQuasiPolynomial_latticeSum {κ : Type*} [Fintype κ]
    {D : κ → SeifertSumData n} (hD : IsPeriodicFamily D) {P : ℕ} (hP : 0 < P)
    (hrat : ∀ κ', (D κ').HasDenominator P) :
    ∃ (K : ℕ) (f : ℤ → ℂ), f ∈ piecewiseQuasiPolynomial ℤ ∧
      ∀ r : ℕ, 0 < r → (r : ℂ) ^ K * latticeSum D r = f r := by
  classical
  choose hu hbc using hrat
  choose u hu using hu
  choose hb hc using hbc
  choose b hb using hb
  choose c hc using hc
  choose g hg hg' using fun (a : κ) (t : ∀ i, Fin ((D a).terms i))
      (σ : Fin (D a).s → Equiv.Perm (Fin n)) =>
    exists_mem_piecewiseQuasiPolynomial_sum_box hP (D a).power
      (fun k => ∑ i, 2 * b a i (t i) ((σ i).symm k)) fun k => ∑ i, 2 * c a i (t i) ((σ i).symm k)
  set e : κ → ℕ := fun a =>
    #(univ.filter fun p : Fin n × Fin n => p.1 < p.2) * (D a).power
  refine ⟨∑ a, e a, fun x => ((2 * P : ℕ) : ℂ)⁻¹ ^ n * ∑ a, ∑ t, ∑ σ,
    (∏ i, (D a).coeff i (t i)) * (∏ i, ((σ i).sign : ℂ)) *
      exp (2 * Real.pi * I * ((∑ i, u a i (t i)) * x : ℤ) / P) *
        (x : ℂ) ^ (∑ a, e a - e a) * g a t σ x, ?_, fun r hr => ?_⟩
  · have hid : (fun x : ℤ => (x : ℂ)) ∈ piecewiseQuasiPolynomial ℤ :=
      piecewiseQuasiPolynomial.intCast_mem (AffineMap.id ℤ ℤ)
    refine mul_mem (piecewiseQuasiPolynomial.const_mem _) ?_
    convert sum_mem (t := univ) fun a (_ : a ∈ univ) => sum_mem (t := univ)
      fun t (_ : t ∈ univ) => sum_mem (t := univ) fun σ (_ : σ ∈ univ) =>
        mul_mem (mul_mem (mul_mem (piecewiseQuasiPolynomial.const_mem
          ((∏ i, (D a).coeff i (t i)) * ∏ i, ((σ i).sign : ℂ)))
            (exp_intCast_mul_div_mem_piecewiseQuasiPolynomial hP (∑ i, u a i (t i))))
              (pow_mem hid (∑ a, e a - e a))) (hg a t σ) using 1
    funext x
    simp [Finset.sum_apply]
  · have hN : ((2 * P : ℕ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [latticeSum, inv_pow, eq_inv_mul_iff_mul_eq₀ hN, mul_left_comm,
      ← sum_box_mul (hD r hr), mul_sum]
    simp only [familySummand, mul_sum (R := ℂ) univ]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [summand_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have hphase : ((D a).tuplePhase t : ℂ) ^ r =
        exp (2 * Real.pi * I * ((∑ i, u a i (t i)) * (r : ℤ) : ℤ) / P) := by
      have hPu : (P : ℂ) * ((∑ i, (D a).phase i (t i) : ℝ) : ℂ) =
          ((∑ i, u a i (t i) : ℤ) : ℂ) := by
        rw [← ofReal_natCast, ← ofReal_mul, mul_sum, sum_congr rfl fun i _ => hu a i (t i)]
        push_cast
        rfl
      have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
      rw [tuplePhase, Circle.coe_exp, ← exp_nat_mul, Int.cast_mul, ← hPu]
      congr 1
      push_cast
      field_simp
    have hprod := fun l => prod_alternant_eq_sum (Nat.mul_pos two_pos hP)
      (fun i => (D a).point i (t i)) (fun i => (D a).shift i (t i))
      (fun i k => 2 * b a i (t i) k) (fun i k => 2 * c a i (t i) k)
      (fun i k => by push_cast; rw [mul_assoc, hb a i (t i) k])
      (fun i k => by push_cast; rw [mul_assoc, hc a i (t i) k]) hr l
    simp only [hprod, hphase,
      Finset.sum_mul (s := (univ : Finset (Fin (D a).s → Equiv.Perm (Fin n)))),
      Finset.mul_sum (s := (univ : Finset (Fin (D a).s → Equiv.Perm (Fin n))))]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Int.cast_natCast]
    rw [← hg' a t σ r hr, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← Nat.sub_add_cancel (single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ a)),
      pow_add, Nat.sub_add_cancel (single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ a))]
    simp only [e, Int.cast_natCast]
    ring

/-- The lattice sum of a periodic family with rational data has an expansion in integral powers
with finitely many phases. -/
theorem exists_hasPhaseExpansion_latticeSum {κ : Type*} [Fintype κ] {D : κ → SeifertSumData n}
    (hD : IsPeriodicFamily D) {P : ℕ} (hP : 0 < P) (hrat : ∀ κ', (D κ').HasDenominator P) :
    ∃ (T : ℕ) (c : Fin T → UnitAddCircle) (E : ℤ) (A : Fin T → ℕ → ℂ), Function.Injective c ∧
      HasPhaseExpansion (latticeSum D) c (2 * E) A ∧ ∀ i l, Odd l → A i l = 0 := by
  obtain ⟨K, f, hf, h⟩ := exists_mem_piecewiseQuasiPolynomial_latticeSum hD hP hrat
  exact exists_hasPhaseExpansion_of_mem_piecewiseQuasiPolynomial hf
    (Filter.eventually_atTop.2 ⟨1, h⟩)

/-- The data of the sectors have a common denominator. -/
theorem hasDenominator_sector {s : ℕ} (h : ℕ) (p : Fin s → ℕ) (q : Fin s → ℤ)
    (hs : 2 ≤ s + 2 * h) (hp : ∀ i, 0 < p i) (j : Fin n) :
    (sector n h p q hs j).HasDenominator (2 * n ^ 2 * ∏ i, p i) := by
  show ∀ (i : Fin s) (t : Fin (p i ^ (n - 1))),
    (∃ u : ℤ, ((2 * n ^ 2 * ∏ i, p i : ℕ) : ℝ) *
      (-(q i : ℝ) / (2 * p i) * ∑ k, sectorPoint n (p i) (j : ℕ) t k ^ 2) = u) ∧
    ∀ k, (∃ u : ℤ, ((2 * n ^ 2 * ∏ i, p i : ℕ) : ℝ) *
      (-(q i : ℝ) / p i * sectorPoint n (p i) (j : ℕ) t k) = u) ∧
      ∃ u : ℤ, ((2 * n ^ 2 * ∏ i, p i : ℕ) : ℝ) * (-weylVector n k / p i) = u
  intro i t
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt j.isLt)
  have hp' : ∀ i, (p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  obtain ⟨Q, hQ⟩ := dvd_prod_of_mem p (mem_univ i)
  simp only [sectorPoint, weylVector, hQ, Int.cast_natCast]
  refine ⟨⟨-q i * Q * ∑ k, ((n : ℤ) * sectorVector n (p i) (j : ℕ) t k - (j : ℕ)) ^ 2, ?_⟩,
    fun k => ⟨⟨-2 * q i * n * Q * ((n : ℤ) * sectorVector n (p i) (j : ℕ) t k - (j : ℕ)), ?_⟩,
      ⟨-(n : ℤ) ^ 2 * Q * ((n : ℤ) - 1 - 2 * (k : ℕ)), ?_⟩⟩⟩
  · push_cast
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    field_simp [hp' i]
  · push_cast
    field_simp [hp' i]
  · push_cast
    field_simp [hp' i]

/-- The lattice sum of the sectors has an expansion in integral powers with finitely many
phases. -/
theorem exists_hasPhaseExpansion_latticeSum_sector {s : ℕ} (h : ℕ) (p : Fin s → ℕ)
    (q : Fin s → ℤ) (hs : 2 ≤ s + 2 * h) (hn : 0 < n) (hp : ∀ i, 0 < p i)
    (hper : IsPeriodicFamily fun j : Fin n => sector n h p q hs j) :
    ∃ (T : ℕ) (c : Fin T → UnitAddCircle) (E : ℤ) (A : Fin T → ℕ → ℂ), Function.Injective c ∧
      HasPhaseExpansion (latticeSum fun j : Fin n => sector n h p q hs j) c (2 * E) A ∧
        ∀ i l, Odd l → A i l = 0 :=
  exists_hasPhaseExpansion_latticeSum hper
    (Nat.mul_pos (Nat.mul_pos two_pos (pow_pos hn 2)) (prod_pos fun i _ => hp i))
    fun j => hasDenominator_sector h p q hs hp j

end SeifertSumData

end Canon

end
