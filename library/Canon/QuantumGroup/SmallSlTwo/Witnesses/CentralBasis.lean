/-
The elements P, N, N' of the centre of the small quantum group of sl₂.
-/
import Canon.Models.QuantumSl2.SmallCentralPart
import Canon.Lemmas.QuantumGroup.SmallSlTwoCasimir
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Integral
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The central elements `P_j`, `N_j`, `N'_j` of `u_ζ(sl₂)`

With `b_j` the scalar of the Casimir element `C` on `V_{2j}` and `φ_j = ∏ (x - b_i)`, over the
`i < ℓ` with `b_i ≠ b_j`, the element `P_j` is the polynomial in `C` with value `δ_{ij}` and
derivative `0` at the `b_i`, `N_j` the one with value `0` and derivative `δ_{ij}`, and
`N'_j = T_j N_j` for a sum `T_j` of Cartan idempotents.

## Main results

* `QuantumGroup.SmallSlTwo.aeval_casimir_eq_zero`: a polynomial with these values and derivatives
  zero vanishes at `C`.
* `QuantumGroup.SmallSlTwo.centralP_mul_centralP` and the other product rules.
* `QuantumGroup.SmallSlTwo.simpleRep_centralN`: `N_j` and `N'_j` vanish on every `V_{2i}`.
-/

noncomputable section

open Polynomial

universe u

namespace QuantumGroup

namespace SmallSlTwo

open scoped Classical

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The scalar `b_j` of the Casimir element on `V_{2j}`. -/
def centreNode (j : ℕ) : k :=
  casimirValue ζ (2 * j)

/-- The polynomial `φ_j`. -/
def centrePoly (j : ℕ) : k[X] :=
  ∏ i ∈ (Finset.range ℓ).filter (fun i => centreNode ζ i ≠ centreNode ζ j),
    (X - C (centreNode ζ i))

/-- The polynomial of `P_j`. -/
def projectionPoly (j : ℕ) : k[X] :=
  C ((centrePoly ζ ℓ j).eval (centreNode ζ j))⁻¹ * centrePoly ζ ℓ j -
    C ((derivative (centrePoly ζ ℓ j)).eval (centreNode ζ j) /
        (centrePoly ζ ℓ j).eval (centreNode ζ j) ^ 2) *
      ((X - C (centreNode ζ j)) * centrePoly ζ ℓ j)

/-- The polynomial of `N_j`. -/
def nilpotentPoly (j : ℕ) : k[X] :=
  C ((centrePoly ζ ℓ j).eval (centreNode ζ j))⁻¹ *
    ((X - C (centreNode ζ j)) * centrePoly ζ ℓ j)

/-- The central element `P_j`. -/
def centralP (j : ℕ) : SmallSlTwo ζ ℓ :=
  aeval (casimir ζ ℓ) (projectionPoly ζ ℓ j)

/-- The central element `N_j`. -/
def centralN (j : ℕ) : SmallSlTwo ζ ℓ :=
  aeval (casimir ζ ℓ) (nilpotentPoly ζ ℓ j)

/-- The sum `T_j = ∑ π_i`, `j < i ≤ ℓ - 1 - j`. -/
def cartanSum (j : ℕ) : SmallSlTwo ζ ℓ :=
  ∑ i ∈ Finset.Ioc j (ℓ - 1 - j), cartanIdem ζ ℓ i

/-- The central element `N'_j = T_j N_j`. -/
def centralN' (j : ℕ) : SmallSlTwo ζ ℓ :=
  cartanSum ζ ℓ j * centralN ζ ℓ j

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] isSmallRoot

omit hodd in
/-- `b_{ℓ-1-j} = b_j`. -/
theorem centreNode_symm {j : ℕ} (hj : j < ℓ) : centreNode ζ (ℓ - 1 - j) = centreNode ζ j := by
  have h : (ζ : k) ^ (2 * (ℓ - 1 - j) + 1) = ((ζ : k)⁻¹) ^ (2 * j + 1) := by
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * (ℓ - 1 - j) + 1 + (2 * j + 1) = ℓ * 2 by omega, pow_mul,
      hζ.out.pow_eq_one, one_pow]
  simp only [centreNode, casimirValue, inv_pow] at h ⊢
  rw [h, inv_inv, add_comm]

/-- The scalars `b_i` coincide in pairs only. -/
theorem eq_or_eq_of_centreNode_eq (hℓ : 1 < ℓ) {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ)
    (h : centreNode ζ i = centreNode ζ j) : i = j ∨ i + j + 1 = ℓ := by
  have fold : ∀ m < ℓ, ∃ m', 2 * m' < ℓ ∧ centreNode ζ m' = centreNode ζ m ∧
      (m' = m ∨ m' + m + 1 = ℓ) := fun m hm => by
    by_cases h2 : 2 * m < ℓ
    · exact ⟨m, h2, rfl, Or.inl rfl⟩
    · obtain ⟨t, rfl⟩ := hodd.out
      exact ⟨2 * t + 1 - 1 - m, by omega, centreNode_symm ζ _ hm, Or.inr (by omega)⟩
  obtain ⟨i', hi', ei, hi''⟩ := fold i hi
  obtain ⟨j', hj', ej, hj''⟩ := fold j hj
  have e : i' = j' := casimirValue_injective ζ ℓ hℓ hi' hj' ((ei.trans h).trans ej.symm)
  omega

/-- For `2i, 2j < ℓ` the scalars are equal only for `i = j`. -/
theorem centreNode_eq_iff (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centreNode ζ i = centreNode ζ j ↔ i = j :=
  ⟨casimirValue_injective ζ ℓ hℓ hi hj, fun e => e ▸ rfl⟩

/-- The Casimir element of the quotient of `U_q(sl₂)` is `ζ - ζ⁻¹` times the source's. -/
theorem ofQuotient_casimir [NeZero ℓ] (hℓ : 1 < ℓ) :
    ofQuotient ζ ℓ (HenningsSmall.casimir ζ ℓ) =
      ((ζ : k) - (ζ : k)⁻¹) • casimir ζ ℓ := by
  have hd := sub_inv_ne_zero ζ ℓ hℓ
  rw [HenningsSmall.casimir_eq hζ.out (by obtain ⟨t, rfl⟩ := hodd.out; omega), casimir]
  simp only [map_add, map_smul, map_mul, ofQuotient_gen, quotientGen]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hd, one_smul, sq]

/-- A node as a value of the Cartan part of the Casimir element. -/
theorem casimirValue_two_mul [NeZero ℓ] (hℓ : 1 < ℓ) (i : ℕ) :
    HenningsSmall.casimirValue ζ (2 * (i : ZMod ℓ)) =
      ((ζ : k) - (ζ : k)⁻¹) * centreNode ζ i := by
  have hq := hζ.out.pow_eq_one
  rw [centreNode, casimirValue, ← mul_assoc, mul_inv_cancel₀ (sub_inv_ne_zero ζ ℓ hℓ), one_mul,
    HenningsSmall.casimirValue, HenningsSmall.rootExp_neg hq, inv_pow,
    show 2 * (i : ZMod ℓ) + 1 = ((2 * i + 1 : ℕ) : ZMod ℓ) by push_cast; ring,
    HenningsSmall.rootExp_natCast hq]

/-- `∏_{i < ℓ} (C - b_i) = 0`. -/
theorem aeval_casimir_prod (hℓ : 1 < ℓ) :
    aeval (casimir ζ ℓ) (∏ i ∈ Finset.range ℓ, (X - C (centreNode ζ i))) = 0 := by
  have : NeZero ℓ := ⟨by omega⟩
  set d := (ζ : k) - (ζ : k)⁻¹
  have hd : d ≠ 0 := sub_inv_ne_zero ζ ℓ hℓ
  have hℓ3 : 3 ≤ ℓ := by obtain ⟨t, rfl⟩ := hodd.out; omega
  have h2 : IsUnit (2 : ZMod ℓ) := HenningsSmall.isUnit_two hodd.out
  have e := congrArg (ofQuotient ζ ℓ) (HenningsSmall.aeval_casimir_prod hζ.out hodd.out hℓ3)
  rw [map_zero, ← aeval_algHom_apply, ofQuotient_casimir ζ ℓ hℓ] at e
  have hprod : ∏ s : ZMod ℓ, (X - C (HenningsSmall.casimirValue ζ s)) =
      ∏ i ∈ Finset.range ℓ, (X - C (d * centreNode ζ i)) := by
    symm
    refine Finset.prod_bij (fun i _ => 2 * (i : ZMod ℓ)) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => ?_) (fun s _ => ?_) fun i _ => ?_
    · have := congrArg ZMod.val (h2.mul_left_cancel hab)
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)] at this
    · refine ⟨(((h2.unit⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * s).val,
        Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val, ← mul_assoc]
      simp
    · rw [casimirValue_two_mul ζ ℓ hℓ]
  have hscale : aeval (d • casimir ζ ℓ) (∏ i ∈ Finset.range ℓ, (X - C (d * centreNode ζ i))) =
      d ^ ℓ • aeval (casimir ζ ℓ) (∏ i ∈ Finset.range ℓ, (X - C (centreNode ζ i))) := by
    have : aeval (d • casimir ζ ℓ) (∏ i ∈ Finset.range ℓ, (X - C (d * centreNode ζ i))) =
        aeval (casimir ζ ℓ) (C (d ^ ℓ) * ∏ i ∈ Finset.range ℓ, (X - C (centreNode ζ i))) := by
      rw [show d • casimir ζ ℓ = aeval (casimir ζ ℓ) (C d * X) by simp [Algebra.smul_def],
        ← aeval_comp, map_pow, prod_comp]
      congr 1
      rw [show (C d : k[X]) ^ ℓ = ∏ _i ∈ Finset.range ℓ, C d by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [mul_sub]
    rw [this, map_mul, aeval_C, ← Algebra.smul_def]
  rw [hprod, hscale] at e
  exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ hd)

/-- A polynomial vanishing at every `b_i`, with its derivative for `2i + 1 < ℓ`, vanishes at the
Casimir element. -/
theorem aeval_casimir_eq_zero (hℓ : 1 < ℓ) {f : k[X]}
    (h0 : ∀ i, 2 * i < ℓ → f.eval (centreNode ζ i) = 0)
    (h1 : ∀ i, 2 * i + 1 < ℓ → (derivative f).eval (centreNode ζ i) = 0) :
    aeval (casimir ζ ℓ) f = 0 := by
  suffices hdvd : ∏ i ∈ Finset.range ℓ, (X - C (centreNode ζ i)) ∣ f by
    obtain ⟨g, rfl⟩ := hdvd
    rw [map_mul, aeval_casimir_prod ζ ℓ hℓ, zero_mul]
  rw [Finset.prod_comp (fun t : k => X - C t) (centreNode ζ)]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) fun v hv => ?_
  · exact ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow)
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.mem_range] at hm
  obtain ⟨i, hi, hib, hor⟩ : ∃ i, 2 * i < ℓ ∧ centreNode ζ i = centreNode ζ m ∧
      (i = m ∨ i + m + 1 = ℓ) := by
    by_cases h2 : 2 * m < ℓ
    · exact ⟨m, h2, rfl, Or.inl rfl⟩
    · exact ⟨ℓ - 1 - m, by omega, centreNode_symm ζ ℓ hm, Or.inr (by omega)⟩
  have hsub : (Finset.range ℓ).filter (fun a => centreNode ζ a = centreNode ζ m) ⊆
      ({i, ℓ - 1 - i} : Finset ℕ) := fun a ha => by
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rcases eq_or_eq_of_centreNode_eq ζ ℓ hℓ ha.1 (by omega) (ha.2.trans hib.symm) with e | e <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  rw [← hib] at hsub ⊢
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 (h0 i hi)
  rcases Nat.lt_or_ge (2 * i + 1) ℓ with hlt | hge
  · refine (pow_dvd_pow _ ((Finset.card_le_card hsub).trans Finset.card_le_two)).trans ?_
    have h' := h1 i hlt
    rw [hg, derivative_mul, eval_add, eval_mul, eval_mul] at h'
    simp only [derivative_X_sub_C, eval_one, one_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero] at h'
    obtain ⟨g', hg'⟩ := dvd_iff_isRoot.2 h'
    exact ⟨g', by rw [hg, hg', sq, mul_assoc]⟩
  · refine (pow_dvd_pow _ (n := 1) ((Finset.card_le_card hsub).trans ?_)).trans
      ⟨g, by rw [pow_one, hg]⟩
    rw [show ℓ - 1 - i = i by omega]
    simp

/-- Polynomials with the same values and derivatives at the nodes agree at `C`. -/
theorem aeval_casimir_congr (hℓ : 1 < ℓ) {f g : k[X]}
    (h0 : ∀ i, 2 * i < ℓ → f.eval (centreNode ζ i) = g.eval (centreNode ζ i))
    (h1 : ∀ i, 2 * i + 1 < ℓ → (derivative f).eval (centreNode ζ i) =
      (derivative g).eval (centreNode ζ i)) :
    aeval (casimir ζ ℓ) f = aeval (casimir ζ ℓ) g := by
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  exact aeval_casimir_eq_zero ζ ℓ hℓ (fun i hi => by rw [eval_sub, h0 i hi, sub_self])
    (fun i hi => by rw [derivative_sub, eval_sub, h1 i hi, sub_self])

omit hodd hζ in
/-- `φ_j (b_j) ≠ 0`. -/
theorem centrePoly_eval_self_ne_zero (j : ℕ) :
    (centrePoly ζ ℓ j).eval (centreNode ζ j) ≠ 0 := by
  rw [centrePoly, eval_prod, Finset.prod_ne_zero_iff]
  intro m hm
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (Finset.mem_filter.1 hm).2.symm

/-- `φ_j` vanishes at the other nodes, twice at the double ones. -/
theorem centrePoly_eval (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) (hij : i ≠ j) :
    (centrePoly ζ ℓ j).eval (centreNode ζ i) = 0 ∧
      (2 * i + 1 < ℓ → (derivative (centrePoly ζ ℓ j)).eval (centreNode ζ i) = 0) := by
  have hb : centreNode ζ i ≠ centreNode ζ j := fun e =>
    hij ((centreNode_eq_iff ζ ℓ hℓ hi hj).1 e)
  have hm : ∀ m < ℓ, centreNode ζ m = centreNode ζ i →
      m ∈ (Finset.range ℓ).filter (fun a => centreNode ζ a ≠ centreNode ζ j) := fun m hm e =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, e ▸ hb⟩
  refine ⟨?_, fun hlt => ?_⟩
  · rw [centrePoly, eval_prod]
    exact Finset.prod_eq_zero (hm i (by omega) rfl) (by simp)
  · have h2 := centreNode_symm ζ ℓ (j := i) (by omega)
    rw [centrePoly, ← Finset.mul_prod_erase _ _ (hm i (by omega) rfl),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2
        ⟨show ℓ - 1 - i ≠ i by omega, hm (ℓ - 1 - i) (by omega) h2⟩), h2,
      derivative_mul, eval_add, eval_mul, eval_mul, eval_mul]
    simp

/-- The values and derivatives of the polynomial of `P_j`. -/
theorem projectionPoly_eval (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    (projectionPoly ζ ℓ j).eval (centreNode ζ i) = (if i = j then 1 else 0) ∧
      (2 * i + 1 < ℓ → (derivative (projectionPoly ζ ℓ j)).eval (centreNode ζ i) = 0) := by
  have h := centrePoly_eval_self_ne_zero ζ ℓ j
  rcases eq_or_ne i j with rfl | hij
  · refine ⟨?_, fun _ => ?_⟩
    · simp [projectionPoly, inv_mul_cancel₀ h]
    · simp [projectionPoly, derivative_mul]
      field_simp
      ring
  · obtain ⟨h0, h1⟩ := centrePoly_eval ζ ℓ hℓ hi hj hij
    exact ⟨by simp [projectionPoly, h0, hij],
      fun hlt => by simp [projectionPoly, derivative_mul, h0, h1 hlt]⟩

/-- The values and derivatives of the polynomial of `N_j`. -/
theorem nilpotentPoly_eval (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    (nilpotentPoly ζ ℓ j).eval (centreNode ζ i) = 0 ∧
      (2 * i + 1 < ℓ → (derivative (nilpotentPoly ζ ℓ j)).eval (centreNode ζ i) =
        if i = j then 1 else 0) := by
  have h := centrePoly_eval_self_ne_zero ζ ℓ j
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨by simp [nilpotentPoly],
      fun _ => by simp [nilpotentPoly, derivative_mul, inv_mul_cancel₀ h]⟩
  · obtain ⟨h0, h1⟩ := centrePoly_eval ζ ℓ hℓ hi hj hij
    exact ⟨by simp [nilpotentPoly, h0],
      fun hlt => by simp [nilpotentPoly, derivative_mul, h0, h1 hlt, hij]⟩

/-! ### The elements written out -/

omit hodd hζ in
/-- `P_j` and `N_j` written out in `C`. -/
theorem centralP_centralN_eq (j : ℕ) :
    centralP ζ ℓ j = ((centrePoly ζ ℓ j).eval (centreNode ζ j))⁻¹ •
        aeval (casimir ζ ℓ) (centrePoly ζ ℓ j) -
      ((derivative (centrePoly ζ ℓ j)).eval (centreNode ζ j) /
          (centrePoly ζ ℓ j).eval (centreNode ζ j) ^ 2) •
        ((casimir ζ ℓ - algebraMap k _ (centreNode ζ j)) *
          aeval (casimir ζ ℓ) (centrePoly ζ ℓ j)) ∧
    centralN ζ ℓ j = ((centrePoly ζ ℓ j).eval (centreNode ζ j))⁻¹ •
        ((casimir ζ ℓ - algebraMap k _ (centreNode ζ j)) *
          aeval (casimir ζ ℓ) (centrePoly ζ ℓ j)) :=
  ⟨by simp [centralP, projectionPoly, Algebra.smul_def],
    by simp [centralN, nilpotentPoly, Algebra.smul_def]⟩

/-- `P_j` and `N_j` commute with every element. -/
theorem commute_aeval_casimir (hℓ : 1 < ℓ) (f : k[X]) (x : SmallSlTwo ζ ℓ) :
    Commute (aeval (casimir ζ ℓ) f) x := by
  induction f using Polynomial.induction_on' with
  | add r s hr hs => rw [map_add]; exact hr.add_left hs
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a x).mul_left ((commute_casimir ζ ℓ hℓ x).pow_left n)

omit hodd in
/-- `T_j` with the exponents running from `1` to `ℓ`. -/
theorem cartanSum_eq (j : ℕ) :
    cartanSum ζ ℓ j = ∑ m ∈ Finset.Icc (j + 1) (ℓ - 1 - j),
      (ℓ : k)⁻¹ • ∑ t ∈ Finset.Icc 1 ℓ, (ζ : k) ^ (2 * t * m) • K ζ ℓ ^ t := by
  refine Finset.sum_congr (by ext; simp) fun m _ => ?_
  rw [cartanIdem]
  congr 1
  rcases ℓ with _ | n
  · simp
  have h0 : (ζ : k) ^ (2 * (n + 1) * m) • K ζ (n + 1) ^ (n + 1) =
      (ζ : k) ^ (2 * 0 * m) • K ζ (n + 1) ^ 0 := by
    rw [show 2 * (n + 1) * m = (n + 1) * (2 * m) by ring, pow_mul, hζ.out.pow_eq_one, one_pow,
      K_pow]
    simp
  rw [Finset.sum_range_succ', Finset.range_eq_Ico, ← h0, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_succ_top (by omega)]
  congr 1
  exact Finset.sum_Ico_add' (fun t => (ζ : k) ^ (2 * t * m) • K ζ (n + 1) ^ t) 0 n 1

/-! ### The product rules -/

/-- `P_i P_j = δ_{ij} P_i`. -/
theorem centralP_mul_centralP (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centralP ζ ℓ i * centralP ζ ℓ j = if i = j then centralP ζ ℓ i else 0 := by
  have e : (if i = j then centralP ζ ℓ i else 0) =
      aeval (casimir ζ ℓ) (if i = j then projectionPoly ζ ℓ i else 0) := by
    split_ifs <;> simp [centralP]
  rw [e, centralP, centralP, ← map_mul]
  refine aeval_casimir_congr ζ ℓ hℓ (fun m hm => ?_) (fun m hm => ?_)
  · rw [eval_mul, (projectionPoly_eval ζ ℓ hℓ hm hi).1, (projectionPoly_eval ζ ℓ hℓ hm hj).1]
    rcases eq_or_ne i j with rfl | h
    · simp [(projectionPoly_eval ζ ℓ hℓ hm hi).1]
    · rw [if_neg h, eval_zero]; split_ifs <;> simp_all
  · have hm' : 2 * m < ℓ := by omega
    rw [derivative_mul, eval_add, eval_mul, eval_mul, (projectionPoly_eval ζ ℓ hℓ hm' hi).2 hm,
      (projectionPoly_eval ζ ℓ hℓ hm' hj).2 hm]
    split_ifs <;> simp [(projectionPoly_eval ζ ℓ hℓ hm' hi).2 hm]

/-- `P_i N_j = δ_{ij} N_j`. -/
theorem centralP_mul_centralN (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centralP ζ ℓ i * centralN ζ ℓ j = if i = j then centralN ζ ℓ j else 0 := by
  have e : (if i = j then centralN ζ ℓ j else 0) =
      aeval (casimir ζ ℓ) (if i = j then nilpotentPoly ζ ℓ j else 0) := by
    split_ifs <;> simp [centralN]
  rw [e, centralP, centralN, ← map_mul]
  refine aeval_casimir_congr ζ ℓ hℓ (fun m hm => ?_) (fun m hm => ?_)
  · rw [eval_mul, (nilpotentPoly_eval ζ ℓ hℓ hm hj).1, mul_zero]
    split_ifs <;> simp [(nilpotentPoly_eval ζ ℓ hℓ hm hj).1]
  · have hm' : 2 * m < ℓ := by omega
    rw [derivative_mul, eval_add, eval_mul, eval_mul, (projectionPoly_eval ζ ℓ hℓ hm' hi).2 hm,
      zero_mul, zero_add, (projectionPoly_eval ζ ℓ hℓ hm' hi).1,
      (nilpotentPoly_eval ζ ℓ hℓ hm' hj).2 hm]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, (nilpotentPoly_eval ζ ℓ hℓ hm' hi).2 hm]; split_ifs <;> simp
    · rw [if_neg h, derivative_zero, eval_zero]; split_ifs <;> simp_all

/-- `N_i N_j = 0`. -/
theorem centralN_mul_centralN (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centralN ζ ℓ i * centralN ζ ℓ j = 0 := by
  rw [centralN, centralN, ← map_mul]
  refine aeval_casimir_eq_zero ζ ℓ hℓ (fun m hm => ?_) (fun m hm => ?_)
  · rw [eval_mul, (nilpotentPoly_eval ζ ℓ hℓ hm hi).1, zero_mul]
  · have hm' : 2 * m < ℓ := by omega
    rw [derivative_mul, eval_add, eval_mul, eval_mul, (nilpotentPoly_eval ζ ℓ hℓ hm' hi).1,
      (nilpotentPoly_eval ζ ℓ hℓ hm' hj).1, mul_zero, zero_mul, add_zero]

/-- `∑ P_i = 1`. -/
theorem sum_centralP (hℓ : 1 < ℓ) :
    ∑ i ∈ Finset.range ((ℓ + 1) / 2), centralP ζ ℓ i = 1 := by
  simp only [centralP, ← map_sum]
  rw [← map_one (aeval (R := k) (casimir ζ ℓ))]
  have hlt : ∀ a ∈ Finset.range ((ℓ + 1) / 2), 2 * a < ℓ := fun a ha => by
    rw [Finset.mem_range] at ha
    obtain ⟨t, rfl⟩ := hodd.out
    omega
  refine aeval_casimir_congr ζ ℓ hℓ (fun m hm => ?_) (fun m hm => ?_)
  · rw [eval_finsetSum, eval_one, Finset.sum_eq_single m
      (fun a ha hne => by rw [(projectionPoly_eval ζ ℓ hℓ hm (hlt a ha)).1, if_neg hne.symm])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      (projectionPoly_eval ζ ℓ hℓ hm hm).1, if_pos rfl]
  · rw [derivative_sum, eval_finsetSum, derivative_one, eval_zero]
    exact Finset.sum_eq_zero fun a ha =>
      (projectionPoly_eval ζ ℓ hℓ (by omega) (hlt a ha)).2 hm

omit hodd hζ in
/-- `T_j` commutes with the polynomials in the Casimir element. -/
theorem commute_cartanSum_aeval (j : ℕ) (f : k[X]) :
    Commute (cartanSum ζ ℓ j) (aeval (casimir ζ ℓ) f) := by
  have hC : Commute (cartanSum ζ ℓ j) (casimir ζ ℓ) :=
    Commute.sum_left _ _ _ fun i _ => ((Commute.sum_right _ _ _ fun n _ =>
      ((commute_casimir_K ζ ℓ).pow_right n).smul_right _).smul_right _).symm
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (Algebra.commute_algebraMap_left a _).symm
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact (Algebra.commute_algebraMap_left a _).symm.mul_right (hC.pow_right _)

/-- `P_i N'_j = δ_{ij} N'_j`. -/
theorem centralP_mul_centralN' (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centralP ζ ℓ i * centralN' ζ ℓ j = if i = j then centralN' ζ ℓ j else 0 := by
  rw [centralN', ← mul_assoc, centralP, ← (commute_cartanSum_aeval ζ ℓ j _).eq, mul_assoc,
    ← centralP, centralP_mul_centralN ζ ℓ hℓ hi hj, mul_ite, mul_zero]

/-- `N'_i N_j = N'_i N'_j = 0`. -/
theorem centralN'_mul_centralN (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    centralN' ζ ℓ i * centralN ζ ℓ j = 0 ∧ centralN' ζ ℓ i * centralN' ζ ℓ j = 0 := by
  have h : centralN' ζ ℓ i * centralN ζ ℓ j = 0 := by
    rw [centralN', mul_assoc, centralN_mul_centralN ζ ℓ hℓ hi hj, mul_zero]
  refine ⟨h, ?_⟩
  rw [show centralN' ζ ℓ j = centralN ζ ℓ j * cartanSum ζ ℓ j from
    (commute_cartanSum_aeval ζ ℓ j _).eq, ← mul_assoc, h, zero_mul]

/-! ### The action on the simple modules -/

/-- `P_j` acts on `V_{2i}` by `δ_{ij}`; `N_j` and `N'_j` act by `0`. -/
theorem simpleRep_centralN (hℓ : 1 < ℓ) {i j : ℕ} (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    simpleRep ζ ℓ (2 * i) hi (centralP ζ ℓ j) = (if i = j then (1 : k) else 0) • 1 ∧
      simpleRep ζ ℓ (2 * i) hi (centralN ζ ℓ j) = 0 ∧
      simpleRep ζ ℓ (2 * i) hi (centralN' ζ ℓ j) = 0 := by
  have h : ∀ f : k[X], simpleRep ζ ℓ (2 * i) hi (aeval (casimir ζ ℓ) f) =
      f.eval (centreNode ζ i) • 1 := fun f => by
    rw [← aeval_algHom_apply, simpleRep_casimir ζ ℓ hℓ, ← Algebra.algebraMap_eq_smul_one,
      aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [centralP, h, (projectionPoly_eval ζ ℓ hℓ hi hj).1]
  · rw [centralN, h, (nilpotentPoly_eval ζ ℓ hℓ hi hj).1, zero_smul]
  · rw [centralN', map_mul, centralN, h, (nilpotentPoly_eval ζ ℓ hℓ hi hj).1, zero_smul, mul_zero]

end SmallSlTwo

end QuantumGroup

end
