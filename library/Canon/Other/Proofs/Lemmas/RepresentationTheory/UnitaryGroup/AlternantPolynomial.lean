import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Alternants, the Euler derivations and dominance

The Euler derivations `X i * ∂/∂X i` act on monomials by the exponents, so the sum of their squares
measures the squared length of an exponent. An antitone exponent dominates all its rearrangements,
and two exponents of the same size and length, one dominating the other, are equal when the larger
is strictly antitone.

## Main results

* `Canon.UnitaryGroup.coeff_sum_eulerDerivation_sq`
* `Canon.UnitaryGroup.prod_pairs_sub_eq_det`
* `Canon.UnitaryGroup.eq_of_dominated`
-/

noncomputable section

namespace Canon.UnitaryGroup

open MvPolynomial

variable {a : ℕ}

/-- The Euler derivation `X i * ∂/∂X i`. -/
def eulerDerivation (i : Fin a) :
    Derivation ℂ (MvPolynomial (Fin a) ℂ) (MvPolynomial (Fin a) ℂ) :=
  (X i : MvPolynomial (Fin a) ℂ) • pderiv i

theorem eulerDerivation_monomial (i : Fin a) (s : Fin a →₀ ℕ) (c : ℂ) :
    eulerDerivation i (monomial s c) = (s i : ℂ) • monomial s c := by
  rw [eulerDerivation, Derivation.smul_apply, pderiv_monomial, smul_eq_mul, X, monomial_mul,
    one_mul, smul_monomial, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (s i) with h | h
  · simp [h]
  · rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h), mul_comm]

theorem eulerDerivation_X (i j : Fin a) :
    eulerDerivation i (X j : MvPolynomial (Fin a) ℂ) = if i = j then X j else 0 := by
  rw [X, eulerDerivation_monomial, Finsupp.single_apply]
  split_ifs with h₁ h₂ <;> simp_all [eq_comm]

theorem coeff_sum_eulerDerivation_sq (f : MvPolynomial (Fin a) ℂ) (s : Fin a →₀ ℕ) :
    coeff s (∑ i, eulerDerivation i (eulerDerivation i f)) = (∑ i, (s i : ℂ) ^ 2) * coeff s f := by
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    simp only [eulerDerivation_monomial, Derivation.map_smul, coeff_sum, coeff_smul, smul_eq_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  | add p q hp hq =>
    simp only [map_add, Finset.sum_add_distrib, coeff_add, mul_add, hp, hq]

theorem sum_eulerDerivation_sq_mul (f g : MvPolynomial (Fin a) ℂ) :
    ∑ i, eulerDerivation i (eulerDerivation i (f * g)) =
      (∑ i, eulerDerivation i (eulerDerivation i f)) * g +
        2 * ∑ i, eulerDerivation i f * eulerDerivation i g +
          f * ∑ i, eulerDerivation i (eulerDerivation i g) := by
  simp only [Derivation.leibniz, map_add, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_prod {κ : Type*} [DecidableEq κ]
    (D : Derivation ℂ (MvPolynomial (Fin a) ℂ) (MvPolynomial (Fin a) ℂ))
    (S : Finset κ) (f : κ → MvPolynomial (Fin a) ℂ) :
    D (∏ p ∈ S, f p) = ∑ p ∈ S, (∏ q ∈ S.erase p, f q) * D (f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.prod_insert hb, Derivation.leibniz, ih, Finset.sum_insert hb,
      Finset.erase_insert hb, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hp hb).symm,
      Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h)), mul_assoc]

/-- The ordered pairs of distinct indices. -/
def pairs (a : ℕ) : Finset (Fin a × Fin a) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem sum_sum_eq_diag_add_pairs {β : Type*} [AddCommMonoid β] (F : Fin a → Fin a → β) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + ∑ p ∈ pairs a, (F p.1 p.2 + F p.2 p.1) := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1 = p.2)]
  congr 1
  · simp [Finset.sum_filter, Fintype.sum_prod_type]
  · rw [Finset.sum_filter, Finset.sum_add_distrib, pairs, Finset.sum_filter, Finset.sum_filter]
    conv_rhs => arg 2; rw [← Equiv.sum_comp (Equiv.prodComm (Fin a) (Fin a))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.asymm]
    · simp [h]
    · simp [h, h.ne', h.asymm]

/-- The exponents `a - 1, …, 0` as natural numbers. -/
def staircaseExponent (i : Fin a) : ℕ := (Fin.rev i : Fin a)

theorem staircaseExponent_strictAnti : StrictAnti (staircaseExponent : Fin a → ℕ) := fun _ _ h =>
  Fin.val_fin_lt.2 (Fin.rev_lt_rev.2 h)

theorem prod_pairs_sub_eq_det {A : Type*} [CommRing A] (y : Fin a → A) :
    ∏ p ∈ pairs a, (y p.1 - y p.2) = (Matrix.of fun i j => y i ^ staircaseExponent j).det := by
  have h : (Matrix.of fun i j => y i ^ staircaseExponent j) =
      (Matrix.vandermonde (y ∘ Fin.revPerm)).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp [Matrix.vandermonde_apply, staircaseExponent]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
  calc ∏ p ∈ pairs a, (y p.1 - y p.2)
      = ∏ i, ∏ j, if i < j then y i - y j else 1 := by
        rw [pairs, Finset.prod_filter, ← Fintype.prod_prod_type']
    _ = ∏ i : Fin a, ∏ j : Fin a, if i < j then y (Fin.rev j) - y (Fin.rev i) else 1 := by
        rw [Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Equiv.prod_comp Fin.revPerm]
        simp
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [← Finset.prod_filter]
        exact Finset.prod_congr (by ext; simp) fun j _ => rfl

/-- The exponent with the value `e j` at the index `σ j`. -/
def permExponent (e : Fin a → ℕ) (σ : Equiv.Perm (Fin a)) : Fin a →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e (σ.symm i)

theorem permExponent_apply (e : Fin a → ℕ) (σ : Equiv.Perm (Fin a)) (i : Fin a) :
    permExponent e σ i = e (σ.symm i) := rfl

theorem det_X_pow (e : Fin a → ℕ) :
    (Matrix.of fun i j => (X i : MvPolynomial (Fin a) ℂ) ^ e j).det =
      ∑ σ : Equiv.Perm (Fin a), monomial (permExponent e σ) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [monomial_eq, Units.smul_def, zsmul_eq_mul, map_intCast]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Equiv.prod_comp σ (fun i => X i ^ _)]
  simp [permExponent_apply]

theorem rename_det_X_pow (e : Fin a → ℕ) (τ : Equiv.Perm (Fin a)) :
    rename τ (Matrix.of fun i j => (X i : MvPolynomial (Fin a) ℂ) ^ e j).det =
      ((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin a) ℂ) *
        (Matrix.of fun i j => (X i : MvPolynomial (Fin a) ℂ) ^ e j).det := by
  rw [AlgHom.map_det, ← Matrix.det_permute τ]
  congr 1
  ext i j
  simp [Matrix.map_apply]

theorem sum_le_sum_prefix {e : Fin a → ℕ} (he : Antitone e) (T : Finset (Fin a)) :
    ∑ i ∈ T, e i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < T.card), e i := by
  set I := Finset.univ.filter (fun i : Fin a => (i : ℕ) < T.card) with hI
  have hcard : I.card = T.card := by
    rw [hI, Fin.card_filter_val_lt]
    exact min_eq_right ((Finset.card_le_univ T).trans_eq (Fintype.card_fin a))
  rw [← Finset.sum_inter_add_sum_sdiff T I, ← Finset.sum_inter_add_sum_sdiff I T, Finset.inter_comm]
  refine Nat.add_le_add_left ?_ _
  have hm : ∀ y ∈ I \ T, (T \ I).sup e ≤ e y := fun y hy => Finset.sup_le fun x hx => by
    simp only [Finset.mem_sdiff, hI, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact he (Fin.le_def.2 (by omega))
  calc ∑ x ∈ T \ I, e x ≤ (T \ I).card * (T \ I).sup e := by
        simpa using Finset.sum_le_card_nsmul _ e _ fun x hx => Finset.le_sup hx
    _ = (I \ T).card * (T \ I).sup e := by rw [Finset.card_sdiff_comm hcard.symm]
    _ ≤ _ := by simpa using Finset.card_nsmul_le_sum _ e _ hm

theorem eq_of_sum_prefix_eq {e f : Fin a → ℕ}
    (h : ∀ k ≤ a, ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), e i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), f i) : e = f := by
  funext i
  have hins : Finset.univ.filter (fun j : Fin a => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin a => (j : ℕ) < i) := by
    ext j; simp [Fin.ext_iff]; omega
  have h1 := h (i + 1) i.2
  rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h i i.2.le] at h1
  omega

/-- A strictly antitone `x` that dominates `y` with the same total and sum of squares, `y` being
antitone, equals it. -/
theorem eq_of_dominated {x y : Fin a → ℤ} (hx : StrictAnti x) (hy : Antitone y)
    (hdom : ∀ k ≤ a, ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), y i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), x i)
    (htot : ∑ i, y i = ∑ i, x i) (hsq : ∑ i, y i ^ 2 = ∑ i, x i ^ 2) : y = x := by
  suffices key : ∀ (n : ℕ) (d w : ℕ → ℤ), (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, d i) →
      (∀ i, i + 1 < n → w (i + 1) < w i) →
        (∑ i ∈ Finset.range n, d i) * w (n - 1) ≤ ∑ i ∈ Finset.range n, d i * w i ∧
          (∑ i ∈ Finset.range n, d i * w i = (∑ i ∈ Finset.range n, d i) * w (n - 1) →
            ∀ k < n, ∑ i ∈ Finset.range k, d i = 0) by
    let d : ℕ → ℤ := fun i => if h : i < a then x ⟨i, h⟩ - y ⟨i, h⟩ else 0
    let w : ℕ → ℤ := fun i => if h : i < a then x ⟨i, h⟩ + y ⟨i, h⟩ else 0
    have hsum (k : ℕ) (hk : k ≤ a) : ∑ i ∈ Finset.range k, d i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), (x i - y i) := by
      refine Finset.sum_bij' (fun i hi => ⟨i, (Finset.mem_range.1 hi).trans_le hk⟩)
        (fun i _ => i.1) (fun i hi => by simpa using hi) (fun i hi => by simpa using hi)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun i hi => by simp [d, (Finset.mem_range.1 hi).trans_le hk])
    have hd0 (k : ℕ) (hk : k ≤ a) : 0 ≤ ∑ i ∈ Finset.range k, d i := by
      rw [hsum k hk, Finset.sum_sub_distrib, sub_nonneg]
      exact hdom k hk
    have hw (i : ℕ) (hi : i + 1 < a) : w (i + 1) < w i := by
      simp only [w, dif_pos hi, dif_pos (Nat.lt_of_succ_lt hi)]
      exact add_lt_add_of_lt_of_le (hx (Fin.mk_lt_mk.2 i.lt_succ_self))
        (hy (Fin.mk_le_mk.2 i.le_succ))
    have ht : ∑ i ∈ Finset.range a, d i = 0 := by
      simp [← Fin.sum_univ_eq_sum_range d a, d, htot]
    have hdw : ∑ i ∈ Finset.range a, d i * w i = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => d i * w i) a]
      calc ∑ i : Fin a, d i * w i = ∑ i, (x i ^ 2 - y i ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp [d, w]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hsq, sub_self]
    have h0 := (key a d w hd0 hw).2 (by rw [hdw, ht, zero_mul])
    have h0' (k : ℕ) (hk : k ≤ a) : ∑ i ∈ Finset.range k, d i = 0 :=
      hk.lt_or_eq.elim (h0 k) (fun e => e ▸ ht)
    funext i
    have := Finset.sum_range_succ d i
    rw [h0' _ i.2.le, h0' _ i.2] at this
    simp [d] at this
    omega
  intro n d w hd hw
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hd k (hk.trans n.le_succ)) fun i hi => hw i (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hlt : w n < w (n - 1) := by simpa [Nat.sub_add_cancel hn] using hw (n - 1) (by omega)
    have h3 := hd n n.le_succ
    have h4 : (∑ i ∈ Finset.range n, d i) * w n ≤ (∑ i ∈ Finset.range n, d i) * w (n - 1) :=
      mul_le_mul_of_nonneg_left hlt.le h3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, Nat.add_sub_cancel]
    refine ⟨by linarith, fun he k hk => ?_⟩
    have h5 : ∑ i ∈ Finset.range n, d i = 0 := by
      by_contra hne
      have := mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne h3 (Ne.symm hne))
      linarith
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact h2 (by rw [h5] at he ⊢; linarith) k hk
    · exact h5

end Canon.UnitaryGroup
