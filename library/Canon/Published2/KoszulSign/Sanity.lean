/-
Tests for the Koszul sign of a permutation of homogeneous elements.
-/
import Canon.Lasagna.Theory
import Canon.Published2.KoszulSign
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the Koszul sign of a permutation

The sign is multiplicative, an exchange of neighbours of degrees `a` and `b` has the sign
`(-1) ^ (a b)`, and elements of a graded commutative algebra may be permuted in a product at the
cost of this sign.  For even degrees the sign is `1`, for odd degrees that of the permutation.
-/

namespace Published2.KoszulSign.Sanity

open Equiv Finset

variable {ι κ μ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]

/-- A product over all pairs is the product over the increasing pairs of both orders. -/
theorem prod_pairs {M : Type*} [CommMonoid M] (F : ι → ι → M) (h : ∀ i, F i i = 1) :
    ∏ i, ∏ j, F i j = ∏ i, ∏ j, if i < j then F i j * F j i else 1 := by
  have h1 : ∀ i j, (if i < j then F i j * F j i else 1) =
      (if i < j then F i j else 1) * if i < j then F j i else 1 := fun i j => by
    split_ifs <;> simp
  have h2 : ∏ i, ∏ j, (if i < j then F j i else 1) = ∏ i, ∏ j, if j < i then F i j else 1 :=
    prod_comm
  simp only [h1, prod_mul_distrib, h2]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp [h]
  · simp [hij, hij.not_gt]

/-- The sign of a composite is the product of the signs. -/
theorem permSign_trans [Fintype κ] (e : ι ≃ κ) (f : κ ≃ μ) (d : ι → ℤ) :
    permSign (e.trans f) d = permSign e d * permSign f (d ∘ e.symm) := by
  have h : permSign f (d ∘ e.symm) =
      ∏ i, ∏ j, if e i < e j ∧ f (e j) < f (e i) then (d i * d j).negOnePow else 1 := by
    rw [permSign, ← e.prod_comp]
    refine prod_congr rfl fun i _ => ?_
    rw [← e.prod_comp]
    simp
  rw [h, permSign, permSign, prod_pairs _ fun i => by simp, prod_pairs _ fun i => by simp,
    prod_pairs (fun i j => if e i < e j ∧ f (e j) < f (e i) then (d i * d j).negOnePow else 1)
      fun i => by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, hij.not_gt, if_true, true_and, false_and, if_false, mul_one, trans_apply]
    rcases lt_trichotomy (e i) (e j) with he | he | he
    · simp [he, he.not_gt]
    · exact absurd (e.injective he) hij.ne
    · rcases lt_trichotomy (f (e i)) (f (e j)) with hf | hf | hf
      · simp [he, he.not_gt, hf, hf.not_gt, mul_comm (d j), Int.units_mul_self]
      · exact absurd (e.injective (f.injective hf)) hij.ne
      · simp [he, he.not_gt, hf, hf.not_gt]
  · simp [hij]

/-- The identity has the sign `1`. -/
theorem permSign_refl (d : ι → ℤ) : permSign (Equiv.refl ι) d = 1 :=
  prod_eq_one fun _ _ => prod_eq_one fun _ _ => if_neg fun h => h.1.not_gt h.2

/-- Elements of even degree may be permuted without a sign. -/
theorem permSign_of_even (e : ι ≃ κ) {d : ι → ℤ} (h : ∀ i, Even (d i)) : permSign e d = 1 :=
  prod_eq_one fun i _ => prod_eq_one fun j _ => by
    split_ifs
    · exact Int.negOnePow_even _ ((h i).mul_right _)
    · rfl

/-- The exchange of two neighbours of degrees `a` and `b` has the sign `(-1) ^ (a b)`. -/
theorem permSign_swap {n : ℕ} (i : Fin n) (d : Fin (n + 1) → ℤ) :
    permSign (swap i.castSucc i.succ) d = (d i.castSucc * d i.succ).negOnePow := by
  have key : ∀ k l : Fin (n + 1), k < l → swap i.castSucc i.succ l < swap i.castSucc i.succ k →
      k = i.castSucc ∧ l = i.succ := fun k l h1 h2 => by
    rw [swap_apply_def, swap_apply_def] at h2
    split_ifs at h2 with h3 h4 h5 h6 h7 h8 <;>
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega
  rw [permSign, prod_eq_single i.castSucc, prod_eq_single i.succ]
  · rw [if_pos ⟨Fin.castSucc_lt_succ, by simp⟩]
  · exact fun l _ hl => if_neg fun h => hl (key _ _ h.1 h.2).2
  · simp
  · exact fun k _ hk => prod_eq_one fun l _ => if_neg fun h => hk (key _ _ h.1 h.2).1
  · simp

/-- For elements of degree `1` the sign is the sign of the permutation. -/
theorem permSign_one {n : ℕ} (σ : Perm (Fin (n + 1))) :
    permSign σ (fun _ => 1) = Perm.sign σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction with
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    rw [permSign_swap, Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    rfl
  | one => exact (permSign_refl _).trans Perm.sign_one.symm
  | mul σ τ _ _ h h' =>
    rw [Perm.sign_mul, ← h, ← h', mul_comm]
    exact permSign_trans τ σ fun _ => 1

section Product

variable {A : Type*} [Ring A]

/-- The factors of a product at two neighbouring places. -/
theorem prod_ofFn_split {n : ℕ} (a : Fin (n + 1) → A) (i : Fin n) :
    (List.ofFn a).prod = ((List.ofFn a).take i).prod * (a i.castSucc * a i.succ) *
      ((List.ofFn a).drop (i + 2)).prod := by
  conv_lhs => rw [← List.take_append_drop i (List.ofFn a), List.prod_append,
    List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp),
    List.prod_cons, List.prod_cons]
  simp only [List.getElem_ofFn, mul_assoc]
  rfl

/-- The exchange of two neighbouring factors. -/
theorem prod_ofFn_swap {n : ℕ} (a : Fin (n + 1) → A) (i : Fin n) :
    (List.ofFn (a ∘ swap i.castSucc i.succ)).prod =
      ((List.ofFn a).take i).prod * (a i.succ * a i.castSucc) *
        ((List.ofFn a).drop (i + 2)).prod := by
  have h : ∀ k : Fin (n + 1), k.val ≠ i → k.val ≠ i + 1 → swap i.castSucc i.succ k = k :=
    fun k h1 h2 => swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
      fun h => h2 (congrArg Fin.val h)
  have h1 : (List.ofFn (a ∘ swap i.castSucc i.succ)).take i = (List.ofFn a).take i :=
    List.ext_getElem (by simp) fun k hk _ => by
      rw [List.length_take] at hk
      rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn,
        Function.comp_apply, h _ (by simp; omega) (by simp; omega)]
  have h2 : (List.ofFn (a ∘ swap i.castSucc i.succ)).drop (i + 2) = (List.ofFn a).drop (i + 2) :=
    List.ext_getElem (by simp) fun k _ _ => by
      rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn,
        Function.comp_apply, h _ (by simp; omega) (by simp; omega)]
  rw [prod_ofFn_split, h1, h2]
  simp

/-- **The sign rule.**  In a graded commutative ring the factors of a product may be permuted at the
cost of the Koszul sign. -/
theorem prod_ofFn_eq {n : ℕ} (σ : Perm (Fin (n + 1))) (a : Fin (n + 1) → A) (d : Fin (n + 1) → ℤ)
    (h : ∀ i j, i ≠ j → a i * a j = ((d i * d j).negOnePow : ℤ) • (a j * a i)) :
    (List.ofFn a).prod = (permSign σ d : ℤ) • (List.ofFn (a ∘ σ.symm)).prod := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction generalizing a d with
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    rw [permSign_swap, symm_swap, prod_ofFn_swap, prod_ofFn_split a i,
      h _ _ (Fin.castSucc_lt_succ).ne, mul_smul_comm, smul_mul_assoc]
  | one => rw [show permSign (1 : Perm (Fin (n + 1))) d = 1 from permSign_refl d, Units.val_one,
      one_smul]; rfl
  | mul σ τ _ _ hσ hτ =>
    rw [show permSign (σ * τ) d = permSign τ d * permSign σ (d ∘ τ.symm) from
      permSign_trans τ σ d, Units.val_mul, mul_smul, hτ a d h,
      hσ (a ∘ τ.symm) (d ∘ τ.symm) fun i j hij => h _ _ fun e => hij (τ.symm.injective e)]
    rfl

end Product

/-- The sign by which labels of bidegrees are renumbered is the Koszul sign for the first
degrees. -/
theorem koszulSign_eq {ι κ : Type} [Fintype ι] [LinearOrder ι] [LinearOrder κ] (e : ι ≃ κ)
    (d : ι → ℤ × ℤ) : Lasagna.koszulSign e d = permSign e fun i => (d i).1 :=
  rfl

/-- The cyclic permutation of three elements of the degrees `1`, `1` and `0`. -/
theorem permSign_rotate : permSign (finRotate 3) ![1, 1, 0] = 1 := by
  decide

/-- The cyclic permutation of three elements of the degrees `1`, `0` and `1`. -/
theorem permSign_rotate' : permSign (finRotate 3) ![1, 0, 1] = -1 := by
  decide

end Published2.KoszulSign.Sanity
