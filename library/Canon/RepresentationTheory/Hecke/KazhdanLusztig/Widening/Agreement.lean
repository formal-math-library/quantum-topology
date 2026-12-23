import Canon.RepresentationTheory.Hecke.KazhdanLusztig

noncomputable section

namespace CoxeterSystem.KazhdanLusztigAgreement

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- Below in the Bruhat order means no longer. -/
theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

/-- Strictly below in the Bruhat order means strictly shorter. -/
theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

open Classical in
/-- One step of the recursion off the diagonal, with the fuel a variable. -/
theorem klPolynomialAux_succ_of_ne {x w : W} (hxw : x ≠ w) (m : ℕ) :
    cs.klPolynomialAux L hL (m + 1) x w =
      -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0)
        (∑ᶠ y ∈ {y | cs.BruhatLE x y ∧ x ≠ y ∧ cs.BruhatLE y w},
          invert (cs.heckeBarCoeff L hL x y) * cs.klPolynomialAux L hL m y w).coeff) := by
  rw [klPolynomialAux, if_neg hxw]

/-- Once the fuel `n` is at least `ℓ(w) − ℓ(x)`, one more step of fuel does not change the value
of the recursion at `(x, w)`. -/
theorem klPolynomialAux_succ_of_le : ∀ (n : ℕ) (x w : W), cs.length w - cs.length x ≤ n →
    cs.klPolynomialAux L hL (n + 1) x w = cs.klPolynomialAux L hL n x w
  | 0, x, w, h => by
    by_cases hxw : x = w
    · subst hxw; simp [klPolynomialAux]
    · rw [klPolynomialAux_succ_of_ne cs L hL hxw,
        finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ absurd
          ((length_lt_of_bruhatLE cs hy.1 hy.2.1).trans_le (length_le_of_bruhatLE cs hy.2.2))
          (by omega)]
      rw [klPolynomialAux, if_neg hxw]
      ext k
      simp [Finsupp.filter_apply]
  | n + 1, x, w, h => by
    by_cases hxw : x = w
    · subst hxw; simp [klPolynomialAux]
    · rw [klPolynomialAux_succ_of_ne cs L hL hxw, klPolynomialAux_succ_of_ne cs L hL hxw,
        finsum_mem_congr rfl fun y hy ↦ by
          rw [klPolynomialAux_succ_of_le n y w (by
            have := (length_lt_of_bruhatLE cs hy.1 hy.2.1)
            have := length_le_of_bruhatLE cs hy.2.2
            omega)]]

/-- Stabilisation: for any two fuels `n, m ≥ ℓ(w) − ℓ(x)` the recursion gives the same value.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomialAux_stable {x w : W} {n m : ℕ} (hn : cs.length w - cs.length x ≤ n)
    (hm : cs.length w - cs.length x ≤ m) :
    cs.klPolynomialAux L hL n x w = cs.klPolynomialAux L hL m x w := by
  have key : ∀ k, cs.klPolynomialAux L hL (cs.length w - cs.length x + k) x w =
      cs.klPolynomialAux L hL (cs.length w - cs.length x) x w := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, klPolynomialAux_succ_of_le cs L hL _ x w (by omega), ih]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [key a, key b]

/-- `klPolynomial` is the recursion at any fuel `n ≥ ℓ(w) − ℓ(x)`, e.g. at `ℓ(w)`.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomial_eq_klPolynomialAux {x w : W} {n : ℕ} (hn : cs.length w - cs.length x ≤ n) :
    cs.klPolynomial L hL x w = cs.klPolynomialAux L hL n x w :=
  klPolynomialAux_stable cs L hL le_rfl hn

/-- Off the diagonal, every value of the recursion lies in `A_{<0}`: no coefficient in degree
`k ≥ 0`, at any fuel.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomialAux_coeff_eq_zero_of_ne (n : ℕ) {x w : W} (hxw : x ≠ w) {k : ℤ}
    (hk : 0 ≤ k) : (cs.klPolynomialAux L hL n x w).coeff k = 0 := by
  cases n with
  | zero => simp [klPolynomialAux, hxw]
  | succ n =>
    rw [klPolynomialAux_succ_of_ne cs L hL hxw]
    simp [not_lt.mpr hk]

/-- Off the diagonal, `p_{x,w} ∈ A_{<0}`: no coefficient in degree `k ≥ 0` (Lusztig, Theorem 5.2:
`c_w ≡ T_w mod H_{<0}`).
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomial_coeff_eq_zero_of_ne {x w : W} (hxw : x ≠ w) {k : ℤ} (hk : 0 ≤ k) :
    (cs.klPolynomial L hL x w).coeff k = 0 :=
  klPolynomialAux_coeff_eq_zero_of_ne cs L hL _ hxw hk

/-- `p_{x,w} = 0` unless `x ≤ w` in the Bruhat order. -/
theorem klPolynomial_eq_zero_of_not_le {x w : W} (h : ¬cs.BruhatLE x w) :
    cs.klPolynomial L hL x w = 0 := by
  have hne : x ≠ w := by rintro rfl; exact h Relation.ReflTransGen.refl
  rw [klPolynomial_eq_klPolynomialAux cs L hL (Nat.le_succ _),
    klPolynomialAux_succ_of_ne cs L hL hne,
    finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ absurd (hy.1.trans hy.2.2) h]
  ext n
  simp [Finsupp.filter_apply]

section Simple

variable (c : ℤ)

/-- A simple reflection is not the identity. -/
theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

/-- `1 ≤ s` in the Bruhat order. -/
theorem bruhatLE_one_simple (i : B) : cs.BruhatLE 1 (cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm, by simp⟩

/-- `{y | 1 < y ≤ s} = {s}`. -/
theorem interval_one_simple (i : B) :
    {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple i)} = {cs.simple i} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hy, hys⟩
    by_contra hne
    have := length_lt_of_bruhatLE cs hys hne
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    exact hy this.symm
  · rintro rfl
    exact ⟨bruhatLE_one_simple cs i, (simple_ne_one cs i).symm, Relation.ReflTransGen.refl⟩

/-- The coefficients of a monomial `T m`. -/
theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `T̄_1 δ_1 = δ_1`: the chosen reduced expression of `1` is empty. -/
theorem heckeBarStandard_one : cs.heckeBarStandard L hL 1 = Finsupp.single 1 1 := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  have hlen : ω.length = 0 := by rw [IsReduced, ← hprod, length_one] at hred; exact hred.symm
  obtain rfl := List.length_eq_zero_iff.mp hlen
  simp

/-- `T̄_s δ_1 = δ_s − (v_s − v_s⁻¹) δ_1`. -/
theorem heckeBarStandard_simple (i : B) :
    cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      Finsupp.single (cs.simple i) (1 : ℤ[T;T⁻¹]) -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single 1 (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [wordProd_singleton] at hprod
  simp [hprod, iwahoriHeckeOperator, cs.not_isLeftDescent_one]

/-- `p_{1,s}` is minus the negative-degree part of `r_{1,s} = v_s − v_s⁻¹`. -/
theorem klPolynomial_one_simple_eq (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) =
      -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T c - T (-c) : ℤ[T;T⁻¹]).coeff) := by
  have h1 : cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) - T c := by
    rw [heckeBarCoeff, heckeBarStandard_simple]
    simp [simple_ne_one]
  rw [klPolynomial, length_simple, length_one, Nat.sub_zero, klPolynomialAux,
    if_neg (simple_ne_one cs i).symm, interval_one_simple, finsum_mem_singleton, h1]
  simp [klPolynomialAux]

/-- `p̄_{1,s} − p_{1,s} = v_s − v_s⁻¹ = r_{1,s}` for a weight `c` of any sign: the defining
equation of Lusztig's Theorem 5.2 (proof, (d))
at `x = 1`, `w = s`. -/
theorem invert_sub_klPolynomial_one_simple (i : B) :
    invert (cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i)) -
      cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T c - T (-c) := by
  rw [klPolynomial_one_simple_eq]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hp : -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T c - T (-c) : ℤ[T;T⁻¹]).coeff)
        = -T c := by
      ext n
      simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.filter_apply,
        AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T]
      split_ifs <;> omega
    rw [hp, map_neg, invert_T]
    abel
  · have hp : -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T 0 - T (-0) : ℤ[T;T⁻¹]).coeff)
        = 0 := by
      ext n
      simp [Finsupp.filter_apply]
    rw [hp]
    simp
  · have hp : -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T c - T (-c) : ℤ[T;T⁻¹]).coeff)
        = T (-c) := by
      ext n
      simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.filter_apply,
        AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T]
      split_ifs <;> omega
    rw [hp, invert_T, neg_neg]

/-- `c_s` has two terms: `p_{x,s} = 0` for `x ∉ {1, s}`. -/
theorem klPolynomial_simple_eq_zero (i : B) {x : W} (h1 : x ≠ 1) (hs : x ≠ cs.simple i) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) x (cs.simple i) = 0 := by
  refine klPolynomial_eq_zero_of_not_le cs _ _ fun hle ↦ h1 ?_
  have := length_lt_of_bruhatLE cs hle hs
  rwa [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this

/-- Bar invariance of `c_s = T_s + p_{1,s} T_1` for a weight `c` of any sign, in the regular
module: `p̄_{1,s} T̄_1 δ_1 + p̄_{s,s} T̄_s δ_1 = p_{1,s} δ_1 + p_{s,s} δ_s`; with
`klPolynomial_simple_eq_zero` this is `Σ_x p̄_{x,s} T̄_x = Σ_x p_{x,s} T_x`, the case `w = s` of
Lusztig's Theorem 5.2 (a). The general `w` is not proved here.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem bar_klPolynomial_simple (i : B) :
    invert (cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i)) •
        cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 +
      invert (cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i)) •
        cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) • Finsupp.single 1 1 +
        cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i) •
          Finsupp.single (cs.simple i) 1 := by
  have hss : cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i) = 1 := by
    simp [klPolynomial, klPolynomialAux]
  have key := invert_sub_klPolynomial_one_simple cs c i
  rw [hss, map_one, one_smul, one_smul, heckeBarStandard_one, heckeBarStandard_simple,
    eq_add_of_sub_eq key, add_smul]
  abel

end Simple

end CoxeterSystem.KazhdanLusztigAgreement
