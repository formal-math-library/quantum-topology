import Canon.RepresentationTheory.Hecke.KazhdanLusztig

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.KazhdanLusztigSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem bruhatLE_one_simple (i : B) : cs.BruhatLE 1 (cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm, by simp⟩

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

theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem bruhatLE_getLast : ∀ (y : W) (c : List W),
    (y :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) →
      cs.BruhatLE y ((y :: c).getLast (List.cons_ne_nil y c))
  | _, [], _ => Relation.ReflTransGen.refl
  | _, z :: c, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (List.cons_ne_nil z c)]
    exact h.1.1.trans (bruhatLE_getLast z c h.2)

theorem length_lt_getLast (y z : W) (c : List W)
    (h : (y :: z :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b)) :
    cs.length y < cs.length ((z :: c).getLast (List.cons_ne_nil z c)) := by
  rw [List.isChain_cons_cons] at h
  exact (length_lt_of_bruhatLE cs h.1.1 h.1.2).trans_le
    (length_le_of_bruhatLE cs (bruhatLE_getLast cs z c h.2))

variable (c : ℤ)

/-- `T̄_s = T_s⁻¹ = T_s − (v_s − v_s⁻¹)` in the regular module: `T̄_s δ_1 = δ_s − (v_s − v_s⁻¹) δ_1`
(Lusztig §4). -/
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

/-- `r̄_{1,s} = v_s⁻¹ − v_s`: `T̄_s = T_s⁻¹ = T_s − (v_s − v_s⁻¹)` (Lusztig §4.3). -/
theorem heckeBarCoeff_one_simple (i : B) :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) - T c := by
  rw [heckeBarCoeff, heckeBarStandard_simple]
  simp [simple_ne_one]

/-- `r_{s,s} = 1` (Lusztig §4.3: `r_{w,w} = 1`). -/
theorem heckeBarCoeff_simple_self (i : B) :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i) = 1 := by
  rw [heckeBarCoeff, heckeBarStandard_simple]
  simp [(simple_ne_one cs i).symm]

/-- `r_{1,s} = v_s − v_s⁻¹`, the bar of `r̄_{1,s} = v_s⁻¹ − v_s` (Lusztig §5.5). -/
theorem heckeRCoeff_one_simple (i : B) :
    cs.heckeRCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T c - T (-c) := by
  rw [heckeRCoeff, heckeBarCoeff_one_simple, map_sub, invert_T, invert_T, neg_neg]

variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- `p_{w,w} = 1`. -/
theorem klPolynomial_self (w : W) : cs.klPolynomial L hL w w = 1 := by
  simp [klPolynomial, klPolynomialAux]

/-- `p_{x,w} = 0` unless `x ≤ w` in the Bruhat order. -/
theorem klPolynomial_eq_zero_of_not_le {x w : W} (h : ¬cs.BruhatLE x w) :
    cs.klPolynomial L hL x w = 0 := by
  have hne : x ≠ w := by rintro rfl; exact h Relation.ReflTransGen.refl
  unfold klPolynomial
  cases cs.length w - cs.length x with
  | zero => simp [klPolynomialAux, hne]
  | succ n =>
    rw [klPolynomialAux, if_neg hne,
      finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ absurd (hy.1.trans hy.2.2) h]
    ext n
    simp [Finsupp.filter_apply]

/-- `p_{1,s}` is minus the negative-degree part of `r_{1,s} = v_s − v_s⁻¹`, for a constant weight
`c` of any sign (the step `x = 1`, `w = s` of the recursion of Lusztig's Theorem 5.2). -/
theorem klPolynomial_one_simple_eq (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) =
      -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0) (T c - T (-c) : ℤ[T;T⁻¹]).coeff) := by
  rw [klPolynomial, length_simple, length_one, Nat.sub_zero, klPolynomialAux,
    if_neg (simple_ne_one cs i).symm, interval_one_simple, finsum_mem_singleton,
    heckeBarCoeff_one_simple]
  simp [klPolynomialAux]

/-- `p_{1,s} = v_s⁻¹` for a positive constant weight: `c_s = T_s + v_s⁻¹` (Lusztig §5). -/
theorem klPolynomial_one_simple (hc : 0 < c) (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) := by
  rw [klPolynomial_one_simple_eq]
  ext n
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
    Pi.neg_apply, Finsupp.filter_apply, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_T]
  split_ifs <;> omega

/-- Soergel's normalisation (Libedinsky §3.1): `h_{1,s} = p̄_{1,s} = v` for `L = ℓ`. -/
theorem invert_klPolynomial_one_simple (i : B) :
    invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1 (cs.simple i)) = T 1 := by
  rw [klPolynomial_one_simple cs 1 one_pos, invert_T, neg_neg]

/-- The classical `P_{w,w} = 1`. -/
theorem klPolynomialClassical_self (w : W) : cs.klPolynomialClassical w w = 1 := by
  simp [klPolynomialClassical, klPolynomial_self]

/-- The classical `P_{1,s} = 1` (`p_{1,s} = v⁻¹ P_{1,s}(v²)`). -/
theorem klPolynomialClassical_one_simple (i : B) :
    cs.klPolynomialClassical 1 (cs.simple i) = 1 := by
  rw [klPolynomialClassical, klPolynomial_one_simple cs 1 one_pos, length_simple, length_one]
  simp [Finset.sum_range_succ]

section LengthTwo

/-- `ℓ(s_i s_j) = 2` when `s_i ≠ s_j`. -/
theorem length_simple_mul_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.length (cs.simple i * cs.simple j) = 2 := by
  rcases cs.length_simple_mul (cs.simple j) i with h | h
  · rw [h, length_simple]
  · rw [length_simple, Nat.add_eq_right, length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h
    exact absurd h hij

/-- For `ℓ(w) = 2` and the chosen reduced expression `w = s_{k₁} s_{k₂}`:
`T̄_w δ_1 = T_{s_{k₁}}⁻¹ T_{s_{k₂}}⁻¹ δ_1 = δ_w − a δ_{s_{k₂}} − a δ_{s_{k₁}} + a² δ_1`,
`a = v_s − v_s⁻¹` (constant weight `c`). -/
theorem heckeBarStandard_of_length_two {w : W} (hw : cs.length w = 2) :
    ∃ k₁ k₂, k₁ ≠ k₂ ∧ w = cs.simple k₁ * cs.simple k₂ ∧
      cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) w =
        Finsupp.single w 1 - (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple k₂) 1 -
          (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple k₁) 1 +
          ((T c - T (-c)) * (T c - T (-c)) : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced w)
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced w) = ω at hred hprod ⊢
  have hlen : ω.length = 2 := by rw [IsReduced, ← hprod, hw] at hred; exact hred.symm
  obtain ⟨k₁, k₂, rfl⟩ := List.length_eq_two.mp hlen
  rw [wordProd_cons, wordProd_singleton] at hprod
  have hne : k₁ ≠ k₂ := by
    rintro rfl; rw [simple_mul_simple_self] at hprod; rw [hprod, length_one] at hw; omega
  refine ⟨k₁, k₂, hne, hprod, ?_⟩
  have hdesc : ¬cs.IsLeftDescent (cs.simple k₂) k₁ := by
    rw [IsLeftDescent, ← hprod, hw, length_simple]; omega
  subst hprod
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    iwahoriHeckeOperator, Finsupp.linearCombination_single, map_sub, map_smul,
    if_neg (cs.not_isLeftDescent_one _), if_neg hdesc, mul_one, one_smul]
  rw [smul_sub, smul_smul]
  abel

/-- `r_{s_i s_j, s_i s_j} = 1` for `s_i ≠ s_j` (Lusztig §4.3: `r_{w,w} = 1`, at `w = s_i s_j`). With
the product reversed (`T̄_{w⁻¹}`), the coefficient of `T_{s_i s_j}` is `0` when `m_{ij} > 2`. -/
theorem heckeBarCoeff_simple_mul_simple_self {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j)
      (cs.simple i * cs.simple j) = 1 := by
  have hw := length_simple_mul_simple cs hij
  obtain ⟨k₁, k₂, -, -, h⟩ := heckeBarStandard_of_length_two cs c hw
  have hs : ∀ k, cs.simple k ≠ cs.simple i * cs.simple j := fun k hk ↦ by simp [← hk] at hw
  have h1 : (1 : W) ≠ cs.simple i * cs.simple j := fun hk ↦ by simp [← hk] at hw
  rw [heckeBarCoeff, h]
  simp [hs, h1]

variable {i j : B} (hB : ∀ k, k = i ∨ k = j) (hij : cs.simple i ≠ cs.simple j)
include hB hij

/-- In a rank-2 Coxeter system (`S = {s_i, s_j}`):
`T̄_{s_i s_j} = T_{s_i s_j} − a T_{s_i} − a T_{s_j} + a²`, `a = v_s − v_s⁻¹`. -/
theorem heckeBarStandard_simple_mul_simple :
    cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) =
      Finsupp.single (cs.simple i * cs.simple j) 1 -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple i) 1 -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple j) 1 +
        ((T c - T (-c)) * (T c - T (-c)) : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  obtain ⟨k₁, k₂, hne, hprod, h⟩ := heckeBarStandard_of_length_two cs c
    (length_simple_mul_simple cs hij)
  rw [h]
  rcases hB k₁ with rfl | rfl <;> rcases hB k₂ with rfl | rfl
  · exact absurd rfl hne
  · abel
  · rfl
  · exact absurd rfl hne

omit hB in
/-- `s_i ≤ s_i s_j` in the Bruhat order. -/
theorem bruhatLE_simple_simple_mul_simple :
    cs.BruhatLE (cs.simple i) (cs.simple i * cs.simple j) :=
  Relation.ReflTransGen.single ⟨cs.simple j, cs.isReflection_simple j, rfl, by
    rw [length_simple_mul_simple cs hij, length_simple]; omega⟩

omit hB in
/-- `s_j ≤ s_i s_j` in the Bruhat order (`s_i s_j = s_j · s_j s_i s_j`). -/
theorem bruhatLE_simple_right_simple_mul_simple :
    cs.BruhatLE (cs.simple j) (cs.simple i * cs.simple j) :=
  Relation.ReflTransGen.single ⟨cs.simple j * cs.simple i * cs.simple j,
    by simpa [inv_simple] using (cs.isReflection_simple i).conj (cs.simple j),
    by simp [← mul_assoc], by rw [length_simple_mul_simple cs hij, length_simple]; omega⟩

omit hB in
/-- `{y | u < y ≤ s_i s_j} = {s_i s_j}` for `u ≤ s_i s_j` of length `1`. -/
theorem interval_length_one_simple_mul_simple {u : W} (hu : cs.length u = 1)
    (hle : cs.BruhatLE u (cs.simple i * cs.simple j)) :
    {y | cs.BruhatLE u y ∧ u ≠ y ∧ cs.BruhatLE y (cs.simple i * cs.simple j)} =
      {cs.simple i * cs.simple j} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨huy, hne, hy⟩
    by_contra hyw
    have h1 := length_lt_of_bruhatLE cs huy hne
    have h2 := length_lt_of_bruhatLE cs hy hyw
    rw [length_simple_mul_simple cs hij] at h2
    omega
  · rintro rfl
    refine ⟨hle, fun h ↦ ?_, Relation.ReflTransGen.refl⟩
    rw [h, length_simple_mul_simple cs hij] at hu
    omega

/-- In rank 2: `{y | 1 < y ≤ s_i s_j} = {s_i, s_j, s_i s_j}`. -/
theorem interval_one_simple_mul_simple :
    {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple i * cs.simple j)} =
      {cs.simple i, cs.simple j, cs.simple i * cs.simple j} := by
  have hw := length_simple_mul_simple cs hij
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hne, hy⟩
    by_cases hyw : y = cs.simple i * cs.simple j
    · exact Or.inr (Or.inr hyw)
    have h2 := length_lt_of_bruhatLE cs hy hyw
    have h0 : cs.length y ≠ 0 := fun h ↦ hne (cs.length_eq_zero_iff.mp h).symm
    rw [hw] at h2
    obtain ⟨k, rfl⟩ := (cs.length_eq_one_iff (w := y)).mp (by omega)
    rcases hB k with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have hi := bruhatLE_simple_simple_mul_simple cs hij
    have hj := bruhatLE_simple_right_simple_mul_simple cs hij
    rintro (rfl | rfl | rfl)
    · exact ⟨bruhatLE_one_simple cs i, (simple_ne_one cs i).symm, hi⟩
    · exact ⟨bruhatLE_one_simple cs j, (simple_ne_one cs j).symm, hj⟩
    · exact ⟨(bruhatLE_one_simple cs i).trans hi, fun h ↦ by simp [← h] at hw,
        Relation.ReflTransGen.refl⟩

/-- In rank 2: `r̄_{s_i, s_i s_j} = −(v_s − v_s⁻¹)`. -/
theorem heckeBarCoeff_simple_simple_mul_simple :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i * cs.simple j) =
      -(T c - T (-c)) := by
  have hw := length_simple_mul_simple cs hij
  have h1 : cs.simple i * cs.simple j ≠ cs.simple i := fun h ↦ by simp [h] at hw
  rw [heckeBarCoeff, heckeBarStandard_simple_mul_simple cs c hB hij]
  simp [h1, hij, (simple_ne_one cs i).symm]

/-- In rank 2: `r̄_{s_j, s_i s_j} = −(v_s − v_s⁻¹)`. -/
theorem heckeBarCoeff_simple_right_simple_mul_simple :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple j) (cs.simple i * cs.simple j) =
      -(T c - T (-c)) := by
  have hw := length_simple_mul_simple cs hij
  have h1 : cs.simple i * cs.simple j ≠ cs.simple j := fun h ↦ by simp [h] at hw
  rw [heckeBarCoeff, heckeBarStandard_simple_mul_simple cs c hB hij]
  simp [h1, Ne.symm hij, (simple_ne_one cs j).symm]

/-- In rank 2: `r̄_{1, s_i s_j} = (v_s − v_s⁻¹)²`. -/
theorem heckeBarCoeff_one_simple_mul_simple :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i * cs.simple j) =
      (T c - T (-c)) * (T c - T (-c)) := by
  have hw := length_simple_mul_simple cs hij
  have h1 : cs.simple i * cs.simple j ≠ 1 := fun h ↦ by simp [h] at hw
  rw [heckeBarCoeff, heckeBarStandard_simple_mul_simple cs c hB hij]
  simp [h1, simple_ne_one]

omit hB in
/-- One step of the recursion: `p_{u, s_i s_j} = v^{-c}` for `u ≤ s_i s_j` of length `1` with
`r̄_{u, s_i s_j} = −(v_s − v_s⁻¹)`. -/
theorem klPolynomialAux_one_of_length_one (hc : 0 < c) {u : W} (hu : cs.length u = 1)
    (hle : cs.BruhatLE u (cs.simple i * cs.simple j))
    (hr : cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) u (cs.simple i * cs.simple j) =
      -(T c - T (-c))) :
    cs.klPolynomialAux (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 u (cs.simple i * cs.simple j) =
      T (-c) := by
  have hw := length_simple_mul_simple cs hij
  have hne : u ≠ cs.simple i * cs.simple j := fun h ↦ by rw [h, hw] at hu; omega
  rw [klPolynomialAux, if_neg hne, interval_length_one_simple_mul_simple cs hij hu hle,
    finsum_mem_singleton, hr]
  ext n
  simp only [klPolynomialAux, if_true, mul_one, map_neg, map_sub, invert_T, neg_neg,
    AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.filter_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T]
  split_ifs <;> omega

/-- `p_{s_i, s_i s_j} = v^{-c}` for a positive constant weight `c`, in rank 2. -/
theorem klPolynomial_simple_simple_mul_simple (hc : 0 < c) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i * cs.simple j) =
      T (-c) := by
  rw [klPolynomial, length_simple_mul_simple cs hij, length_simple]
  exact klPolynomialAux_one_of_length_one cs c hij hc (cs.length_simple i)
    (bruhatLE_simple_simple_mul_simple cs hij) (heckeBarCoeff_simple_simple_mul_simple cs c hB hij)

/-- `p_{1, s_i s_j} = v^{-2c}` for a positive constant weight `c`, in rank 2: the recursion at
depth 2, `c_{s_i s_j} = c_{s_i} c_{s_j}`. -/
theorem klPolynomial_one_simple_mul_simple (hc : 0 < c) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i * cs.simple j) =
      T (-(2 * c)) := by
  have hw := length_simple_mul_simple cs hij
  have hiw : cs.simple i ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  have hjw : cs.simple j ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  have h1w : (1 : W) ≠ cs.simple i * cs.simple j := fun h ↦ by simp [← h] at hw
  rw [klPolynomial, hw, length_one, show 2 - 0 = 1 + 1 from rfl, klPolynomialAux, if_neg h1w,
    interval_one_simple_mul_simple cs hB hij,
    finsum_mem_insert _ (by simp [hij, hiw]) (Set.toFinite _), finsum_mem_pair hjw,
    klPolynomialAux_one_of_length_one cs c hij hc (cs.length_simple i)
      (bruhatLE_simple_simple_mul_simple cs hij)
      (heckeBarCoeff_simple_simple_mul_simple cs c hB hij),
    klPolynomialAux_one_of_length_one cs c hij hc (cs.length_simple j)
      (bruhatLE_simple_right_simple_mul_simple cs hij)
      (heckeBarCoeff_simple_right_simple_mul_simple cs c hB hij),
    heckeBarCoeff_one_simple, heckeBarCoeff_one_simple,
    heckeBarCoeff_one_simple_mul_simple cs c hB hij]
  simp only [klPolynomialAux, if_true, mul_one, map_sub, invert_T, neg_neg, sub_mul,
    mul_sub, ← T_add]
  ext n
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.filter_apply,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_sub, Finsupp.coe_add,
    Pi.sub_apply, Pi.add_apply, coeff_T]
  split_ifs <;> omega

/-- The classical `P_{1, s_i s_j} = 1` in rank 2 (for `S_3`, `P_{v,w} = 1` at
`v = 1`, `w = s_1 s_2`). -/
theorem klPolynomialClassical_one_simple_mul_simple :
    cs.klPolynomialClassical 1 (cs.simple i * cs.simple j) = 1 := by
  rw [klPolynomialClassical, klPolynomial_one_simple_mul_simple cs 1 hB hij one_pos,
    length_simple_mul_simple cs hij, length_one]
  simp [Finset.sum_range_succ]

end LengthTwo

theorem chains_self (w : W) :
    {c : List W | (w :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) ∧
      (w :: c).getLast (List.cons_ne_nil w c) = w} = {[]} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  match c with
  | [] => simp
  | z :: c =>
    simp only [reduceCtorEq, iff_false, not_and]
    intro h hl
    have := length_lt_getLast cs w z c h
    rw [← List.getLast_cons (List.cons_ne_nil z c) (a := w), hl] at this
    exact lt_irrefl _ this

theorem chains_one_simple (i : B) :
    {c : List W | ((1 : W) :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) ∧
      ((1 : W) :: c).getLast (List.cons_ne_nil 1 c) = cs.simple i} = {[cs.simple i]} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  match c with
  | [] => simp [(simple_ne_one cs i).symm]
  | [z] =>
    constructor
    · rintro ⟨-, hl⟩; simpa using hl
    · intro hz
      obtain rfl : z = cs.simple i := by simpa using hz
      exact ⟨by simp [bruhatLE_one_simple cs i, (simple_ne_one cs i).symm], by simp⟩
  | z :: z' :: c =>
    simp only [List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
    intro h hl
    rw [List.isChain_cons_cons] at h
    have h1 := length_lt_of_bruhatLE cs h.1.1 h.1.2
    have h2 := length_lt_getLast cs z z' c h.2
    have hl' : (z' :: c).getLast (List.cons_ne_nil z' c) = cs.simple i := by
      rwa [List.getLast_cons (List.cons_ne_nil z (z' :: c)),
        List.getLast_cons (List.cons_ne_nil z' c)] at hl
    rw [hl', length_simple] at h2
    rw [length_one] at h1
    omega

/-- `q_{w,w} = 1` (Lusztig §10.1). -/
theorem klInversionCoeff_self (w : W) : cs.klInversionCoeff L hL w w = 1 := by
  rw [klInversionCoeff, klInversionChainSum, chains_self, finsum_mem_singleton]
  simp [Int.units_mul_self]

/-- `q_{y,w} = 0` unless `y ≤ w` (Lusztig §10.1). -/
theorem klInversionCoeff_eq_zero_of_not_le {y w : W} (h : ¬cs.BruhatLE y w) :
    cs.klInversionCoeff L hL y w = 0 := by
  rw [klInversionCoeff, klInversionChainSum, finsum_mem_eq_zero_of_forall_eq_zero, smul_zero]
  rintro c ⟨hc, hl⟩
  exact absurd (hl ▸ bruhatLE_getLast cs y c hc) h

/-- `q_{1,s} = v_s⁻¹ ∈ A_{<0}` for a positive constant weight: `q'_{1,s} = −p_{1,s}` and
`sgn(1) sgn(s) = −1`. -/
theorem klInversionCoeff_one_simple (hc : 0 < c) (i : B) :
    cs.klInversionCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) := by
  have hs : cs.sign (cs.simple i) = -1 := cs.lift_apply_simple (f := fun _ ↦ (-1 : ℤˣ)) _ i
  rw [klInversionCoeff, klInversionChainSum, chains_one_simple, finsum_mem_singleton]
  simp [klPolynomial_one_simple cs c hc, hs]

end CoxeterSystem.KazhdanLusztigSanity

namespace Equiv.Perm.AffineCSanity

/-- `s'_0 = s_0`: swaps `0 ↔ 1` modulo `4`. -/
def s₀ : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun i ↦ if i % 4 = 0 then i + 1 else if i % 4 = 1 then i - 1 else i)
    fun i ↦ by dsimp only; split_ifs <;> omega

/-- `s'_2 = s_2`: swaps `2 ↔ 3` modulo `4`. -/
def s₂ : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun i ↦ if i % 4 = 2 then i + 1 else if i % 4 = 3 then i - 1 else i)
    fun i ↦ by dsimp only; split_ifs <;> omega

/-- `s'_1 = s_1 s_{-1}`: swaps `1 ↔ 2` and `-1 ↔ 0` modulo `4`. -/
def s₁ : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun i ↦ if i % 2 = 1 then i + 1 else i - 1)
    fun i ↦ by dsimp only; split_ifs <;> omega

theorem s₀_apply (i : ℤ) :
    s₀ i = if i % 4 = 0 then i + 1 else if i % 4 = 1 then i - 1 else i := rfl

theorem s₂_apply (i : ℤ) :
    s₂ i = if i % 4 = 2 then i + 1 else if i % 4 = 3 then i - 1 else i := rfl

theorem s₁_apply (i : ℤ) : s₁ i = if i % 2 = 1 then i + 1 else i - 1 := rfl

/-- `l'(s'_0) = 1`: `s'_0` occurs once in its reduced expression. -/
theorem affineCLengthPrime_s₀ : affineCLengthPrime 2 s₀ = 1 := by
  rw [affineCLengthPrime, Set.ncard_eq_one]
  refine ⟨(0, 0), Set.ext fun ⟨i, x⟩ ↦ ?_⟩
  simp only [s₀_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, Int.ModEq, Nat.cast_ofNat]
  constructor <;> intro h <;> split_ifs at * <;> omega

/-- `l''(s'_0) = 0`: `s'_p` does not occur in `s'_0`. -/
theorem affineCLengthPrimePrime_s₀ : affineCLengthPrimePrime 2 s₀ = 0 := by
  rw [affineCLengthPrimePrime]
  convert Set.ncard_empty (ℤ × ℤ)
  refine Set.eq_empty_of_forall_notMem fun ⟨i, x⟩ h ↦ ?_
  simp only [s₀_apply, Set.mem_ofPred_eq, Int.ModEq,
    Nat.cast_ofNat] at h
  split_ifs at h <;> omega

/-- `l''(s'_2) = 1`: `s'_p` (`p = 2`) occurs once in its reduced expression. -/
theorem affineCLengthPrimePrime_s₂ : affineCLengthPrimePrime 2 s₂ = 1 := by
  rw [affineCLengthPrimePrime, Set.ncard_eq_one]
  refine ⟨(2, 2), Set.ext fun ⟨i, x⟩ ↦ ?_⟩
  simp only [s₂_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, Int.ModEq, Nat.cast_ofNat]
  constructor <;> intro h <;> split_ifs at * <;> omega

/-- `l₀(s'_1) = 1`: the two `τ₄`-orbits of inversions `(-1, 0)`, `(1, 2)` of `s'_1`, halved. -/
theorem affineCLengthZero_s₁ : affineCLengthZero 2 s₁ = 1 := by
  have : {ij : ℤ × ℤ | 1 - ((2 : ℕ) : ℤ) ≤ ij.1 ∧ ij.1 ≤ ((2 : ℕ) : ℤ) ∧ ij.1 < ij.2 ∧
      s₁ ij.2 < s₁ ij.1 ∧ ¬ij.1 + ij.2 ≡ 1 [ZMOD 2 * ((2 : ℕ) : ℤ)]} = {(-1, 0), (1, 2)} := by
    ext ⟨i, j⟩
    simp only [s₁_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, Int.ModEq, Nat.cast_ofNat]
    constructor <;> intro h <;> split_ifs at * <;> omega
  rw [affineCLengthZero, this, Set.ncard_pair (by decide)]

/-- `l'(s'_1) = l''(s'_1) = 0`: `s'_1` contains neither `s'_0` nor `s'_p`. -/
theorem affineCLengthPrime_s₁ : affineCLengthPrime 2 s₁ = 0 ∧ affineCLengthPrimePrime 2 s₁ = 0 := by
  constructor
  · rw [affineCLengthPrime]
    convert Set.ncard_empty (ℤ × ℤ)
    refine Set.eq_empty_of_forall_notMem fun ⟨i, x⟩ h ↦ ?_
    simp only [s₁_apply, Set.mem_ofPred_eq, Int.ModEq,
      Nat.cast_ofNat] at h
    split_ifs at h <;> omega
  · rw [affineCLengthPrimePrime]
    convert Set.ncard_empty (ℤ × ℤ)
    refine Set.eq_empty_of_forall_notMem fun ⟨i, x⟩ h ↦ ?_
    simp only [s₁_apply, Set.mem_ofPred_eq, Int.ModEq,
      Nat.cast_ofNat] at h
    split_ifs at h <;> omega

end Equiv.Perm.AffineCSanity

namespace CoxeterSystem.KazhdanLusztigSanity

/-- `r̄_{1,s} = v⁻¹ − v` in type `A₁` with `L = ℓ`. Catches `T̄_s = T_s` (the shift dropped), the
sign of `v_s − v_s⁻¹` flipped, and `r` returned in place of `r̄`.
Catalogue: rt-def-coefficients-r-y-w. -/
theorem heckeBarCoeff_one_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.heckeBarCoeff (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = T (-1) - T 1 :=
  heckeBarCoeff_one_simple _ 1 0

/-- `r_{1,s} = v − v⁻¹` in type `A₁` with `L = ℓ`: the coefficient of `v` is `+1`. Catches the
coefficient `r̄_{1,s}` of `T_1` in `T̄_s` taken for `r_{1,s}`.
Catalogue: rt-def-coefficients-r-y-w. -/
theorem heckeRCoeff_one_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.heckeRCoeff (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = T 1 - T (-1) := by
  rw [heckeRCoeff, heckeBarCoeff_one_simple_A₁, map_sub, invert_T, invert_T, neg_neg]

/-- `p_{1,s} = v⁻¹` in type `A₁` with `L = ℓ`. Catches the positive-degree part kept, `r̄` used
in place of `r`, and the recursion run with too little fuel.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomial_one_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = T (-1) :=
  klPolynomial_one_simple _ 1 one_pos 0

/-- The classical `P_{1,s} = 1` in type `A₁`. Catches the coefficient of `v^{2n+d}` read in place
of `v^{2n−d}`. Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
theorem klPolynomialClassical_one_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.klPolynomialClassical 1
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = 1 :=
  klPolynomialClassical_one_simple _ 0

/-- `q_{1,s} = v⁻¹` in type `A₁` with `L = ℓ`. Catches the sign `(−1)^n` of the chain sum
dropped, and the factor `sgn(y) sgn(w)` dropped.
Catalogue: rt-def-inversion-coefficients-q-y-w-q-y-w. -/
theorem klInversionCoeff_one_simple_A₁ :
    (CoxeterMatrix.A 1).toCoxeterSystem.klInversionCoeff (fun _ ↦ 1) (fun _ _ _ ↦ rfl) 1
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = T (-1) :=
  klInversionCoeff_one_simple _ 1 one_pos 0

end CoxeterSystem.KazhdanLusztigSanity

namespace Equiv.Perm.AffineCSanity

/-- `l₀(s'_1) = 1` with `s'_1` written out. Catches `i + j ≡ 1` counted in place of `≢ 1`.
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
theorem affineCLengthZero_s₁_explicit :
    affineCLengthZero 2 (Function.Involutive.toPerm
      (fun i : ℤ ↦ if i % 2 = 1 then i + 1 else i - 1)
      fun i ↦ by dsimp only; split_ifs <;> omega) = 1 :=
  affineCLengthZero_s₁

/-- `l'(s'_0) = 1` with `s'_0` written out. Catches `l'` counting `x ∈ p + 2pℤ`.
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
theorem affineCLengthPrime_s₀_explicit :
    affineCLengthPrime 2 (Function.Involutive.toPerm
      (fun i : ℤ ↦ if i % 4 = 0 then i + 1 else if i % 4 = 1 then i - 1 else i)
      fun i ↦ by dsimp only; split_ifs <;> omega) = 1 :=
  affineCLengthPrime_s₀

/-- `l''(s'_2) = 1` with `s'_2` written out. Catches `l''` counting `x ∈ 2pℤ`.
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
theorem affineCLengthPrimePrime_s₂_explicit :
    affineCLengthPrimePrime 2 (Function.Involutive.toPerm
      (fun i : ℤ ↦ if i % 4 = 2 then i + 1 else if i % 4 = 3 then i - 1 else i)
      fun i ↦ by dsimp only; split_ifs <;> omega) = 1 :=
  affineCLengthPrimePrime_s₂

end Equiv.Perm.AffineCSanity
