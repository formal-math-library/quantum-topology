/-
Tests for the bilinear form on the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfForm
import Canon.Published3.QuantumGroup.PositiveHalfAdjoint.Sanity
import Canon.Lemmas.QuantumGroup.LusztigAlgebra

/-!
# Tests for the bilinear form on the positive half

* The form is the only symmetric one with its defining properties.  Multiplication by `θ_i` from the
  right is adjoint to the other skew derivation `r_i`, and the weight spaces are orthogonal.
* The generators are orthonormal, and the powers of a generator have the products of the numbers
  `1 + q_i² + ⋯ + q_i ^ (2 n)` as norms.  So the form is degenerate if `q_i² = -1`.
* Over `ℚ(q)` it gives Lusztig's form on the algebra `f`, with a factor for every letter.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalfFormSanity

open _root_.QuantumGroup PositiveHalf PositiveHalfDerivationSanity PositiveHalfAdjointSanity

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-! ### The defining properties -/

private theorem form_spec : (∀ x y, form k q C x y = form k q C y x) ∧ form k q C 1 1 = 1 ∧
    ∀ i x y, form k q C (theta k q C i * x) y = form k q C x (der k q C i y) :=
  Exists.choose_spec (ExistsUnique.exists existsUnique_form)

/-- Property: the form is symmetric. -/
theorem form_symm (x y : PositiveHalf k q C) : form k q C x y = form k q C y x :=
  (form_spec q).1 x y

/-- Value: `(1, 1) = 1`. -/
theorem form_one_one : form k q C 1 1 = 1 :=
  (form_spec q).2.1

/-- Property: `(θ_i x, y) = (x, _i r (y))`. -/
theorem form_theta_mul (i : I) (x y : PositiveHalf k q C) :
    form k q C (theta k q C i * x) y = form k q C x (der k q C i y) :=
  (form_spec q).2.2 i x y

/-- Property: it is the only symmetric form with these properties. -/
theorem eq_form (B : LinearMap.BilinForm k (PositiveHalf k q C)) (hs : ∀ x y, B x y = B y x)
    (h1 : B 1 1 = 1) (h : ∀ i x y, B (theta k q C i * x) y = B x (der k q C i y)) :
    B = form k q C :=
  existsUnique_form.unique ⟨hs, h1, h⟩ (form_spec q)

/-- Value: `(1, y)` is the counit of `y`. -/
theorem form_one (y : PositiveHalf k q C) : form k q C 1 y = counit k q C y := by
  induction y using induction_left with
  | one => rw [form_one_one, map_one]
  | smul c y hy => rw [map_smul, hy, map_smul]
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | theta_mul i y hy =>
    rw [form_symm, form_theta_mul, der_one, map_zero, map_mul, counit, lift_theta, zero_mul]

/-! ### The skew derivation `r_i` -/

/-- Property: the skew derivations `r_i` and `_j r` commute. -/
theorem derRight_der (i j : I) (y : PositiveHalf k q C) :
    derRight k q C i (der k q C j y) = der k q C j (derRight k q C i y) := by
  classical
  induction y using induction_left with
  | one => rw [der_one, derRight_one, map_zero, map_zero]
  | smul c y hy => simp only [map_smul, hy]
  | add x y hx hy => simp only [map_add, hx, hy]
  | theta_mul l y hy =>
    rw [der_theta_mul, map_add, map_smul, derRight_mul_conj, derRight_mul_conj, map_add, hy,
      der_theta_mul, derRight_theta]
    have h : der k q C j ((if l = i then 1 else 0) * conj q i y) =
        ((q ^ C.pairing j l : kˣ) : k) • ((if l = i then 1 else 0) * conj q i (der k q C j y)) := by
      split_ifs with h
      · subst h
        rw [one_mul, one_mul, der_conj]
      · rw [zero_mul, map_zero, zero_mul, smul_zero]
    rw [h, smul_add]
    split_ifs <;> simp
    abel

theorem counit_theta (i : I) : counit k q C (theta k q C i) = 0 :=
  lift_theta ..

theorem counit_conj (i : I) (y : PositiveHalf k q C) :
    counit k q C (conj q i y) = counit k q C y := by
  have h : (counit k q C).comp (conj q i).toAlgHom = counit k q C := hom_ext fun j => by
    change counit k q C (conj q i _) = _
    rw [conj_theta, map_smul, counit_theta, smul_zero]
  exact DFunLike.congr_fun h y

/-- Property: `(x θ_i, y) = (x, r_i (y))`. -/
theorem form_mul_theta (i : I) (x y : PositiveHalf k q C) :
    form k q C (x * theta k q C i) y = form k q C x (derRight k q C i y) := by
  classical
  induction x using induction_left generalizing y with
  | one =>
    rw [one_mul, ← mul_one (theta k q C i), form_theta_mul, form_one, form_one]
    induction y using induction_left with
    | one => rw [der_one, derRight_one]
    | smul c y hy => simp only [map_smul, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
    | theta_mul j y hy =>
      rw [der_theta_mul, derRight_mul_conj, derRight_theta, map_add, map_smul, map_mul, map_add,
        map_mul, map_mul, counit_theta, counit_conj, zero_mul, zero_mul, smul_zero]
      split_ifs <;> simp
  | smul c x hx => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, hx]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx']
  | theta_mul j x hx => rw [mul_assoc, form_theta_mul, hx, form_theta_mul, derRight_der]

/-! ### Weights -/

theorem der_word_of_notMem (i : I) {w : List I} (hi : i ∉ w) :
    der k q C i (w.map (theta k q C)).prod = 0 := by
  induction w with
  | nil => exact der_one q C i
  | cons j w ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.map_cons, List.prod_cons, der_theta_mul, ih hi.2, if_neg (Ne.symm hi.1), mul_zero,
      smul_zero, add_zero]

/-- Property: `_i r` lowers the weight by `α_i`. -/
theorem der_mem_weightSpace (i : I) {ν : I →₀ ℕ} {y : PositiveHalf k q C}
    (hy : y ∈ weightSpace k q C (ν + Finsupp.single i 1)) :
    der k q C i y ∈ weightSpace k q C ν := by
  have h : weightSpace k q C (ν + Finsupp.single i 1) ≤
      (weightSpace k q C ν).comap (der k q C i) := by
    clear hy
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    change der k q C i _ ∈ weightSpace k q C ν
    induction w generalizing ν with
    | nil => simpa using DFunLike.congr_fun hw i
    | cons j w ih =>
      rw [List.map_cons, List.sum_cons] at hw
      rw [List.map_cons, List.prod_cons, der_theta_mul]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · split_ifs with h
        · subst h
          rw [add_comm] at hw
          exact add_right_cancel hw ▸ word_mem_weightSpace q C w
        · exact zero_mem _
      · by_cases hi : i ∈ w
        · classical
          have h1 := ((List.perm_cons_erase hi).map fun j => Finsupp.single j 1).sum_eq
            (M := I →₀ ℕ)
          rw [List.map_cons, List.sum_cons, add_comm] at h1
          rw [h1, ← add_assoc] at hw
          exact add_right_cancel hw ▸ mul_mem_weightSpace q C (theta_mem_weightSpace q C j) (ih h1)
        · rw [der_word_of_notMem q i hi, mul_zero]
          exact zero_mem _
  exact h hy

/-- Property: the weight spaces are orthogonal to each other. -/
theorem form_of_weight_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν) {x y : PositiveHalf k q C}
    (hx : x ∈ weightSpace k q C μ) (hy : y ∈ weightSpace k q C ν) : form k q C x y = 0 := by
  have h0 : ∀ w : List I, (w.map fun i => Finsupp.single i 1).sum = μ →
      form k q C (w.map (theta k q C)).prod y = 0 := by
    intro w hw
    rw [← hw] at h
    clear hw hx
    induction w generalizing ν y with
    | nil =>
      rw [List.map_nil, List.prod_nil, form_one]
      refine (Submodule.span_le (p := LinearMap.ker (counit k q C).toLinearMap)).mpr ?_ hy
      rintro _ ⟨w, rfl, rfl⟩
      cases w with
      | nil => exact (h rfl).elim
      | cons i w =>
        change counit k q C _ = 0
        rw [List.map_cons, List.prod_cons, map_mul, counit_theta, zero_mul]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, form_theta_mul]
      by_cases hi : Finsupp.single i 1 ≤ ν
      · refine ih (ν := ν - Finsupp.single i 1)
          (der_mem_weightSpace q i (by rwa [tsub_add_cancel_of_le hi])) fun h' => h ?_
        rw [List.map_cons, List.sum_cons, h', add_tsub_cancel_of_le hi]
      · have h1 : der k q C i y = 0 := by
          refine (Submodule.span_le (p := LinearMap.ker (der k q C i))).mpr ?_ hy
          rintro _ ⟨w', rfl, rfl⟩
          refine der_word_of_notMem q i fun hi' => hi ?_
          classical
          rw [((List.perm_cons_erase hi').map fun j => Finsupp.single j 1).sum_eq (M := I →₀ ℕ),
            List.map_cons, List.sum_cons]
          exact self_le_add_right _ _
        rw [h1, map_zero]
  refine (Submodule.span_le (p := LinearMap.ker ((form k q C).flip y))).mpr ?_ hx
  rintro _ ⟨w, hw, rfl⟩
  exact h0 w hw

/-! ### Values -/

open Classical in
/-- Value: the generators are orthonormal. -/
theorem form_theta_theta (i j : I) :
    form k q C (theta k q C i) (theta k q C j) = if j = i then 1 else 0 := by
  rw [← mul_one (theta k q C i), form_theta_mul, der_theta]
  split_ifs
  · exact form_one_one q
  · exact map_zero _

theorem der_theta_pow (i : I) (n : ℕ) :
    der k q C i (theta k q C i ^ (n + 1)) =
      (∑ s ∈ Finset.range (n + 1), ((q ^ (2 * C.d i * s) : kˣ) : k)) • theta k q C i ^ n := by
  classical
  induction n with
  | zero => simp [der_theta]
  | succ n ih =>
    rw [pow_succ', der_theta_mul, if_pos rfl, ih, mul_smul_comm, ← pow_succ', smul_smul,
      Finset.sum_range_succ' _ (n + 1), add_smul, add_comm, Finset.mul_sum]
    have hp : q ^ C.pairing i i = q ^ (2 * C.d i) := by
      rw [CartanDatum.pairing, C.cartan_diag, mul_comm, ← zpow_natCast]
      norm_cast
    congr 2
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hp, ← Units.val_mul, ← pow_add, mul_add_one, add_comm]
    · simp

/-- Value: the squares of the norms of the powers of a generator are the products of the numbers
`1 + q_i² + ⋯ + q_i ^ (2 n)`. -/
theorem form_theta_pow (i : I) (n : ℕ) :
    form k q C (theta k q C i ^ (n + 1)) (theta k q C i ^ (n + 1)) =
      (∑ s ∈ Finset.range (n + 1), ((q ^ (2 * C.d i * s) : kˣ) : k)) *
        form k q C (theta k q C i ^ n) (theta k q C i ^ n) := by
  nth_rw 1 [pow_succ']
  rw [form_theta_mul, der_theta_pow, map_smul, smul_eq_mul]

/-- Non-example: if `q_i² = -1` the square of `θ_i` is orthogonal to everything. -/
theorem form_theta_sq_eq_zero {i : I} (hq : 1 + ((q ^ (2 * C.d i) : kˣ) : k) = 0) :
    form k q C (theta k q C i ^ 2) = 0 := by
  classical
  have h : der k q C i (theta k q C i ^ 2) = 0 := by
    rw [der_theta_pow, Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero,
      Units.val_one, mul_one, hq, zero_smul]
  refine LinearMap.ext fun y => (?_ : form k q C (theta k q C i ^ 2) y = 0)
  induction y using induction_left with
  | one => rw [pow_two, form_theta_mul, der_one, map_zero]
  | smul c y hy => rw [map_smul, hy, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | theta_mul j y hy =>
    rw [form_symm, form_theta_mul]
    by_cases hj : j = i
    · rw [hj, h, map_zero]
    · simp [pow_two, der_theta_mul, der_theta, Ne.symm hj]

/-- Example: in type `A₂` the products `θ_0 θ_1` and `θ_1 θ_0` have norm `1`, and the value of the
form on the two of them is `q⁻¹`. -/
theorem typeA_two_form :
    form k q (CartanDatum.typeA 2) (theta _ _ _ 0 * theta _ _ _ 1)
        (theta _ _ _ 0 * theta _ _ _ 1) = 1 ∧
      form k q (CartanDatum.typeA 2) (theta _ _ _ 0 * theta _ _ _ 1)
        (theta _ _ _ 1 * theta _ _ _ 0) = ((q⁻¹ : kˣ) : k) := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rw [form_theta_mul, der_theta_mul, der_theta, if_pos rfl, if_neg h1, mul_zero, smul_zero,
      add_zero, form_theta_theta, if_pos rfl]
  · rw [form_theta_mul, der_theta_mul, der_theta, if_pos rfl, if_neg h1, hp, mul_one, zero_add,
      map_smul, form_theta_theta, if_pos rfl, smul_eq_mul, mul_one, zpow_neg_one]

/-! ### Lusztig's form -/

/-- Link: over `ℚ(q)`, at the parameter `q⁻¹`, Lusztig's form on the algebra `f` is this form with a
factor `(1 - q_i²)⁻¹` for every letter `θ_i`. -/
theorem lusztigForm_toLusztig (w : List I) (y : PositiveHalf (RatFunc ℚ) _ C) :
    LusztigAlgebraB.form C (toLusztig C (w.map (theta _ _ C)).prod) (toLusztig C y) =
      (w.map fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹).prod *
        form _ _ C (w.map (theta _ _ C)).prod y := by
  have ht : ∀ i, toLusztig C (theta _ _ C i) = LusztigAlgebraB.theta C i := fun i => lift_theta ..
  induction w generalizing y with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, one_mul, map_one (toLusztig C),
      form_one]
    induction y using induction_left with
    | one => rw [map_one (toLusztig C), LusztigAlgebraB.form_one_one, map_one]
    | smul c y hy => rw [map_smul, map_smul, hy, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | theta_mul i y hy =>
      rw [map_mul, ht, LusztigAlgebraB.form_symm, LusztigAlgebraB.form_theta_mul,
        LusztigAlgebraB.der_one, map_zero, mul_zero, map_mul, counit_theta, zero_mul]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ht, LusztigAlgebraB.form_theta_mul, ← toLusztig_der,
      ih, form_theta_mul, List.map_cons, List.prod_cons, mul_assoc]

end Published3.QuantumGroup.PositiveHalfFormSanity

end
