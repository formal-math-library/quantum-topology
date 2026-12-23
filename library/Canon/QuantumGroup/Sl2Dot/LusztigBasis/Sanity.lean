import Canon.QuantumGroup.Sl2Dot.LusztigBasis
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic
import Canon.Lemmas.QuantumGroup.Sl2Dot.Span
import Canon.Lemmas.QuantumGroup.Sl2Dot.Weights

/-!
# Lusztig's canonical basis of `U̇(sl₂)` as a set of elements of `U̇`: tests

The tests are written with the elements `Udot.of u n v = u 1_n v` of `U̇`.

* Link: the set is the image in `U̇` of `QuantumGroup.Sl2Dot.canonicalBasis`, the canonical basis
  as a subset of the integral form.
* Other description: the `E^(a) F^(b) 1_m` with `m ≤ b - a` and the `F^(b) E^(a) 1_m` with
  `m ≥ b - a`.
* The boundary case: `E^(a) 1_{-a-b} F^(b) = F^(b) 1_{a+b} E^(a)`.
* Members: every idempotent `1_n`, every `E^(a) 1_n` and every `F^(b) 1_n`; `E 1_{-2} F` and
  `F 1_2 E`.
* Non-members: zero; `E F 1_1`, which is the sum of the members `F E 1_1` and `1_1`; the ordinary
  power `E² 1_{-2}`, which is `[2]` times the member `E^(2) 1_{-2}`; a multiple `c x` of a member
  `x` is a member only for `c = 1`.
* The set is a basis of `U̇` over `ℚ(q)`, it lies in the integral form and spans it over
  `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup.IdempotentedSl2

namespace LusztigBasisSanity

open QuantumGroup.Sl2Dot

/-- Membership in terms of the elements `u 1_n v` of `U̇`. -/
theorem mem_lusztigBasis_iff (x : Udot) :
    x ∈ lusztigBasis ↔ ∃ a b n : ℕ, a + b ≤ n ∧
      (x = Udot.of (dividedPowerB qUnit E a) (-(n : ℤ)) (dividedPowerB qUnit F b) ∨
        x = Udot.of (dividedPowerB qUnit F b) (n : ℤ) (dividedPowerB qUnit E a)) := by
  constructor
  · rintro ⟨a, b, n, h, hx | hx⟩
    · exact ⟨a, b, n, h, Or.inl (Udot.ext (by rw [hx, Udot.incl_of]))⟩
    · exact ⟨a, b, n, h, Or.inr (Udot.ext (by rw [hx, Udot.incl_of]))⟩
  · rintro ⟨a, b, n, h, rfl | rfl⟩
    · exact ⟨a, b, n, h, Or.inl (Udot.incl_of _ _ _)⟩
    · exact ⟨a, b, n, h, Or.inr (Udot.incl_of _ _ _)⟩

/-- The description with the idempotent on the right: the set consists of the elements
`E^(a) F^(b) 1_m` with `m ≤ b - a` and of the elements `F^(b) E^(a) 1_m` with `m ≥ b - a`, for
natural numbers `a`, `b` and integers `m`. -/
theorem mem_lusztigBasis_iff_right (x : Udot) :
    x ∈ lusztigBasis ↔
      (∃ (a b : ℕ) (m : ℤ), m ≤ (b : ℤ) - a ∧
        x = Udot.of (dividedPowerB qUnit E a * dividedPowerB qUnit F b) m 1) ∨
      (∃ (a b : ℕ) (m : ℤ), m ≥ (b : ℤ) - a ∧
        x = Udot.of (dividedPowerB qUnit F b * dividedPowerB qUnit E a) m 1) := by
  constructor
  · rintro ⟨a, b, n, h, hx | hx⟩
    · refine Or.inl ⟨a, b, -(n : ℤ) + 2 * b, by omega, Udot.ext ?_⟩
      rw [hx, Udot.incl_of, mul_one, divPow_E_mul_idem_mul_divPow_F]
    · refine Or.inr ⟨a, b, (n : ℤ) - 2 * a, by omega, Udot.ext ?_⟩
      rw [hx, Udot.incl_of, mul_one, divPow_F_mul_idem_mul_divPow_E]
  · rintro (⟨a, b, m, h, rfl⟩ | ⟨a, b, m, h, rfl⟩)
    · refine ⟨a, b, (2 * (b : ℤ) - m).toNat, by omega, Or.inl ?_⟩
      rw [Udot.incl_of, mul_one, divPow_E_mul_idem_mul_divPow_F]
      congr 2
      omega
    · refine ⟨a, b, (m + 2 * (a : ℤ)).toNat, by omega, Or.inr ?_⟩
      rw [Udot.incl_of, mul_one, divPow_F_mul_idem_mul_divPow_E]
      congr 2
      omega

/-- Link with the canonical basis as a subset of the integral form: the set is its image under
the inclusion of the integral form into `U̇`. -/
theorem lusztigBasis_eq_image_canonicalBasis :
    lusztigBasis = (fun x : integralForm => (x : Udot)) '' canonicalBasis := by
  ext x
  rw [mem_lusztigBasis_iff_right]
  constructor
  · rintro (⟨a, b, m, h, rfl⟩ | ⟨a, b, m, h, rfl⟩)
    · exact ⟨divEF a b m, Or.inl ⟨a, b, m, h, Udot.incl_coe_divEF a b m⟩,
        Udot.ext (by rw [Udot.incl_coe_divEF, Udot.incl_of, mul_one])⟩
    · exact ⟨divFE a b m, Or.inr ⟨a, b, m, h, Udot.incl_coe_divFE a b m⟩,
        Udot.ext (by rw [Udot.incl_coe_divFE, Udot.incl_of, mul_one])⟩
  · rintro ⟨y, hy | hy, rfl⟩
    · obtain ⟨a, b, m, h, hy⟩ := hy
      exact Or.inl ⟨a, b, m, h, Udot.ext (by rw [hy, Udot.incl_of, mul_one])⟩
    · obtain ⟨a, b, m, h, hy⟩ := hy
      exact Or.inr ⟨a, b, m, h, Udot.ext (by rw [hy, Udot.incl_of, mul_one])⟩

/-- The boundary case `n = a + b`: the two expressions give the same element,
`E^(a) 1_{-a-b} F^(b) = F^(b) 1_{a+b} E^(a)`. -/
theorem of_boundary (a b : ℕ) :
    Udot.of (dividedPowerB qUnit E a) (-((a + b : ℕ) : ℤ)) (dividedPowerB qUnit F b) =
      Udot.of (dividedPowerB qUnit F b) ((a + b : ℕ) : ℤ) (dividedPowerB qUnit E a) := by
  have hq : ∀ i : ℕ, qNum q ((i : ℤ) + 1) ≠ 0 := fun i => qNum_q_ne_zero (by omega)
  apply Udot.ext
  rw [Udot.incl_of, Udot.incl_of, divPow_E_mul_idem_mul_divPow_F, divPow_F_mul_idem_mul_divPow_E]
  have h1 : -((a + b : ℕ) : ℤ) + 2 * b = (b : ℤ) - a := by push_cast; ring
  have h2 : ((a + b : ℕ) : ℤ) - 2 * a = (b : ℤ) - a := by push_cast; ring
  rw [h1, h2, divPow_eq, divPow_eq]
  exact rels.divPow_e_mul_divPow_f_mul_p_sub q_ne_zero q_sub_inv_ne_zero hq a b

/-- Every idempotent `1_n` is a member. -/
theorem idem_mem (n : ℤ) : Udot.of 1 n 1 ∈ lusztigBasis := by
  rw [mem_lusztigBasis_iff_right]
  rcases le_total n 0 with h | h
  · exact Or.inl ⟨0, 0, n, by simpa using h, by rw [divPow_zero, divPow_zero, one_mul]⟩
  · exact Or.inr ⟨0, 0, n, by simpa using h, by rw [divPow_zero, divPow_zero, one_mul]⟩

/-- Every `E^(a) 1_n` is a member. -/
theorem divPow_E_idem_mem (a : ℕ) (n : ℤ) :
    Udot.of (dividedPowerB qUnit E a) n 1 ∈ lusztigBasis := by
  rw [mem_lusztigBasis_iff_right]
  rcases le_total n (-(a : ℤ)) with h | h
  · exact Or.inl ⟨a, 0, n, by simpa using h, by rw [divPow_zero, mul_one]⟩
  · exact Or.inr ⟨a, 0, n, by simpa using h, by rw [divPow_zero, one_mul]⟩

/-- Every `F^(b) 1_n` is a member. -/
theorem divPow_F_idem_mem (b : ℕ) (n : ℤ) :
    Udot.of (dividedPowerB qUnit F b) n 1 ∈ lusztigBasis := by
  rw [mem_lusztigBasis_iff_right]
  rcases le_total n (b : ℤ) with h | h
  · exact Or.inl ⟨0, b, n, by simpa using h, by rw [divPow_zero, one_mul]⟩
  · exact Or.inr ⟨0, b, n, by simpa using h, by rw [divPow_zero, mul_one]⟩

/-- Example of the first kind: `E 1_{-2} F`, with `a = b = 1` and `n = 2`. -/
theorem E_idem_F_mem : Udot.of E (-2) F ∈ lusztigBasis := by
  rw [mem_lusztigBasis_iff]
  exact ⟨1, 1, 2, le_refl _, Or.inl (by rw [divPow_one, divPow_one]; rfl)⟩

/-- Example of the second kind: `F 1_2 E`, with `a = b = 1` and `n = 2`; by the boundary case it
is the same element as `E 1_{-2} F`. -/
theorem F_idem_E_mem : Udot.of F 2 E ∈ lusztigBasis ∧ Udot.of F 2 E = Udot.of E (-2) F := by
  have h := of_boundary 1 1
  rw [divPow_one, divPow_one] at h
  exact ⟨(mem_lusztigBasis_iff _).2 ⟨1, 1, 2, le_refl _,
    Or.inr (by rw [divPow_one, divPow_one]; rfl)⟩, h.symm⟩

/-- In `Uext` the set is the range of the family that lists the canonical basis without
repetition. -/
theorem image_incl_lusztigBasis :
    (Udot.incl : Udot → Uext) '' lusztigBasis = Set.range canonicalFamily := by
  rw [lusztigBasis_eq_image_canonicalBasis]
  exact image_incl_canonicalBasis

/-- A multiple `c x` of a member `x` is a member only for `c = 1`. -/
theorem eq_one_of_smul_mem {x : Udot} (hx : x ∈ lusztigBasis) {c : RatFunc ℚ}
    (hc : c • x ∈ lusztigBasis) : c = 1 := by
  have h1 : Udot.incl x ∈ Set.range canonicalFamily := by
    rw [← image_incl_lusztigBasis]
    exact ⟨x, hx, rfl⟩
  have h2 : Udot.incl (c • x) ∈ Set.range canonicalFamily := by
    rw [← image_incl_lusztigBasis]
    exact ⟨c • x, hc, rfl⟩
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  rw [map_smul, ← hi] at hj
  by_contra hne
  by_cases hij : j = i
  · rw [hij] at hj
    have h3 : (1 - c) • canonicalFamily i = 0 := by
      rw [sub_smul (1 : RatFunc ℚ) c (canonicalFamily i), one_smul]
      exact sub_eq_zero.2 hj
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact hne (sub_eq_zero.1 h4).symm
    · exact linearIndependent_canonicalFamily.ne_zero i h4
  · have h3 : canonicalFamily j ∈ Submodule.span (RatFunc ℚ) (canonicalFamily '' {i}) := by
      rw [hj, Set.image_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact linearIndependent_canonicalFamily.notMem_span_image (s := {i}) hij h3

/-- Zero is not a member. -/
theorem zero_notMem : (0 : Udot) ∉ lusztigBasis := by
  intro h
  have h1 : Udot.incl (0 : Udot) ∈ Set.range canonicalFamily := by
    rw [← image_incl_lusztigBasis]
    exact ⟨0, h, rfl⟩
  obtain ⟨i, hi⟩ := h1
  rw [map_zero] at hi
  exact linearIndependent_canonicalFamily.ne_zero i hi

/-- `E F 1_1` is not a member: it is the sum of the two members `F E 1_1` and `1_1`. -/
theorem E_mul_F_idem_one_notMem : Udot.of (E * F) 1 1 ∉ lusztigBasis := by
  intro h
  have h1 : Udot.incl (Udot.of (E * F) 1 1) ∈ Set.range canonicalFamily := by
    rw [← image_incl_lusztigBasis]
    exact ⟨_, h, rfl⟩
  obtain ⟨k, hk⟩ := h1
  have hi : canonicalFamily (1, 1, 1) = F * E * idem 1 := by
    rw [canonicalFamily, if_neg (by norm_num), divPow_one, divPow_one]
  have hj : canonicalFamily (0, 0, 1) = idem 1 := by
    rw [canonicalFamily, if_neg (by norm_num), divPow_zero, divPow_zero, one_mul, one_mul]
  have hsum : canonicalFamily k = canonicalFamily (1, 1, 1) + canonicalFamily (0, 0, 1) := by
    rw [hk, hi, hj, Udot.incl_of, mul_one, rels.e_mul_f_mul_p q_ne_zero, qNum_one q_sub_inv_ne_zero,
      one_smul]
  have hne : ((1, 1, 1) : ℕ × ℕ × ℤ) ≠ (0, 0, 1) := by decide
  by_cases h1 : k = (1, 1, 1)
  · rw [h1] at hsum
    exact linearIndependent_canonicalFamily.ne_zero (0, 0, 1) (by
      have := hsum
      rwa [left_eq_add] at this)
  · by_cases h2 : k = (0, 0, 1)
    · rw [h2] at hsum
      exact linearIndependent_canonicalFamily.ne_zero (1, 1, 1) (by
        have := hsum
        rwa [right_eq_add] at this)
    · have h3 : canonicalFamily k ∈
          Submodule.span (RatFunc ℚ) (canonicalFamily '' {(1, 1, 1), (0, 0, 1)}) := by
        rw [hsum]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩)
          (Submodule.subset_span ⟨_, Or.inr rfl, rfl⟩)
      exact linearIndependent_canonicalFamily.notMem_span_image
        (s := {(1, 1, 1), (0, 0, 1)}) (by
          intro hmem
          rcases hmem with hmem | hmem
          · exact h1 hmem
          · exact h2 hmem) h3

/-- The quantum integer `[2] = q + q⁻¹` is not `1`. -/
theorem q_add_inv_ne_one : q + q⁻¹ ≠ 1 := by
  intro h
  have h1 : q ^ 2 + 1 = q := by
    have h2 : (q + q⁻¹) * q = 1 * q := by rw [h]
    rw [add_mul, inv_mul_cancel₀ q_ne_zero, one_mul] at h2
    rw [pow_two]
    exact h2
  have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2 + 1) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := by
    rw [map_add, map_pow, map_one, RatFunc.algebraMap_X]
    exact h1
  have h4 := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h3)
  simp at h4

/-- The ordinary power `E² 1_{-2}` is not a member: it is `[2]` times the member
`E^(2) 1_{-2}`. -/
theorem E_sq_idem_notMem : Udot.of (E ^ 2) (-2) 1 ∉ lusztigBasis := by
  intro h
  have h1 : Udot.of (E ^ 2) (-2) 1 = (q + q⁻¹) • Udot.of (dividedPowerB qUnit E 2) (-2) 1 := by
    apply Udot.ext
    rw [map_smul, Udot.incl_of, Udot.incl_of, divPow_eq, qFact_two q_ne_zero q_sub_inv_ne_zero,
      smul_mul_assoc, smul_mul_assoc, smul_smul, mul_inv_cancel₀, one_smul]
    intro h0
    exact qFact_q_ne_zero 2 (by rw [qFact_two q_ne_zero q_sub_inv_ne_zero]; exact h0)
  rw [h1] at h
  exact q_add_inv_ne_one (eq_one_of_smul_mem (divPow_E_idem_mem 2 (-2)) h)

/-- The set is linearly independent over `ℚ(q)`. -/
theorem linearIndepOn_lusztigBasis : LinearIndepOn (RatFunc ℚ) id lusztigBasis := by
  rw [lusztigBasis_eq_image_canonicalBasis]
  exact linearIndepOn_canonicalBasis.id_image

/-- The set spans `U̇` over `ℚ(q)`; with the linear independence, it is a basis of `U̇`. -/
theorem span_lusztigBasis : Submodule.span (RatFunc ℚ) lusztigBasis = ⊤ := by
  rw [lusztigBasis_eq_image_canonicalBasis]
  exact span_canonicalBasis

/-- The set is a basis of `U̇` over `ℚ(q)`. -/
theorem exists_basis_lusztigBasis :
    ∃ B : Module.Basis lusztigBasis (RatFunc ℚ) Udot, ∀ x : lusztigBasis, B x = (x : Udot) := by
  have hli : LinearIndependent (RatFunc ℚ) (fun x : lusztigBasis => (x : Udot)) :=
    linearIndepOn_lusztigBasis
  have hsp : ⊤ ≤ Submodule.span (RatFunc ℚ) (Set.range fun x : lusztigBasis => (x : Udot)) := by
    rw [Subtype.range_coe]
    exact span_lusztigBasis.ge
  exact ⟨Module.Basis.mk hli hsp, fun x => by rw [Module.Basis.mk_apply]⟩

/-- The set lies in the integral form, which it spans over `ℤ[q, q⁻¹]`, the subring of `ℚ(q)`
generated by `q` and `q⁻¹`. -/
theorem coe_integralForm_eq_span_lusztigBasis :
    (integralForm : Set Udot) = Submodule.span (Subring.closure {q, q⁻¹}) lusztigBasis := by
  rw [lusztigBasis_eq_image_canonicalBasis]
  exact coe_integralForm_eq_span_canonicalBasis

end LusztigBasisSanity

end QuantumGroup.IdempotentedSl2
