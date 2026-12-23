import Canon.Other.Proofs.Lemmas.Subfactor.GraphSequence

/-!
# Counting dimensions of corners

The dimension of a finite dimensional ⋆-algebra is the sum of those of the corners of a partition
of the unit. So an upper bound for it, met by non-zero corners, makes these corners exact: a corner
of dimension one is scalar and its projection minimal, and one of dimension zero is trivial.

## Main results

* `Canon.Subfactor.finrank_cornerSubspace_add_add_self`
* `Canon.Subfactor.isMinimalProjection_of_finrank_eq_one`
* `Canon.Subfactor.corners_two`, `corners_three`, `finrank_cornerSubspace_le_three`,
  `corners_of_le_three`: the exact corners under bounds `2`, `5`, `15` and `3`.
-/

noncomputable section

open Module

namespace Canon.Subfactor

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] {p q r x : B}

omit [StarRing B] in
theorem cornerSubspace_one_one : cornerSubspace (1 : B) 1 = ⊤ :=
  eq_top_iff.2 fun x _ => mem_cornerSubspace_iff.2 ⟨x, by simp⟩

variable [FiniteDimensional ℂ B]

omit [StarRing B] in
theorem one_le_finrank_cornerSubspace (hx : p * x * q ≠ 0) :
    1 ≤ finrank ℂ (cornerSubspace p q) :=
  Submodule.one_le_finrank_iff.2 fun h => hx ((Submodule.mem_bot ℂ).1
    (h ▸ mem_cornerSubspace_iff.2 ⟨x, (mul_assoc p x q).symm⟩))

omit [StarRing B] in
theorem mul_mul_eq_zero_of_finrank_eq_zero (h : finrank ℂ (cornerSubspace p q) = 0) (x : B) :
    p * x * q = 0 := by
  by_contra hx
  exact absurd (one_le_finrank_cornerSubspace hx) (by omega)

omit [FiniteDimensional ℂ B] in
/-- A corner of dimension one consists of scalars. -/
theorem exists_mul_mul_eq_smul_of_finrank_eq_one (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (h : finrank ℂ (cornerSubspace p p) = 1) (x : B) : ∃ c : ℂ, p * x * p = c • p := by
  have hmem : p ∈ cornerSubspace p p :=
    mem_cornerSubspace_iff.2 ⟨1, by rw [one_mul, hp.isIdempotentElem.eq]⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨p, hmem⟩ : cornerSubspace p p)
    fun h0 => hp0 (congrArg Subtype.val h0)).1 h
    ⟨p * x * p, mem_cornerSubspace_iff.2 ⟨x, (mul_assoc p x p).symm⟩⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

omit [FiniteDimensional ℂ B] in
/-- A projection with a corner of dimension one is minimal. -/
theorem isMinimalProjection_of_finrank_eq_one (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (h : finrank ℂ (cornerSubspace p p) = 1) : IsMinimalProjection p := by
  refine ⟨hp, hp0, fun q hq hqp => ?_⟩
  have hpq : p * q = q := (mul_eq_right_iff_mul_eq_left hp hq).2 hqp
  obtain ⟨c, hc⟩ := exists_mul_mul_eq_smul_of_finrank_eq_one hp hp0 h q
  rw [hpq, hqp] at hc
  have h2 := hq.isIdempotentElem.eq
  rw [hc, smul_mul_smul_comm, hp.isIdempotentElem.eq] at h2
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Or.inl (by rw [hc, zero_smul])
  · have h3 : c * c = c := smul_left_injective ℂ hp0 h2
    exact Or.inr (by rw [hc, mul_left_cancel₀ hc0 (h3.trans (mul_one c).symm), one_smul])

variable [StarModule ℂ B]

/-- Corners add along an orthogonal sum on the right. -/
theorem finrank_cornerSubspace_add_right (hq : IsStarProjection q) (hr : IsStarProjection r)
    (h : q * r = 0) (hp : IsStarProjection p) :
    finrank ℂ (cornerSubspace p (q + r)) =
      finrank ℂ (cornerSubspace p q) + finrank ℂ (cornerSubspace p r) := by
  rw [IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hp (hq.add hr h),
    finrank_cornerSubspace_add hq hr h hp,
    IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hq hp,
    IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hp]

/-- The corner of a sum of three orthogonal projections. -/
theorem finrank_cornerSubspace_add_add_self (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpq : p * q = 0) (hpr : p * r = 0) (hqr : q * r = 0) :
    finrank ℂ (cornerSubspace (p + q + r) (p + q + r)) =
      finrank ℂ (cornerSubspace p p) + finrank ℂ (cornerSubspace q q) +
        finrank ℂ (cornerSubspace r r) + 2 * (finrank ℂ (cornerSubspace p q) +
          finrank ℂ (cornerSubspace p r) + finrank ℂ (cornerSubspace q r)) := by
  have hs := hp.add hq hpq
  have hsr : (p + q) * r = 0 := by rw [add_mul, hpr, hqr, add_zero]
  have comm : ∀ {a b : B}, IsStarProjection a → IsStarProjection b →
      finrank ℂ (cornerSubspace a b) = finrank ℂ (cornerSubspace b a) := fun ha hb =>
    IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) ha hb
  rw [finrank_cornerSubspace_add hs hr hsr (hs.add hr hsr),
    finrank_cornerSubspace_add hp hq hpq (hs.add hr hsr),
    finrank_cornerSubspace_add_right hs hr hsr hp, finrank_cornerSubspace_add_right hp hq hpq hp,
    finrank_cornerSubspace_add_right hs hr hsr hq, finrank_cornerSubspace_add_right hp hq hpq hq,
    finrank_cornerSubspace_add_right hs hr hsr hr, finrank_cornerSubspace_add_right hp hq hpq hr,
    comm hq hp, comm hr hp, comm hr hq]
  ring

/-- Two non-zero parts of the unit in dimension at most two have scalar corners and do not meet. -/
theorem corners_two (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0)
    (hsum : p + q = 1) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hd : finrank ℂ B ≤ 2) :
    (∀ x, ∃ c : ℂ, p * x * p = c • p) ∧ ∀ x, p * x * q = 0 := by
  have h := finrank_cornerSubspace_add hp hq hpq (hp.add hq hpq)
  rw [finrank_cornerSubspace_add_right hp hq hpq hp, finrank_cornerSubspace_add_right hp hq hpq hq,
    hsum, cornerSubspace_one_one, finrank_top] at h
  have l1 := one_le_finrank_cornerSubspace (p := p) (q := p) (x := 1)
    (by rwa [mul_one, hp.isIdempotentElem.eq])
  have l2 := one_le_finrank_cornerSubspace (p := q) (q := q) (x := 1)
    (by rwa [mul_one, hq.isIdempotentElem.eq])
  exact ⟨exists_mul_mul_eq_smul_of_finrank_eq_one hp hp0 (by omega),
    mul_mul_eq_zero_of_finrank_eq_zero (by omega)⟩

/-- Three parts of the unit in dimension at most five, the first two of which meet: they are
minimal, the third meets neither, and the corners with the unit are one and two. -/
theorem corners_three (hp : IsStarProjection p) (hq : IsStarProjection q) (hr : IsStarProjection r)
    (hpq : p * q = 0) (hpr : p * r = 0) (hqr : q * r = 0) (hsum : p + q + r = 1) (hr0 : r ≠ 0)
    (hmeet : p * x * q ≠ 0) (hd : finrank ℂ B ≤ 5) :
    IsMinimalProjection p ∧ IsMinimalProjection q ∧ (∀ a, ∃ c : ℂ, r * a * r = c • r) ∧
      (∀ a, r * a * p = 0) ∧ finrank ℂ (cornerSubspace r (1 : B)) = 1 ∧
      finrank ℂ (cornerSubspace p (1 : B)) = 2 := by
  have hp0 : p ≠ 0 := fun h0 => hmeet (by rw [h0, zero_mul, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hmeet (by rw [h0, mul_zero])
  have h := finrank_cornerSubspace_add_add_self hp hq hr hpq hpr hqr
  rw [hsum, cornerSubspace_one_one, finrank_top] at h
  have l1 := one_le_finrank_cornerSubspace (p := p) (q := p) (x := 1)
    (by rwa [mul_one, hp.isIdempotentElem.eq])
  have l2 := one_le_finrank_cornerSubspace (p := q) (q := q) (x := 1)
    (by rwa [mul_one, hq.isIdempotentElem.eq])
  have l3 := one_le_finrank_cornerSubspace (p := r) (q := r) (x := 1)
    (by rwa [mul_one, hr.isIdempotentElem.eq])
  have l4 := one_le_finrank_cornerSubspace hmeet
  have hpq' := hp.add hq hpq
  have hr' : (p + q) * r = 0 := by rw [add_mul, hpr, hqr, add_zero]
  have c1 := finrank_cornerSubspace_add_right hpq' hr hr' hr
  have c2 := finrank_cornerSubspace_add_right hp hq hpq hr
  have c3 := finrank_cornerSubspace_add_right hpq' hr hr' hp
  have c4 := finrank_cornerSubspace_add_right hp hq hpq hp
  have c5 := IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hp
  have c6 := IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hq
  rw [hsum] at c1 c3
  exact ⟨isMinimalProjection_of_finrank_eq_one hp hp0 (by omega),
    isMinimalProjection_of_finrank_eq_one hq hq0 (by omega),
    exists_mul_mul_eq_smul_of_finrank_eq_one hr hr0 (by omega),
    mul_mul_eq_zero_of_finrank_eq_zero (by omega), by omega, by omega⟩

/-- A part of the unit of dimension at most fifteen whose other two parts take twelve. -/
theorem finrank_cornerSubspace_le_three (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpq : p * q = 0) (hpr : p * r = 0) (hqr : q * r = 0)
    (hsum : p + q + r = 1) (h11 : finrank ℂ (cornerSubspace p p) = 2)
    (h22 : finrank ℂ (cornerSubspace q q) = 2) (h12 : finrank ℂ (cornerSubspace p q) = 2)
    (h31 : finrank ℂ (cornerSubspace r p) = 1) (h32 : finrank ℂ (cornerSubspace r q) = 1)
    (hd : finrank ℂ B ≤ 15) : finrank ℂ (cornerSubspace r r) ≤ 3 := by
  have h := finrank_cornerSubspace_add_add_self hp hq hr hpq hpr hqr
  rw [hsum, cornerSubspace_one_one, finrank_top] at h
  have c1 := IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hp
  have c2 := IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hq
  omega

/-- Three non-zero parts of a projection with a corner of dimension at most three are minimal and
do not meet; one that alone meets `f` takes all of a corner of dimension one with `f`. -/
theorem corners_of_le_three {f Q : B} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hf : IsStarProjection f) (hpq : p * q = 0) (hpr : p * r = 0)
    (hqr : q * r = 0) (hsum : p + q + r = Q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hmeet : p * x * f ≠ 0) (hQ : finrank ℂ (cornerSubspace Q Q) ≤ 3)
    (hQf : finrank ℂ (cornerSubspace Q f) = 1) :
    (∀ a, ∃ c : ℂ, q * a * q = c • q) ∧ (∀ a, ∃ c : ℂ, r * a * r = c • r) ∧
      (∀ a, q * a * r = 0) ∧ (∀ a, r * a * q = 0) ∧ ∀ a, r * a * f = 0 := by
  have h := finrank_cornerSubspace_add_add_self hp hq hr hpq hpr hqr
  have h' := finrank_cornerSubspace_add (hp.add hq hpq) hr
    (by rw [add_mul, hpr, hqr, add_zero]) hf
  rw [finrank_cornerSubspace_add hp hq hpq hf] at h'
  rw [hsum] at h h'
  have l1 := one_le_finrank_cornerSubspace (p := p) (q := p) (x := 1)
    (by rwa [mul_one, hp.isIdempotentElem.eq])
  have l2 := one_le_finrank_cornerSubspace (p := q) (q := q) (x := 1)
    (by rwa [mul_one, hq.isIdempotentElem.eq])
  have l3 := one_le_finrank_cornerSubspace (p := r) (q := r) (x := 1)
    (by rwa [mul_one, hr.isIdempotentElem.eq])
  have l4 := one_le_finrank_cornerSubspace hmeet
  have c1 := IsRowData.finrank_cornerSubspace_comm (A := fun _ : ℕ => B) (k := 0) hr hq
  exact ⟨exists_mul_mul_eq_smul_of_finrank_eq_one hq hq0 (by omega),
    exists_mul_mul_eq_smul_of_finrank_eq_one hr hr0 (by omega),
    mul_mul_eq_zero_of_finrank_eq_zero (by omega), mul_mul_eq_zero_of_finrank_eq_zero (by omega),
    mul_mul_eq_zero_of_finrank_eq_zero (by omega)⟩

end Canon.Subfactor

end
