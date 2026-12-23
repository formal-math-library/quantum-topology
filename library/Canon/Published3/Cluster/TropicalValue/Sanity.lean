import Canon.Lemmas.FockGoncharov.PositiveValue
import Canon.Lemmas.Links3.Cluster.TropicalValue
import Canon.Published3.Cluster.TropicalValue
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Tests for tropical values

The tropical value at a point is a homomorphism of semifields from the positive rational functions
to the integers with minimum and sum, and every such homomorphism is the value at a point. At a
basis vector it is the order of vanishing along a coordinate hyperplane. With maximum in place of
minimum one gets the value at the opposite point with the opposite sign.
-/

namespace Published3.Cluster

open MvPolynomial

variable {ι k : Type*} [Field k] [CharZero k]

/-- The value is unique, and it takes the coordinates of the point at the variables, sums at
products, minima at sums and negatives at inverses. -/
theorem hasTropicalValue_rules (n : ι → ℤ) {f g : FractionRing (MvPolynomial ι k)} {s t : ℤ}
    (hf : HasTropicalValue n f t) (hg : HasTropicalValue n g s) :
    (∀ t', HasTropicalValue n f t' → t' = t) ∧ HasTropicalValue n (f * g) (t + s) ∧
      HasTropicalValue n (f + g) (min t s) ∧ HasTropicalValue n f⁻¹ (-t) ∧
      ∀ i, HasTropicalValue n (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X i))
        (n i) :=
  ⟨fun _ h => h.unique hf, hf.mul hg, hf.add hg, hf.inv, hasTropicalValue_X n⟩

/-- A function with a value at one tropical point has a value at every tropical point: it is a
positive rational function. -/
theorem exists_hasTropicalValue {n : ι → ℤ} {f : FractionRing (MvPolynomial ι k)} {t : ℤ}
    (hf : HasTropicalValue n f t) (n' : ι → ℤ) : ∃ t', HasTropicalValue n' f t' := by
  obtain ⟨P, Q, p, q, ⟨⟨a, ha, -⟩, -⟩, ⟨⟨b, hb, -⟩, -⟩, rfl, -⟩ := hf
  obtain ⟨p', hp'⟩ := exists_isLeast_weight (support_nonempty.1 ⟨a, ha⟩) n'
  obtain ⟨q', hq'⟩ := exists_isLeast_weight (support_nonempty.1 ⟨b, hb⟩) n'
  exact ⟨p' - q', P, Q, p', q', hp', hq', rfl, rfl⟩

/-- The points of the source: a homomorphism of semifields `v` from the positive rational functions
to the integers, with minimum as sum and `+` as product, is the value at the tropical point with the
coordinates `v (X i)`. -/
theorem eq_of_semifieldHom (v : FractionRing (MvPolynomial ι k) → ℤ)
    (hmul : ∀ f g, (∃ t, HasTropicalValue 0 f t) → (∃ t, HasTropicalValue 0 g t) →
      v (f * g) = v f + v g)
    (hadd : ∀ f g, (∃ t, HasTropicalValue 0 f t) → (∃ t, HasTropicalValue 0 g t) →
      v (f + g) = min (v f) (v g))
    {f : FractionRing (MvPolynomial ι k)} {t : ℤ}
    (hf : HasTropicalValue (fun i => v (algebraMap (MvPolynomial ι k) _ (X i))) f t) : v f = t := by
  set n : ι → ℤ := fun i => v (algebraMap (MvPolynomial ι k) _ (X i)) with hn
  have hpos : ∀ {g s}, HasTropicalValue n g s → ∃ t, HasTropicalValue (k := k) 0 g t :=
    fun h => exists_hasTropicalValue h 0
  have hmon : ∀ (a : ι →₀ ℕ) {c : ℕ}, c ≠ 0 →
      HasTropicalValue n (positivePolynomial k (monomial a c)) (Finsupp.weight n a) :=
    fun a _ hc => hasTropicalValue_monomial n a hc
  have hone : v (positivePolynomial k (monomial 0 1)) = 0 := by
    have h := hmul _ _ (hpos (hmon 0 one_ne_zero)) (hpos (hmon 0 one_ne_zero))
    rw [← map_mul, monomial_mul, add_zero, one_mul] at h
    linarith
  let u : (ι →₀ ℕ) →+ ℤ :=
    { toFun := fun a => v (positivePolynomial k (monomial a 1))
      map_zero' := hone
      map_add' := fun a b => by
        rw [← hmul _ _ (hpos (hmon a one_ne_zero)) (hpos (hmon b one_ne_zero)), ← map_mul,
          monomial_mul, one_mul] }
  have hu : u = Finsupp.weight n := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_nat ?_
    simp [u, hn, positivePolynomial, X, Finsupp.weight_single]
  have hvmon : ∀ (a : ι →₀ ℕ) (c : ℕ),
      v (positivePolynomial k (monomial a (c + 1))) = Finsupp.weight n a := by
    intro a c
    induction c with
    | zero => rw [zero_add, ← hu]; rfl
    | succ c ih =>
      rw [map_add (monomial a) (c + 1) 1, map_add,
        hadd _ _ (hpos (hmon a c.succ_ne_zero)) (hpos (hmon a one_ne_zero)),
        ih, ← hu]
      exact min_self _
  have hpoly : ∀ P : MvPolynomial ι ℕ, P = 0 ∨
      HasTropicalValue n (positivePolynomial k P) (v (positivePolynomial k P)) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial a c =>
      rcases c with _ | c
      · exact Or.inl (map_zero _)
      · rw [hvmon]
        exact Or.inr (hmon a c.succ_ne_zero)
    | add P Q hP hQ =>
      rcases hP with rfl | hP
      · rwa [zero_add]
      rcases hQ with rfl | hQ
      · rw [add_zero]
        exact Or.inr hP
      · rw [map_add, hadd _ _ (hpos hP) (hpos hQ)]
        exact Or.inr (hP.add hQ)
  have hf' := hf
  obtain ⟨P, Q, p, q, hp, hq, hfPQ, rfl⟩ := hf
  have hP := hasTropicalValue_positivePolynomial (k := k) hp
  have hQ := hasTropicalValue_positivePolynomial (k := k) hq
  have hvP : v (positivePolynomial k P) = p :=
    ((hpoly P).resolve_left fun h => hP.ne_zero (by rw [h, map_zero])).unique hP
  have hvQ : v (positivePolynomial k Q) = q :=
    ((hpoly Q).resolve_left fun h => hQ.ne_zero (by rw [h, map_zero])).unique hQ
  have h := hmul f (positivePolynomial k Q) (hpos hf') (hpos hQ)
  rw [hfPQ, show algebraMap _ _ (P.map (Nat.castRingHom k)) /
    algebraMap _ _ (Q.map (Nat.castRingHom k)) * positivePolynomial k Q = positivePolynomial k P from
      div_mul_cancel₀ _ hQ.ne_zero, hvP, hvQ] at h
  rw [hfPQ]
  linarith

/-- A polynomial whose least exponent of `X j` is `p` is `X j ^ p` times a polynomial that `X j`
does not divide. -/
theorem exists_eq_X_pow_mul [DecidableEq ι] {P : MvPolynomial ι ℕ} {j : ι} {p : ℤ}
    (hp : IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight (Pi.single j (1 : ℤ)) a} p) :
    ∃ (m : ℕ) (A : MvPolynomial ι k), p = m ∧ ¬ X j ∣ A ∧
      P.map (Nat.castRingHom k) = X j ^ m * A := by
  obtain ⟨⟨a, ha, hpa⟩, hmin⟩ := hp
  have hw : ∀ b : ι →₀ ℕ, Finsupp.weight (Pi.single j (1 : ℤ)) b = (b j : ℤ) := fun b => by
    rw [Finsupp.weight_single_index]
    simp
  rw [hw] at hpa
  have hX : ∀ m : ℕ, (X j : MvPolynomial ι k) ^ m = monomial (Finsupp.single j m) 1 := fun m =>
    X_pow_eq_monomial
  have hdvd : monomial (Finsupp.single j (a j)) (1 : k) ∣ P.map (Nat.castRingHom k) := by
    rw [monomial_one_dvd_iff_modMonomial_eq_zero]
    ext b
    by_cases hb : Finsupp.single j (a j) ≤ b
    · rw [coeff_modMonomial_of_le _ hb, coeff_zero]
    · rw [coeff_modMonomial_of_not_le _ hb, coeff_zero, coeff_map]
      by_contra hne
      have hbs : b ∈ P.support := mem_support_iff.2 fun h => hne (by rw [h, map_zero])
      have h := hmin ⟨b, hbs, rfl⟩
      rw [hw, hpa] at h
      exact hb (Finsupp.single_le_iff.2 (by exact_mod_cast h))
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨a j, A, hpa, ?_, hA.trans (by rw [hX])⟩
  rintro ⟨C, rfl⟩
  have h : coeff a (P.map (Nat.castRingHom k)) ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff (Nat.castRingHom k) Nat.cast_injective).2 (mem_support_iff.1 ha)
  rw [hA, ← hX, ← mul_assoc, ← pow_succ, hX, coeff_monomial_mul', if_neg] at h
  · exact h rfl
  · rw [Finsupp.single_le_iff]
    exact Nat.not_succ_le_self _

/-- At the basis vector of the variable `X j` the value is the order of vanishing along the
hyperplane `X j = 0`. -/
theorem exists_eq_zpow_mul_of_hasTropicalValue_single [DecidableEq ι] {j : ι}
    {f : FractionRing (MvPolynomial ι k)} {t : ℤ} (hf : HasTropicalValue (Pi.single j 1) f t) :
    ∃ A B : MvPolynomial ι k, ¬ X j ∣ A ∧ ¬ X j ∣ B ∧
      f = algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X j) ^ t *
        (algebraMap _ _ A / algebraMap _ _ B) := by
  obtain ⟨P, Q, p, q, hp, hq, rfl, rfl⟩ := hf
  obtain ⟨m, A, rfl, hA, hPA⟩ := exists_eq_X_pow_mul (k := k) hp
  obtain ⟨l, B, rfl, hB, hQB⟩ := exists_eq_X_pow_mul (k := k) hq
  have hX : algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero j)
  refine ⟨A, B, hA, hB, ?_⟩
  rw [hPA, hQB, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hX, zpow_natCast, zpow_natCast,
    mul_div_mul_comm]

/-- Link with the values in the semifield with maximum as sum: `FockGoncharov.HasTropicalValue`
takes the opposite value at the opposite point. -/
theorem hasTropicalValue_iff_fockGoncharov {P Q : MvPolynomial ι ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (n : ι → ℤ) (t : ℤ) :
    HasTropicalValue n (positivePolynomial k P / positivePolynomial k Q) t ↔
      FockGoncharov.HasTropicalValue (-n)
        (algebraMap (MvPolynomial ι ℤ) (FractionRing (MvPolynomial ι ℤ))
            (P.map (Nat.castRingHom ℤ)) /
          algebraMap (MvPolynomial ι ℤ) (FractionRing (MvPolynomial ι ℤ))
            (Q.map (Nat.castRingHom ℤ))) (-t) := by
  have hw : ∀ a : ι →₀ ℕ, FockGoncharov.monomialWeight (-n) a = -Finsupp.weight n a := fun a => by
    simp [FockGoncharov.monomialWeight, Finsupp.weight_apply, Finsupp.sum]
  have hmax : ∀ {R : MvPolynomial ι ℕ} {r : ℤ},
      IsLeast {w | ∃ a ∈ R.support, w = Finsupp.weight n a} r →
        FockGoncharov.IsMaxWeight (-n) (R.map (Nat.castRingHom ℤ)) (-r) := by
    rintro R _ ⟨⟨a, ha, rfl⟩, hmin⟩
    refine ⟨fun m => ?_, ⟨a, ?_, hw a⟩, fun m hm => ?_⟩
    · rw [coeff_map]
      exact Int.natCast_nonneg _
    · rw [coeff_map]
      exact (map_ne_zero_iff (Nat.castRingHom ℤ) Nat.cast_injective).2 (mem_support_iff.1 ha)
    · rw [hw, neg_le_neg_iff]
      rw [coeff_map] at hm
      exact hmin ⟨m, mem_support_iff.2 fun h => hm (by rw [h, map_zero]), rfl⟩
  obtain ⟨p, hp⟩ := exists_isLeast_weight hP n
  obtain ⟨q, hq⟩ := exists_isLeast_weight hQ n
  have h1 : HasTropicalValue n (positivePolynomial k P / positivePolynomial k Q) (p - q) :=
    ⟨P, Q, p, q, hp, hq, rfl, rfl⟩
  have h2 : FockGoncharov.HasTropicalValue (-n) _ (-(p - q)) :=
    ⟨_, _, _, _, hmax hp, hmax hq, rfl, by ring⟩
  exact ⟨fun h => h.unique h1 ▸ h2, fun h => neg_injective (h.unique h2) ▸ h1⟩

/-- The function `X₀² + 3 X₀ X₁` has the value `min (2 n₀, n₀ + n₁)` at the point `n`. -/
theorem hasTropicalValue_example : ∀ (n : Fin 2 → ℤ) (t : ℤ),
    HasTropicalValue n (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      (X 0 ^ 2 + 3 * X 0 * X 1)) t ↔ t = min (2 * n 0) (n 0 + n 1) := by
  intro n t
  have h0 := hasTropicalValue_X (k := ℚ) n 0
  have h1 := hasTropicalValue_X (k := ℚ) n 1
  have h3 := hasTropicalValue_monomial (k := ℚ) n 0 three_ne_zero
  have h := (h0.mul h0).add ((h3.mul h0).mul h1)
  have e : positivePolynomial ℚ (monomial (0 : Fin 2 →₀ ℕ) 3) = 3 := by
    rw [monomial_zero', map_ofNat C 3, map_ofNat]
  rw [e, map_zero, zero_add, ← two_mul] at h
  have e' : ∀ φ : MvPolynomial (Fin 2) ℚ →+* FractionRing (MvPolynomial (Fin 2) ℚ),
      φ (X 0 ^ 2 + 3 * X 0 * X 1) = φ (X 0) * φ (X 0) + 3 * φ (X 0) * φ (X 1) := fun φ => by
    rw [map_add, map_mul, map_mul, map_ofNat, map_pow, sq]
  rw [e']
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- The function `X₀ - X₁` is not positive: it has no value at any point. -/
theorem not_hasTropicalValue_sub : ∀ (n : Fin 2 → ℤ) (t : ℤ),
    ¬ HasTropicalValue n (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      (X 0 - X 1)) t := by
  rintro n t ⟨P, Q, p, q, ⟨⟨a, ha, -⟩, -⟩, hq, h, -⟩
  have hQ := positivePolynomial_ne_zero (k := ℚ) hq
  have h1 := (eq_div_iff hQ).1 h
  have h2 : (X 0 - X 1) * Q.map (Nat.castRingHom ℚ) = P.map (Nat.castRingHom ℚ) :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      (by rw [map_mul]; exact h1)
  have h3 := congrArg (eval fun _ => 1) h2
  rw [map_mul, map_sub, eval_X, eval_X, sub_self, zero_mul, eval_map, eval₂_eq'] at h3
  have h4 : ∑ d ∈ P.support, (Nat.castRingHom ℚ) (coeff d P) = 0 := by simpa using h3.symm
  have h5 : ∑ d ∈ P.support, coeff d P = 0 := by
    rw [← map_sum] at h4
    exact Nat.cast_injective (R := ℚ) (h4.trans Nat.cast_zero.symm)
  exact mem_support_iff.1 ha (Finset.sum_eq_zero_iff.1 h5 a ha)

end Published3.Cluster
