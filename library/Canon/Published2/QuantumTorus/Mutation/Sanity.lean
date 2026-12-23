import Canon.Published2.QuantumTorus.Mutation
import Canon.Cluster.QuantumXMutation
import Canon.Lemmas.Cluster.ToricSeedMutation
import Canon.Lemmas.Links2.QuantumTorus.SeriesValue
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.RingTheory.ClusterAlgebra.QuantumSeed

/-!
# Tests for the mutation automorphisms of quantum tori

The automorphism `ρ_{b, ε}` is determined by its two properties; it multiplies a generator by a
product of binomials or by the inverse of such a product, and its inverse is `ρ_{-b, -ε}`.  In rank
two its values are computed.  The mutation of toric frames and quantum seeds is given by it.

The conjugation by the quantum dilogarithm has its values on generators; wherever the power series
has a value, it is the conjugation by this value.
-/

namespace Published2.QuantumTorus.MutationTest

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The automorphism fixes `X ^ a` when `ω b a = 0`. -/
theorem mutation_of_eq_zero (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {a : L}
    (ha : ω b a = 0) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a) :=
  (Exists.choose_spec (existsUnique_mutation hω hb ε).exists a).1 ha

/-- The automorphism sends `X ^ a` to `X ^ a + X ^ (a + ε b)` when `-ω b a` is the least positive
value of `ω b`. -/
theorem mutation_of_isLeast (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {a : L}
    (ha : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} (-ω b a)) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) =
      toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b)) :=
  (Exists.choose_spec (existsUnique_mutation hω hb ε).exists a).2 ha

/-- **Uniqueness**: an automorphism with the two properties is the mutation automorphism. -/
theorem eq_mutation (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ)
    {ρ : FractionField R v ω ≃ₐ[R] FractionField R v ω}
    (h0 : ∀ a, ω b a = 0 → ρ (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a))
    (h1 : ∀ a, IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} (-ω b a) →
      ρ (toFractionField v ω (e v ω a)) =
        toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b))) :
    ρ = mutation v hω hb ε :=
  (existsUnique_mutation hω hb ε).unique (fun a => ⟨h0 a, h1 a⟩)
    (Exists.choose_spec (existsUnique_mutation hω hb ε).exists)

/-- The values on all generators, by the ratios of the finite quantum dilogarithm. -/
theorem mutation_apply (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {d : ℤ}
    (hd : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} d) (a : L) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) =
      dilogRatio (v ^ ((ε : ℤ) * d)) (toFractionField v ω (e v ω ((ε : ℤ) • b)))
        (-(ω b a / d)) * toFractionField v ω (e v ω a) := by
  obtain ⟨d', hd', hdvd⟩ := exists_isLeast_dvd hb
  obtain rfl := hd'.unique hd
  have hd0 : d' ≠ 0 := hd.1.1.ne'
  obtain ⟨ρ, hρ⟩ := exists_mutation (R := R) (v := v) hω hd hdvd ε
  have h : ρ = mutation v hω hb ε := by
    refine eq_mutation hω hb ε (fun a ha => ?_) fun a ha => ?_
    · rw [hρ, ha, Int.zero_ediv, neg_zero, dilogRatio_zero, one_mul]
    · have hda : ω b a = -d' := by
        have h := ha.unique hd
        omega
      rw [hρ, neg_ediv_eq_one hd0 hda, dilogRatio_one_mul hda]
  rw [← h, hρ]

/-- The generator of the vector `b` itself is fixed. -/
theorem mutation_self (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) (n : ℤ) :
    mutation v hω hb ε (toFractionField v ω (e v ω (n • b))) =
      toFractionField v ω (e v ω (n • b)) := by
  refine mutation_of_eq_zero hω hb ε ?_
  have h := hω b b
  rw [map_zsmul, smul_eq_mul]
  have h2 : ω b b = 0 := by omega
  rw [h2, mul_zero]

/-- **The product formula, first case**: when `ω b a = -r d` with `r ≥ 0`, the generator `X ^ a` is
multiplied by the product of the `1 + q ^ (ε (2 p - 1) d / 2) X ^ (ε b)` for `p = 1, …, r`. -/
theorem mutation_apply_of_neg (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {d : ℤ}
    (hd : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} d) {a : L} {r : ℕ}
    (ha : ω b a = -(r * d)) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) =
      ((List.range r).map fun p : ℕ => (1 : FractionField R v ω) +
          ((v ^ ((ε : ℤ) * (2 * p + 1) * d) : Rˣ) : R) •
            toFractionField v ω (e v ω ((ε : ℤ) • b))).prod * toFractionField v ω (e v ω a) := by
  have hd0 : d ≠ 0 := hd.1.1.ne'
  have h1 : -(ω b a / d) = r := by
    rw [ha, ← neg_mul, Int.mul_ediv_cancel _ hd0, neg_neg]
  rw [mutation_apply hω hb ε hd, h1, dilogRatio_natCast, dilogPoly_eq_prod_range]
  congr 3
  funext p
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  congr 4
  push_cast
  ring

/-- On a vector `a` with `ω b a = d` the sum `X ^ a + X ^ (a + ε b)` is sent to `X ^ a`. -/
theorem mutation_add (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {a : L}
    (ha : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} (ω b a)) :
    mutation v hω hb ε
        (toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b))) =
      toFractionField v ω (e v ω a) := by
  set d := ω b a with hd
  have hd0 : d ≠ 0 := ha.1.1.ne'
  have hbb : ω b b = 0 := by
    have h := hω b b
    omega
  have hε : (ε : ℤ) * (ε : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hb0 : (ε : ℤ) • b ≠ 0 := by
    intro h
    refine hb ?_
    have h2 := congrArg (fun x => (ε : ℤ) • x) h
    simp only [smul_smul, hε, one_smul, smul_zero] at h2
    rw [h2, map_zero]
  have h1 : (toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b)) :
      FractionField R v ω) =
      toFractionField v ω (1 + ((v ^ (-((ε : ℤ) * d)) : Rˣ) : R) • e v ω ((ε : ℤ) • b)) *
        toFractionField v ω (e v ω a) := by
    rw [map_add, map_one, map_smul, add_mul, one_mul, smul_mul_assoc,
      FractionField.toFractionField_e_mul, smul_smul, ← Units.val_mul, ← zpow_add, map_zsmul,
      AddMonoidHom.zsmul_apply, ← hd, smul_eq_mul, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul, add_comm ((ε : ℤ) • b)]
  have h2 : mutation v hω hb ε
      (toFractionField v ω (1 + ((v ^ (-((ε : ℤ) * d)) : Rˣ) : R) • e v ω ((ε : ℤ) • b))) =
      toFractionField v ω (1 + ((v ^ (-((ε : ℤ) * d)) : Rˣ) : R) • e v ω ((ε : ℤ) • b)) := by
    rw [map_add, map_one, map_smul, map_add, map_one, map_smul, mutation_self]
  have h3 : (toFractionField v ω (1 + ((v ^ (-((ε : ℤ) * d)) : Rˣ) : R) • e v ω ((ε : ℤ) • b)) :
      FractionField R v ω) ≠ 0 :=
    toFractionField_ne_zero (one_add_smul_e_ne_zero _ hb0)
  rw [h1, map_mul, h2, mutation_apply hω hb ε ha, ← hd, Int.ediv_self hd0, dilogRatio_neg_one,
    ← zpow_neg]
  rw [map_add, map_one, map_smul] at h3 ⊢
  rw [mul_inv_cancel_left₀ h3]

omit [UniqueSums L] in
/-- The form of the opposite vector is not zero either. -/
theorem neg_ne_zero {b : L} (hb : ω b ≠ 0) : ω (-b) ≠ 0 := by
  rw [map_neg]
  exact _root_.neg_ne_zero.2 hb

/-- **The inverse** of `ρ_{b, ε}` is `ρ_{-b, -ε}`. -/
theorem mutation_symm (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) :
    (mutation (R := R) v hω hb ε).symm = mutation v hω (neg_ne_zero hb) (-ε) := by
  have hset : {n : ℤ | 0 < n ∧ n ∈ Set.range (ω (-b))} =
      {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} := by
    ext n
    refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩
  refine eq_mutation hω _ _ (fun a ha => ?_) fun a ha => ?_
  · rw [AlgEquiv.symm_apply_eq, mutation_of_eq_zero]
    simpa using ha
  · rw [hset, map_neg, AddMonoidHom.neg_apply, neg_neg] at ha
    rw [AlgEquiv.symm_apply_eq, Units.val_neg, neg_smul_neg, mutation_add hω hb ε ha]

/-- **The product formula, second case**: when `ω b a = r d` with `r ≥ 0`, the generator `X ^ a` is
multiplied by the inverse of the product of the `1 + q ^ (-ε (2 p - 1) d / 2) X ^ (ε b)` for
`p = 1, …, r`. -/
theorem mutation_apply_of_pos (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) {d : ℤ}
    (hd : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} d) {a : L} {r : ℕ} (ha : ω b a = r * d) :
    mutation v hω hb ε (toFractionField v ω (e v ω a)) =
      ((List.range r).map fun p : ℕ => (1 : FractionField R v ω) +
          ((v ^ (-(ε : ℤ) * (2 * p + 1) * d) : Rˣ) : R) •
            toFractionField v ω (e v ω ((ε : ℤ) • b))).prod⁻¹ *
        toFractionField v ω (e v ω a) := by
  have hset : {n : ℤ | 0 < n ∧ n ∈ Set.range (ω (-b))} =
      {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} := by
    ext n
    refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩
  have h := mutation_apply_of_neg (R := R) (v := v) hω (neg_ne_zero hb) (-ε) (d := d) (hset ▸ hd)
    (a := a) (r := r) (by rw [map_neg, AddMonoidHom.neg_apply, ha])
  rw [← mutation_symm hω hb ε, AlgEquiv.symm_apply_eq, map_mul, map_list_prod, List.map_map,
    Units.val_neg, neg_smul_neg] at h
  have hfix : ((⇑(mutation v hω hb ε)) ∘ fun p : ℕ => (1 : FractionField R v ω) +
      ((v ^ (-(ε : ℤ) * (2 * p + 1) * d) : Rˣ) : R) •
        toFractionField v ω (e v ω ((ε : ℤ) • b))) =
      fun p : ℕ => (1 : FractionField R v ω) +
        ((v ^ (-(ε : ℤ) * (2 * p + 1) * d) : Rˣ) : R) •
          toFractionField v ω (e v ω ((ε : ℤ) • b)) := by
    funext p
    rw [Function.comp_apply, map_add, map_one, map_smul, mutation_self]
  rw [hfix] at h
  rw [eq_inv_mul_iff_mul_eq₀, ← h]
  intro h0
  rw [h0, zero_mul, toFractionField_eq_zero_iff] at h
  exact (isUnit_e (R := R) (q := v) (ω := ω) a).ne_zero h

section Dilogarithm

/-- **The product formula of the conjugation, first case**: when `ω a b = -(r m)` with `r ≥ 0`, the
generator `X ^ a` is multiplied by the product of the `1 + p ^ (2 k - 1) X ^ b` for `k = 1, …, r`,
where `p = v ^ m`. -/
theorem dilogConjugation_of_neg (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) {a : L} {r : ℕ} (ha : ω a b = -(r * m)) :
    dilogConjugation v hω b hm0 hm (toFractionField v ω (e v ω a)) =
      toFractionField v ω (e v ω a) * ((List.range r).map fun k : ℕ => (1 : FractionField R v ω) +
        (v : R) ^ (m * (2 * k + 1)) • toFractionField v ω (e v ω b)).prod :=
  Exists.choose_spec (existsUnique_dilogConjugation hω b hm0 hm).exists a r ha

/-- **Uniqueness of the conjugation**: an automorphism with these values on generators is the
conjugation by the quantum dilogarithm. -/
theorem eq_dilogConjugation (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) {μ : FractionField R v ω ≃ₐ[R] FractionField R v ω}
    (h : ∀ (a : L) (r : ℕ), ω a b = -(r * m) → μ (toFractionField v ω (e v ω a)) =
      toFractionField v ω (e v ω a) * ((List.range r).map fun k : ℕ => (1 : FractionField R v ω) +
        (v : R) ^ (m * (2 * k + 1)) • toFractionField v ω (e v ω b)).prod) :
    μ = dilogConjugation v hω b hm0 hm :=
  (existsUnique_dilogConjugation hω b hm0 hm).unique h
    (Exists.choose_spec (existsUnique_dilogConjugation hω b hm0 hm).exists)

open PowerSeries in
/-- **It is the conjugation by the power series.** Let `Ψ` be a power series with
`Ψ (p² x) = (1 + p x) Ψ x`, where `p = v ^ m`, such as the quantum dilogarithm.  In every Hausdorff
topological ring to which the quantum torus maps and in which `Ψ` has a value `y` at `X ^ b`, one
has `y X ^ a = w y` for each generator `X ^ a` whose image `w` under the automorphism lies in the
torus. -/
theorem mul_eq_dilogConjugation_mul (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) {Ψ : PowerSeries R}
    (hΨ : rescale (((v : R) ^ m) ^ 2) Ψ = (1 + (v : R) ^ m • PowerSeries.X) * Ψ) {A : Type*}
    [Ring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (φ : QuantumTorus R v ω →ₐ[R] A) {y : A}
    (hy : HasSum (fun n => PowerSeries.coeff n Ψ • φ (e v ω b) ^ n) y) {a : L} (ha : ω a b ≤ 0)
    {w : QuantumTorus R v ω} (hw : toFractionField v ω w =
      dilogConjugation v hω b hm0 hm (toFractionField v ω (e v ω a))) :
    y * φ (e v ω a) = φ w * y := by
  obtain ⟨k, hk⟩ := hm a
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r := ⟨k.toNat, by
    have h := hω a b
    rw [Int.toNat_of_nonneg]
    by_contra hk0
    have : (m : ℤ) * k < 0 := by nlinarith [(by exact_mod_cast hm0 : (0 : ℤ) < m)]
    omega⟩
  have ha' : ω a b = -(r * m) := by rw [hω, hk, mul_comm]
  set p : R := (v : R) ^ m with hp
  have hba : e v ω b * e v ω a = p ^ (2 * r) • (e v ω a * e v ω b) := by
    rw [e_mul_e_comm, ha', hk, hp, ← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    congr 4
    push_cast
    ring
  have hpow : ∀ n : ℕ, φ (e v ω b) ^ n * φ (e v ω a) =
      (p ^ (2 * r)) ^ n • (φ (e v ω a) * φ (e v ω b) ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, ← map_mul, hba, map_smul, map_mul, mul_smul_comm, ← mul_assoc, ih,
        smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']
  have hw' : w = e v ω a *
      ((List.range r).map fun k : ℕ => 1 + p ^ (2 * k + 1) • e v ω b).prod := by
    refine toFractionField_injective (hw.trans ?_)
    rw [dilogConjugation_of_neg hω b hm0 hm ha', map_mul, map_list_prod, List.map_map]
    congr 3
    funext k
    rw [Function.comp_apply, map_add, map_one, map_smul, hp, ← pow_mul]
  have h1 := (hasSum_rescale hΨ hy r).mul_left (φ (e v ω a))
  have h2 := hy.mul_right (φ (e v ω a))
  rw [hw', map_mul, map_list_prod, List.map_map, mul_assoc]
  refine h2.unique ?_
  convert h1 using 2 with n
  · rw [smul_mul_assoc, hpow, mul_smul_comm, mul_smul_comm, smul_comm]
  · congr 4
    funext k
    simp

/-- The generators of the multiples of `b` are fixed by the conjugation. -/
theorem dilogConjugation_self (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) (n : ℤ) :
    dilogConjugation v hω b hm0 hm (toFractionField v ω (e v ω (n • b))) =
      toFractionField v ω (e v ω (n • b)) := by
  have h := hω b b
  rw [dilogConjugation_of_neg hω b hm0 hm (r := 0), List.range_zero, List.map_nil, List.prod_nil,
    mul_one]
  rw [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul]
  have h2 : ω b b = 0 := by omega
  rw [h2]
  simp

/-- **The product formula of the conjugation, second case**: when `ω a b = r m` with `r ≥ 0`, the
generator `X ^ a` is multiplied by the inverse of the product of the `1 + p ^ (1 - 2 k) X ^ b` for
`k = 1, …, r`, where `p = v ^ m`. -/
theorem dilogConjugation_of_pos (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : b ≠ 0) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ a, (m : ℤ) ∣ ω b a) {a : L} {r : ℕ} (ha : ω a b = r * m) :
    dilogConjugation v hω b hm0 hm (toFractionField v ω (e v ω a)) =
      toFractionField v ω (e v ω a) * ((List.range r).map fun k : ℕ => (1 : FractionField R v ω) +
        (((v⁻¹ : Rˣ) : R) ^ (m * (2 * k + 1))) • toFractionField v ω (e v ω b)).prod⁻¹ := by
  have haa : ω a a = 0 := by
    have h := hω a a
    omega
  have hfac : ∀ u : Rˣ, ((List.range r).map fun k : ℕ => (1 : FractionField R v ω) +
      ((u : R) ^ (m * (2 * k + 1))) • toFractionField v ω (e v ω b)).prod =
      dilogPoly (u ^ m) (toFractionField v ω (e v ω b)) r := fun u => by
    rw [dilogPoly_eq_prod_range]
    congr 2
    funext k
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
  have hcomm : toFractionField v ω (e v ω a) * toFractionField v ω (e v ω b) =
      ((((v⁻¹ ^ m) ^ (2 * (-(r : ℤ))) : Rˣ) : R) • toFractionField v ω (e v ω b)) *
        (toFractionField v ω (e v ω a) : FractionField R v ω) := by
    rw [smul_mul_assoc, ← map_mul, ← map_mul, e_mul_e_comm, map_smul, hω b a, ha, ← zpow_natCast,
      ← zpow_mul, inv_zpow']
    congr 4
    ring
  have hne : ∀ u : Rˣ, dilogPoly u (toFractionField v ω (e v ω b) : FractionField R v ω) r ≠ 0 :=
    fun u => dilogPoly_ne_zero (fun k => by
      rw [← map_dilogFactor]
      exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hb)) r
  have hinv : (toFractionField v ω (e v ω (-a)) : FractionField R v ω)⁻¹ =
      toFractionField v ω (e v ω a) := by
    rw [FractionField.inv_toFractionField_e, map_neg, map_neg, AddMonoidHom.neg_apply, haa,
      neg_neg, neg_neg, zpow_zero, Units.val_one, one_smul]
  have h1 := dilogConjugation_of_neg (R := R) (v := v) hω b hm0 hm (a := -a) (r := r)
    (by rw [map_neg, AddMonoidHom.neg_apply, ha])
  rw [← hinv, map_inv₀, h1, mul_inv_rev, hinv, hfac, hfac]
  have h2 := dilogPoly_inv_mul_of_comm_neg hcomm (hne _)
    (toFractionField_ne_zero (isUnit_e (R := R) (q := v) (ω := ω) a).ne_zero)
  rwa [← inv_pow, inv_inv] at h2

/-- **The two families of automorphisms**: for the least positive value `m` of `ω b`, the mutation
automorphism `ρ_{b, 1}` is the inverse of the conjugation by the quantum dilogarithm of `X ^ b`. -/
theorem mutation_one_eq (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) (hr : (m : ℤ) ∈ Set.range (ω b)) :
    mutation v hω hb 1 = (dilogConjugation (R := R) v hω b hm0 hm).symm := by
  have hleast : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} m := by
    refine ⟨⟨by exact_mod_cast hm0, hr⟩, ?_⟩
    rintro n ⟨hn, a, rfl⟩
    exact Int.le_of_dvd hn (hm a)
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, map_zero])
  refine (eq_mutation hω hb 1 (fun a ha => ?_) fun a ha => ?_).symm
  · rw [AlgEquiv.symm_apply_eq, dilogConjugation_of_neg hω b hm0 hm (r := 0), List.range_zero,
      List.map_nil, List.prod_nil, mul_one]
    rw [hω, ha]
    simp
  · have hval : ω b a = -m := by
      have h := ha.unique hleast
      omega
    have h1 : (toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (1 : ℤ) • b)) :
        FractionField R v ω) = toFractionField v ω (e v ω a) *
          (1 + (((v⁻¹ : Rˣ) : R) ^ m) • toFractionField v ω (e v ω b)) := by
      rw [mul_add, mul_one, mul_smul_comm, FractionField.toFractionField_e_mul, smul_smul,
        hω a b, hval, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul,
        one_pow, one_smul, one_smul]
    have hne : (1 + (((v⁻¹ : Rˣ) : R) ^ m) • toFractionField v ω (e v ω b) :
        FractionField R v ω) ≠ 0 := by
      rw [← map_one (toFractionField v ω), ← map_smul, ← map_add]
      exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hb0)
    have hfix := dilogConjugation_self (R := R) (v := v) hω b hm0 hm 1
    rw [one_smul] at hfix
    rw [AlgEquiv.symm_apply_eq, Units.val_one, h1, map_mul, map_add, map_one, map_smul, hfix,
      dilogConjugation_of_pos hω hb0 hm0 hm (r := 1) (by rw [hω a b, hval]; simp)]
    simp only [List.range_one, List.map_singleton, List.prod_singleton, mul_zero, zero_add, mul_one]
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

end Dilogarithm

section RankTwo

/-- The determinant form does not vanish on the first basis vector. -/
theorem detForm_ne_zero : detForm (1, 0) ≠ 0 := fun h => by
  have h1 := DFunLike.congr_fun h ((0, 1) : ℤ × ℤ)
  rw [detForm_apply] at h1
  simp at h1

/-- The vector `(0, -1)` has the least positive value of the determinant form at `(1, 0)`, up to
sign. -/
theorem isLeast_detForm : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (detForm (1, 0))}
    (-detForm (1, 0) (0, -1)) := by
  refine ⟨⟨by simp [detForm_apply], (0, 1), by simp [detForm_apply]⟩, fun n hn => ?_⟩
  have h : -detForm (1, 0) (0, -1) = 1 := by simp [detForm_apply]
  rw [h]
  exact hn.1

/-- **Rank two**: for the determinant form on `ℤ × ℤ` over `ℤ[q ^ (± 1 / 2)]` and the vector
`b = (1, 0)`, the automorphism with the sign `1` sends `X ^ (0, -1)` to
`X ^ (0, -1) + X ^ (1, -1)`. -/
theorem mutation_detForm :
    mutation Cluster.ToricSeed.qHalf (fun a c => detForm_swap c a) detForm_ne_zero 1
        (toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (0, -1))) =
      toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (0, -1)) +
        toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (1, -1)) := by
  rw [mutation_of_isLeast _ _ _ isLeast_detForm]
  simp

/-- With the sign `-1` the value is `X ^ (0, -1) + X ^ (-1, -1)`. -/
theorem mutation_detForm_neg :
    mutation Cluster.ToricSeed.qHalf (fun a c => detForm_swap c a) detForm_ne_zero (-1)
        (toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (0, -1))) =
      toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (0, -1)) +
        toFractionField Cluster.ToricSeed.qHalf detForm
          (e Cluster.ToricSeed.qHalf detForm (-1, -1)) := by
  rw [mutation_of_isLeast _ _ _ isLeast_detForm]
  simp

/-- The automorphisms of the two signs differ, and neither is the identity. -/
theorem mutation_detForm_ne :
    mutation Cluster.ToricSeed.qHalf (fun a c => detForm_swap c a) detForm_ne_zero 1 ≠
        mutation Cluster.ToricSeed.qHalf (fun a c => detForm_swap c a) detForm_ne_zero (-1) ∧
      ∀ ε, mutation Cluster.ToricSeed.qHalf (fun a c => detForm_swap c a) detForm_ne_zero ε ≠
        AlgEquiv.refl := by
  refine ⟨fun h => ?_, fun ε h => ?_⟩
  · have h1 := DFunLike.congr_fun h (toFractionField _ detForm (e _ detForm (0, -1)))
    rw [mutation_detForm, mutation_detForm_neg, add_right_inj] at h1
    have h2 := congrArg (fun x => coeff _ detForm x (1, -1)) (toFractionField_injective h1)
    simp [coeff_e] at h2
  · have h1 := DFunLike.congr_fun h (toFractionField _ detForm (e _ detForm (0, -1)))
    rw [mutation_of_isLeast _ _ _ isLeast_detForm, AlgEquiv.coe_refl, id, add_eq_left,
      toFractionField_eq_zero_iff] at h1
    exact (isUnit_e _).ne_zero h1

/-- A natural number divides the values of that multiple of the determinant form. -/
theorem dvd_detForm (m : ℕ) (a : ℤ × ℤ) : (m : ℤ) ∣ (m • detForm) (1, 0) a := by
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- Multiples of the determinant form are skew-symmetric. -/
theorem smul_detForm_swap (m : ℕ) (a c : ℤ × ℤ) : (m • detForm) a c = -(m • detForm) c a := by
  simp only [AddMonoidHom.nsmul_apply, detForm_swap c a, smul_neg]

/-- **The conjugation in rank two**: for twice the determinant form and `b = (1, 0)` the generator
of `(0, 1)` is multiplied by the one binomial `1 + q X ^ b` when the parameter is `q = v ^ 2`. -/
theorem dilogConjugation_two :
    dilogConjugation Cluster.ToricSeed.qHalf (smul_detForm_swap 2) (1, 0) two_pos (dvd_detForm 2)
        (toFractionField _ (2 • detForm) (e _ (2 • detForm) (0, 1))) =
      toFractionField _ (2 • detForm) (e _ (2 • detForm) (0, 1)) +
        toFractionField _ (2 • detForm) (e _ (2 • detForm) (1, 1)) := by
  rw [dilogConjugation_of_neg _ _ _ _ (r := 1) (by simp [detForm_apply])]
  simp only [List.range_one, List.map_singleton, List.prod_singleton]
  rw [mul_add, mul_one, mul_smul_comm, FractionField.toFractionField_e_mul, smul_smul]
  have h : (2 • detForm) (0, 1) (1, 0) = -2 := by
    simp [detForm_apply]
  rw [h, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  norm_num

end RankTwo

section ToricFrame

open Cluster Cluster.ToricSeed Matrix

variable {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Labelling ω ι)
  {φ : FractionField (LaurentPolynomial ℤ) qHalf ω ≃ₐ[LaurentPolynomial ℤ]
    FractionField (LaurentPolynomial ℤ) qHalf ω} {η : (ι → ℤ) ≃+ L}

/-- The form of the lattice on the column of the exchange matrix at `k`. -/
theorem form_col (h : ∀ c, S.M c = φ (toFractionField qHalf ω (e qHalf ω (η c)))) (k : S.ex)
    (c : ι → ℤ) : ω (η fun i => S.B i k) (η c) = S.d k * c k := by
  rw [S.isToricFrame.form_eq_of_mul qHalf_zpow_eq_one S.skew S.isFrameMatrix_frameMatrix.2
    (IsToricFrame.mul h), S.col_dotProduct]

/-- The column of the exchange matrix at `k` is outside the kernel of the form. -/
theorem form_col_ne_zero (h : ∀ c, S.M c = φ (toFractionField qHalf ω (e qHalf ω (η c))))
    (k : S.ex) : ω (η fun i => S.B i k) ≠ 0 := fun h0 => by
  have h1 := form_col S h k (Pi.single (k : ι) 1)
  rw [h0, AddMonoidHom.zero_apply, Pi.single_eq_same, mul_one] at h1
  exact (S.d_pos k).ne h1

omit [Fintype ι] in
/-- Two maps on the integer vectors with non-zero values that obey the same multiplication rule
agree as soon as they agree on the vectors with the entry `0` at `k` and on the basis vector of
`k`. -/
theorem eq_of_mul_eq {F : Type*} [DivisionRing F] [Algebra (LaurentPolynomial ℤ) F]
    {N G : (ι → ℤ) → F} {f : (ι → ℤ) → (ι → ℤ) → ℤ} (k : ι)
    (hN : ∀ c d, N c * N d = qHalf ^ f c d • N (c + d))
    (hG : ∀ c d, G c * G d = qHalf ^ f c d • G (c + d)) (h0 : ∀ c, N c ≠ 0)
    (h1 : ∀ c : ι → ℤ, c k = 0 → N c = G c) (h2 : N (Pi.single k 1) = G (Pi.single k 1))
    (c : ι → ℤ) : N c = G c := by
  have hadd : ∀ c d, N c = G c → N d = G d → N (c + d) = G (c + d) := by
    intro c d hc hd
    have h := hN c d
    rw [hc, hd, hG] at h
    exact (smul_left_cancel _ h).symm
  have hneg : ∀ c, N c = G c → N (-c) = G (-c) := by
    intro c hc
    have h := hN c (-c)
    have h' := hG c (-c)
    rw [add_neg_cancel, h1 0 rfl] at h
    rw [add_neg_cancel, ← h, hc] at h'
    exact (mul_left_cancel₀ (hc ▸ h0 c) h').symm
  have hz : ∀ n : ℤ, N (n • Pi.single k 1) = G (n • Pi.single k 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact h1 _ (by simp)
    | succ n ih => rw [add_smul, one_smul]; exact hadd _ _ ih h2
    | pred n ih => rw [sub_eq_add_neg, add_smul, neg_one_smul]; exact hadd _ _ ih (hneg _ h2)
  have hc : c = c k • Pi.single k 1 + (c - c k • Pi.single k 1) := by abel
  rw [hc]
  exact hadd _ _ (hz _) (h1 _ (by simp))

/-- **The mutation of quantum seeds by these automorphisms**: for a pair of a toric frame
`M c = φ (X ^ (η c))` and an exchange matrix `B`, the toric frame of its mutation in the direction
`k` sends `c` to `φ (ρ_{b, 1} (X ^ (η (E c))))`, where `b` is the vector of the column of `B` at
`k` and `E` the matrix of the mutation. -/
theorem mutation_toricFrame (h : ∀ c, S.M c = φ (toFractionField qHalf ω (e qHalf ω (η c))))
    (k : S.ex) (c : ι → ℤ) :
    (S.mutation k).1 c = φ (QuantumTorus.mutation qHalf S.skew (form_col_ne_zero S h k) 1
      (toFractionField qHalf ω (e qHalf ω (η (signedE S.B k 1 *ᵥ c))))) := by
  change S.mutationFrame k 1 c = _
  have hform := S.isToricFrame.form_eq_of_mul qHalf_zpow_eq_one S.skew
    S.isFrameMatrix_frameMatrix.2 (IsToricFrame.mul h)
  refine eq_of_mul_eq
    (N := S.mutationFrame k 1)
    (G := fun c => φ (QuantumTorus.mutation qHalf S.skew (form_col_ne_zero S h k) 1
      (toFractionField qHalf ω (e qHalf ω (η (signedE S.B k 1 *ᵥ c))))))
    (f := fun c d => ω (η (signedE S.B k 1 *ᵥ c)) (η (signedE S.B k 1 *ᵥ d))) (k : ι)
    (fun c d => ?_) (fun c d => ?_) (S.isToricFrame_mutationFrame k 1).ne_zero (fun c hc => ?_)
    ?_ c
  · rw [S.mutationFrame_eq k 1, hform, S.signedE_one_mulVec, S.signedE_one_mulVec]
    exact (S.seedAt k).mutM_mul (S.idx k) c d
  · change φ _ * φ _ = _
    rw [← map_mul, ← map_mul, FractionField.toFractionField_e_mul, map_smul, map_smul, ← map_add,
      ← mulVec_add]
    rfl
  · have hE : signedE S.B k 1 *ᵥ c = c := by
      funext i
      rw [signedE_mulVec_apply]
      split_ifs with hi
      · rw [hi, hc, neg_zero]
      · rw [hc, mul_zero, add_zero]
    change _ = φ _
    rw [hE, mutation_of_eq_zero, ← h, S.mutationFrame_eq k 1]
    · exact (S.seedAt k).mutM_of_eq_zero (S.idx k) hc
    · rw [form_col S h, hc, mul_zero]
  · have hidx : ((S.idx k : ({(k : ι)} : Finset ι)) : ι) = k := rfl
    have hE : signedE S.B k 1 *ᵥ (Pi.single (k : ι) 1) = (S.seedAt k).ePlus (S.idx k) := by
      funext i
      rw [signedE_mulVec_apply, S.seedAt_ePlus]
      by_cases hi : i = (k : ι)
      · subst hi
        simp [S.B_self k]
      · simp [hi]
    have hk : (S.seedAt k).ePlus (S.idx k) k = -1 := (S.seedAt k).ePlus_self (S.idx k)
    have hval : ω (η fun i => S.B i k) (η ((S.seedAt k).ePlus (S.idx k))) = -S.d k := by
      rw [form_col S h, hk, mul_neg_one]
    change _ = φ _
    rw [hE, mutation_of_isLeast, map_add, Units.val_one, one_smul, ← map_add η, ← h, ← h,
      ← S.seedAt_eMinus_eq k, S.mutationFrame_eq k 1]
    · exact (S.seedAt k).mutM_single (S.idx k)
    · rw [hval, neg_neg]
      refine ⟨⟨S.d_pos k, η (Pi.single (k : ι) 1), by rw [form_col S h]; simp⟩, ?_⟩
      rintro n ⟨hn, a, rfl⟩
      have ha : ω (η fun i => S.B i k) a = S.d k * η.symm a k := by
        rw [← form_col S h, AddEquiv.apply_symm_apply]
      rw [ha] at hn ⊢
      have h3 : 0 < η.symm a k := (mul_pos_iff_of_pos_left (S.d_pos k)).1 hn
      exact le_mul_of_one_le_right (S.d_pos k).le h3

end ToricFrame

section ClusterCoordinates

open Cluster

variable {ι : Type*} [DecidableEq ι] {L' : Type*} [AddCommGroup L'] [UniqueSums L']
  {ω' : L' →+ L' →+ ℤ}

/-- **The quantum mutation of cluster coordinates by this automorphism**: for a seed with the basis
`b`, the quantum mutation in the direction `k` sends the coordinate `X' i`, `i ≠ k`, of the mutated
seed to the image under the conjugation by the quantum dilogarithm of `X k` of the generator of the
mutated basis vector `b i + [ε i k]₊ b k`. -/
theorem isQuantumXMutation_apply {N : ℕ} {t : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι} {qk : Rˣ}
    {b : Module.Basis ι ℤ L} {X' : ι → FractionField R t ω'}
    {μ : FractionField R t ω' ≃ₐ[R] FractionField R t ω}
    (h : IsQuantumXMutation N t d ε k qk (fun i => toFractionField t ω (e t ω (b i))) X' μ)
    (hω : ∀ a c, ω a c = -ω c a) {m : ℕ} (hm : m * d k = N) (hm0 : 0 < m)
    (hdvd : ∀ a, (m : ℤ) ∣ ω (b k) a) {i : ι} (hi : i ≠ k) :
    μ (X' i) = dilogConjugation t hω (b k) hm0 hdvd
      (toFractionField t ω (e t ω (b i + max (ε i k) 0 • b k))) := by
  obtain ⟨-, hd, hroot, -, ⟨-, b', hb', hbb'⟩, -, -, hμ⟩ := h
  have hε : ω (b i) (b k) * d k = N * ε i k := by
    have hinj : ∀ j, b j = b' j := fun j => e_injective (toFractionField_injective (hbb' j))
    rw [hinj, hinj, hb', Matrix.smul_apply, nsmul_eq_mul]
  have hqk : qk = t ^ m := by
    have h := hroot 1 m (by rw [one_mul, hm])
    rwa [pow_one] at h
  have hdk : (d k : ℤ) ≠ 0 := by exact_mod_cast (hd k).ne'
  have hval : ω (b i) (b k) = m * ε i k := by
    rw [← hm] at hε
    push_cast at hε
    exact mul_right_cancel₀ hdk (by linear_combination hε)
  have hkk : ω (b k) (b k) = 0 := by
    have h := hω (b k) (b k)
    omega
  have hbk : b k ≠ 0 := b.ne_zero k
  rcases le_total (ε i k) 0 with h0 | h0
  · rw [(hμ i hi).1 h0, max_eq_right h0, zero_smul, add_zero,
      dilogConjugation_of_neg hω (b k) hm0 hdvd (r := (ε i k).natAbs) (by
        rw [hval]
        have h : ((ε i k).natAbs : ℤ) = -ε i k := by omega
        rw [h]
        ring)]
    congr 3
    funext a
    rw [hqk, Units.val_pow_eq_pow_val, ← pow_mul]
  · set s : ℕ := (ε i k).toNat with hs
    have hsε : (s : ℤ) = ε i k := Int.toNat_of_nonneg h0
    have habs : (ε i k).natAbs = s := by omega
    set x : FractionField R t ω := toFractionField t ω (e t ω (b k)) with hx
    have hx0 : x ≠ 0 := toFractionField_ne_zero (isUnit_e (R := R) (q := t) (ω := ω) (b k)).ne_zero
    have hfac : ∀ a : ℤ, dilogFactor (t ^ (-(m : ℤ))) x a ≠ 0 := fun a => by
      rw [hx, ← map_dilogFactor]
      exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hbk)
    have hP : ((List.range s).map fun j : ℕ => (1 : FractionField R t ω) +
        (((t⁻¹ : Rˣ) : R) ^ (m * (2 * j + 1))) • x).prod = dilogRatio (t ^ (-(m : ℤ))) x s := by
      rw [dilogRatio_natCast, dilogPoly_eq_prod_range]
      congr 2
      funext j
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul]
    have hQ : (((List.range s).map fun a : ℕ => 1 + (qk : R) ^ (2 * a + 1) • x⁻¹).prod)⁻¹ =
        dilogRatio (t ^ (-(m : ℤ))) x⁻¹ (-(s : ℤ)) := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, Nat.cast_zero, neg_zero, dilogRatio_zero, List.range_zero, List.map_nil,
          List.prod_nil, inv_one]
      · rw [dilogRatio_eq_prod, if_neg (by omega), neg_neg, Int.toNat_natCast]
        congr 3
        funext a
        have h2 : (2 * (a : ℤ) + 1) = ((2 * a + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hqk, ← zpow_mul, neg_mul_neg, zpow_mul, zpow_natCast, h2, zpow_natCast]
        simp only [Units.val_pow_eq_pow_val]
    have hkey := DilogTwist.ratio_inv_neg_mul_ratio hx0 hfac (s : ℤ)
    have hc : toFractionField t ω (e t ω (b i + max (ε i k) 0 • b k)) =
        ((t ^ (-((m : ℤ) * (s * s))) : Rˣ) : R) •
          (toFractionField t ω (e t ω (b i)) * x ^ (s : ℤ)) := by
      have hpow : x ^ s = toFractionField t ω (e t ω ((s : ℤ) • b k)) := by
        have h := eUnit_zpow (R := R) (q := t) (b k) hkk (s : ℤ)
        rw [hx, ← map_pow]
        exact congrArg (fun u : (QuantumTorus R t ω)ˣ => toFractionField t ω u)
          ((zpow_natCast _ s).symm.trans h)
      rw [zpow_natCast, hpow, FractionField.toFractionField_e_mul, smul_smul, ← Units.val_mul,
        ← zpow_add, map_zsmul, hval, smul_eq_mul, max_eq_left h0, ← hsε]
      have h : -((m : ℤ) * (s * s)) + s * (m * s) = 0 := by ring
      rw [h, zpow_zero, Units.val_one, one_smul]
    rw [(hμ i hi).2 h0, habs, hQ, dilogConjugation_of_pos hω hbk hm0 hdvd (r := s) (by
      rw [map_add, AddMonoidHom.add_apply, hval, max_eq_left h0, map_zsmul,
        AddMonoidHom.zsmul_apply, hkk, smul_zero, add_zero, hsε, mul_comm]), hP, hc]
    rw [eq_mul_inv_iff_mul_eq₀ (dilogRatio_ne_zero hfac _), mul_assoc, hkey, mul_smul_comm,
      ← zpow_mul, neg_mul]

end ClusterCoordinates

section BasedQuantumTorus

/-- The presentation of the quantum torus of an integral bilinear form by its monomials maps to
the skew field of fractions, monomials going to generators. -/
theorem exists_monomial_hom (β : LinearMap.BilinForm ℤ L) (hβ : ∀ a c, β a c = ω a c) :
    ∃ f : LinearMap.BilinForm.QuantumTorus R v β →ₐ[R] FractionField R v ω,
      ∀ a, f (LinearMap.BilinForm.QuantumTorus.monomial R v β a) =
        toFractionField v ω (e v ω a) := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => toFractionField v ω (e v ω a), ?_⟩,
    fun a => ?_⟩
  · rintro x y (⟨a, c, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [map_mul, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, FractionField.toFractionField_e_mul, hβ, Algebra.smul_def]
    · rw [FreeAlgebra.lift_ι_apply, e_zero, map_one, map_one]
  · rw [LinearMap.BilinForm.QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]

/-- **Agreement with the explicit formulas** of `Canon.RingTheory.ClusterAlgebra.QuantumSeed` on the
quantum torus presented by its monomials: the linear map with the products of binomials as
coefficients is the restriction of the automorphism `ρ_{b, ε}`. -/
theorem mutationMap_eq (β : LinearMap.BilinForm ℤ L) (hβ : ∀ a c, β a c = ω a c)
    (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (hb' : β b ≠ 0) (ε : ℤˣ)
    {f : LinearMap.BilinForm.QuantumTorus R v β →ₐ[R] FractionField R v ω}
    (hf : ∀ a, f (LinearMap.BilinForm.QuantumTorus.monomial R v β a) =
      toFractionField v ω (e v ω a)) (x : LinearMap.BilinForm.QuantumTorus R v β) :
    LinearMap.BilinForm.QuantumTorus.mutationMap f b hb' ε x = mutation v hω hb ε (f x) := by
  obtain ⟨d, hd, hdvd⟩ := exists_isLeast_dvd hb
  have hd0 : 0 < d := hd.1.1
  have hmin : ∀ c : L, (∀ a, β c a = ω b a ∨ β c a = -ω b a) →
      ((β.minPosPairing c : ℕ) : ℤ) = d := by
    intro c hc
    have hset : {n : ℕ | 0 < n ∧ ∃ a, β c a = n} = {n : ℕ | 0 < n ∧ ∃ a, ω b a = n} := by
      ext n
      refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩
      · rcases hc a with h | h
        · exact ⟨a, by rw [← ha, h]⟩
        · exact ⟨-a, by rw [map_neg, ← ha, h]⟩
      · rcases hc a with h | h
        · exact ⟨a, by rw [h, ha]⟩
        · exact ⟨-a, by rw [map_neg, h, neg_neg, ha]⟩
    have hleast : IsLeast {n : ℕ | 0 < n ∧ ∃ a, ω b a = n} d.toNat := by
      refine ⟨⟨by omega, ?_⟩, fun n hn => ?_⟩
      · obtain ⟨a, ha⟩ := hd.1.2
        exact ⟨a, by rw [ha, Int.toNat_of_nonneg hd0.le]⟩
      · obtain ⟨hn0, a, ha⟩ := hn
        have h := hd.2 ⟨by exact_mod_cast hn0, a, ha⟩
        omega
    rw [LinearMap.BilinForm.minPosPairing, hset, hleast.csInf_eq, Int.toNat_of_nonneg hd0.le]
  have hfactor : ∀ (c : L) (δ : ℤˣ) (r : ℕ), (∀ a, β c a = ω b a ∨ β c a = -ω b a) →
      f (LinearMap.BilinForm.QuantumTorus.mutationFactor v β r c δ) =
        ((List.range r).map fun p : ℕ => (1 : FractionField R v ω) +
          ((v ^ ((δ : ℤ) * (2 * p + 1) * d) : Rˣ) : R) •
            toFractionField v ω (e v ω ((δ : ℤ) • c))).prod := by
    intro c δ r hc
    rw [LinearMap.BilinForm.QuantumTorus.mutationFactor, map_list_prod, List.map_map,
      bind_pure_comp, List.map_eq_map, List.map_map]
    congr 2
    funext p
    rw [Function.comp_apply, Function.comp_apply, map_add, map_one, map_mul, AlgHom.commutes, hf,
      hmin c hc, Algebra.smul_def]
  have key : LinearMap.BilinForm.QuantumTorus.mutationMap f b hb' ε =
      (mutation v hω hb ε).toLinearMap ∘ₗ f.toLinearMap := by
    refine (LinearMap.BilinForm.QuantumTorus.basis v β).ext fun a => ?_
    have hba : LinearMap.BilinForm.QuantumTorus.basis v β a =
        LinearMap.BilinForm.QuantumTorus.monomial R v β a := by
      rw [LinearMap.BilinForm.QuantumTorus.basis]
      exact Module.Basis.mk_apply _ _ a
    have hdeg : β.pairingDegree b a = ω b a / d := by
      rw [LinearMap.BilinForm.pairingDegree, hmin b fun a => Or.inl (hβ b a), hβ]
    rw [LinearMap.BilinForm.QuantumTorus.mutationMap, Module.Basis.constr_basis, hdeg,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply, hba, hf]
    have hq : ω b a = (ω b a / d) * d := (Int.ediv_mul_cancel (hdvd a)).symm
    split_ifs with h
    · rw [hfactor b ε _ fun a => Or.inl (hβ b a)]
      refine (mutation_apply_of_neg hω hb ε hd ?_).symm
      rw [Int.toNat_of_nonneg (by omega), neg_mul, neg_neg]
      exact hq
    · rw [hfactor (-b) (-ε) _ fun a => Or.inr (by rw [map_neg, LinearMap.neg_apply, hβ]),
        Ring.inverse_eq_inv', Units.val_neg, neg_smul_neg]
      refine (mutation_apply_of_pos hω hb ε hd ?_).symm
      rw [Int.toNat_of_nonneg (by omega)]
      exact hq
  exact DFunLike.congr_fun key x

end BasedQuantumTorus

end Published2.QuantumTorus.MutationTest
