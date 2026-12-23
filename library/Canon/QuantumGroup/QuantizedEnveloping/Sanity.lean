/-
Tests of the quantized universal enveloping algebra `U_h(𝔤)` with its comultiplication.
-/
import Canon.QuantumGroup.QuantizedEnveloping
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingBialgebra
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingSlTwo
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingUhBEquiv
import Canon.Lemmas.Hadic.Antipode

namespace QuantumGroup

namespace QuantizedEnvelopingSanity

open PowerSeries quantizedEnveloping

/-- The left side `∑ₖ (-1)^k [n choose k]_v x^k y x^(n-k)` of the quantum Serre relation, in the
form of the source, for two elements `x`, `y` of an algebra over `ℂ⟦X⟧` and a unit `v` of
`ℂ⟦X⟧`; `[n choose k]_v` is the balanced Gaussian binomial coefficient. -/
noncomputable def serreSum {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] (v : (ℂ⟦X⟧)ˣ) (n : ℕ)
    (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : ℂ⟦X⟧) ^ k * qBinomial v n k) • (x ^ k * y * x ^ (n - k))

section Relations

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {I : Type*}
  (B : LinearMap.BilinForm ℂ 𝔥) (H : I → 𝔥) (A : Matrix I I ℤ)
  (hB : B.IsSymm) (hA : ∀ i j, (A i j : ℂ) * B (H i) (H i) = 2 * B (H i) (H j))

/-- The first component of the pair is the algebra `U_h(𝔤)` given by generators and
relations. -/
theorem fst_eq : (quantizedEnveloping B H A hB hA).1 = AlgCat.of ℂ⟦X⟧ (Carrier B H A) :=
  rfl

/-- The second component of the pair is the comultiplication. -/
theorem snd_eq : (quantizedEnveloping B H A hB hA).2 = comul B H A hB hA :=
  rfl

/-- The algebra `U_h(𝔤)` is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete_fst :
    IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (quantizedEnveloping B H A hB hA).1 :=
  instIsAdicComplete B H A

/-- The generators that come from `𝔥` depend linearly on the element of `𝔥`. -/
theorem cartan_linear (c : ℂ) (a b : 𝔥) :
    cartan B H A (a + b) = cartan B H A a + cartan B H A b ∧
      cartan B H A (c • a) = (C c : ℂ⟦X⟧) • cartan B H A a :=
  ⟨quantizedEnveloping.cartan_add B H A a b, quantizedEnveloping.cartan_smul B H A c a⟩

/-- Relation (1): `[a, b] = 0` for `a`, `b` in `𝔥`. -/
theorem relation_one (a b : 𝔥) :
    cartan B H A a * cartan B H A b - cartan B H A b * cartan B H A a = 0 :=
  sub_eq_zero.2 (cartan_mul_cartan B H A a b)

/-- Relation (2): `[a, X_i⁺] = (H_i, a) X_i⁺` and `[a, X_i⁻] = -(H_i, a) X_i⁻`. -/
theorem relation_two (a : 𝔥) (i : I) :
    cartan B H A a * pos B H A i - pos B H A i * cartan B H A a =
        (C (B (H i) a) : ℂ⟦X⟧) • pos B H A i ∧
      cartan B H A a * neg B H A i - neg B H A i * cartan B H A a =
        -((C (B (H i) a) : ℂ⟦X⟧) • neg B H A i) :=
  ⟨cartan_mul_pos_sub B H A a i, cartan_mul_neg_sub B H A a i⟩

/-- Relation (2) in the form of the source: when `H i` corresponds to the simple root `α i`
under the form, `[a, X_i⁺] = α_i(a) X_i⁺` and `[a, X_i⁻] = -α_i(a) X_i⁻`. -/
theorem relation_two_of_root (α : I → Module.Dual ℂ 𝔥) (hα : ∀ i a, B (H i) a = α i a) (a : 𝔥)
    (i : I) :
    cartan B H A a * pos B H A i - pos B H A i * cartan B H A a =
        (C (α i a) : ℂ⟦X⟧) • pos B H A i ∧
      cartan B H A a * neg B H A i - neg B H A i * cartan B H A a =
        -((C (α i a) : ℂ⟦X⟧) • neg B H A i) := by
  rw [← hα]
  exact ⟨cartan_mul_pos_sub B H A a i, cartan_mul_neg_sub B H A a i⟩

/-- Relation (3) for `i = j`: `[X_i⁺, X_i⁻]` is the sum of the series
`∑ₘ h^{2m} H_i^{2m+1} / (2^{2m} (2m+1)!)`, that is `2 sinh(h H_i / 2) / h`. -/
theorem relation_three (i : I) :
    pos B H A i * neg B H A i - neg B H A i * pos B H A i =
      Hadic.hsum (X : ℂ⟦X⟧) fun n =>
        if Even n then
          (C (((2 : ℂ) ^ n * (n + 1).factorial)⁻¹) : ℂ⟦X⟧) • cartan B H A (H i) ^ (n + 1)
        else 0 :=
  pos_mul_neg_sub B H A i

/-- Relation (3) for `i ≠ j`: `[X_i⁺, X_j⁻] = 0`. -/
theorem relation_three_of_ne (i j : I) (hij : i ≠ j) :
    pos B H A i * neg B H A j - neg B H A j * pos B H A i = 0 :=
  sub_eq_zero.2 (pos_mul_neg_of_ne B H A hij)

/-- Relation (3) multiplied by `h`: `h [X_i⁺, X_i⁻] = e^{h H_i / 2} - e^{-h H_i / 2}`. -/
theorem X_smul_relation_three (i : I) :
    (X : ℂ⟦X⟧) • (pos B H A i * neg B H A i - neg B H A i * pos B H A i) =
      expCartan B H A (1 / 2) (H i) - expCartan B H A (-(1 / 2)) (H i) := by
  rw [pos_mul_neg_sub, X_smul_sinhEval, expCartan_eq_expEval, expCartan_eq_expEval]

/-- Relation (3) modulo `h²`: `[X_i⁺, X_i⁻] = H_i + h² y`, the relation of the enveloping
algebra of `𝔤`. -/
theorem relation_three_mod (i : I) :
    ∃ y : Carrier B H A,
      pos B H A i * neg B H A i - neg B H A i * pos B H A i =
        cartan B H A (H i) + (X : ℂ⟦X⟧) ^ 2 • y := by
  refine ⟨Hadic.hsum (X : ℂ⟦X⟧) fun n =>
    if Even (n + 1 + 1) then
      (C (((2 : ℂ) ^ (n + 1 + 1) * (n + 1 + 1 + 1).factorial)⁻¹) : ℂ⟦X⟧) •
        cartan B H A (H i) ^ (n + 1 + 1 + 1)
    else 0, ?_⟩
  rw [pos_mul_neg_sub, sinhEval, Hadic.hsum_succ, Hadic.hsum_succ]
  simp [pow_two, mul_smul]

/-- Relation (4) in the form of the source, for the `X_i⁺` and for the `X_i⁻`: with
`n = 1 - A i j`, `∑ₖ (-1)^k [n choose k] (X_i^±)^k X_j^± (X_i^±)^(n-k) = 0` for `i ≠ j`, the
coefficient being the balanced Gaussian binomial coefficient at `e^{h (H_i, H_i) / 4}`. -/
theorem relation_four (i j : I) (hij : i ≠ j) :
    serreSum (expUnit (B (H i) (H i) / 4)) (1 - A i j).toNat (pos B H A i) (pos B H A j) = 0 ∧
      serreSum (expUnit (B (H i) (H i) / 4)) (1 - A i j).toNat (neg B H A i) (neg B H A j) =
        0 :=
  ⟨(sum_range_serre_eq_zero_iff _ _ _ _).2 (qSerre_pos B H A hij),
    (sum_range_serre_eq_zero_iff _ _ _ _).2 (qSerre_neg B H A hij)⟩

/-- The unit `e^{c h}` of `ℂ⟦X⟧` that enters relation (4) is the exponential series rescaled
by `c`. -/
theorem expUnit_eq (c : ℂ) : ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = rescale c (exp ℂ) :=
  rfl

/-- The coefficients of relation (4) are those of the source: with `q = e^{2 c h}`, the products
`G n k = [n choose k] · e^{c h k (n - k)}` of the balanced Gaussian binomial coefficients at
`e^{c h}` satisfy the recursion `G (n+1) (k+1) = q^(n-k) G n k + G n (k+1)` of the Gauss
polynomials at `q`, for `k ≤ n`. -/
theorem serre_coefficient_pascal (c : ℂ) (n k : ℕ) (hk : k ≤ n) :
    qBinomial (expUnit c) (n + 1) (k + 1) * rescale c (exp ℂ) ^ ((k + 1) * (n - k)) =
      rescale (2 * c) (exp ℂ) ^ (n - k) *
          (qBinomial (expUnit c) n k * rescale c (exp ℂ) ^ (k * (n - k))) +
        qBinomial (expUnit c) n (k + 1) * rescale c (exp ℂ) ^ ((k + 1) * (n - (k + 1))) := by
  have hw : rescale c (exp ℂ) = ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := rfl
  have hq : rescale (2 * c) (exp ℂ) = ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ 2 := by
    have h2 : expUnit (2 * c) = expUnit c ^ 2 := by
      rw [two_mul, expUnit_add, pow_two]
    change ((expUnit (2 * c) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = _
    rw [h2, Units.val_pow_eq_pow_val]
  have h1 : ((expUnit c ^ (-((k : ℤ) + 1)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
      (((expUnit c)⁻¹ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ (k + 1) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast
    rfl
  have h2 : ((expUnit c ^ ((n : ℤ) - (k : ℤ)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) =
      ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ (n - k) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Nat.cast_sub hk]
  have h3 : (((expUnit c)⁻¹ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ (k + 1) *
      ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ (k + 1) = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rw [qBinomial_succ_succ, h1, h2, hw, hq]
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · rw [qBinomial_eq_zero_of_lt _ (Nat.lt_succ_self k)]
    simp
  · obtain ⟨e, rfl⟩ : ∃ e, n = k + (e + 1) := ⟨n - k - 1, by omega⟩
    have e1 : k + (e + 1) - k = e + 1 := by omega
    have e2 : k + (e + 1) - (k + 1) = e := by omega
    rw [e1, e2]
    linear_combination
      (qBinomial (expUnit c) (k + (e + 1)) (k + 1) *
        ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ^ ((k + 1) * e)) * h3

/-- Relation (4) for `A i j = 0`: `X_i⁺` and `X_j⁺` commute. -/
theorem serre_pos_of_cartan_zero (i j : I) (hij : i ≠ j) (h0 : A i j = 0) :
    pos B H A i * pos B H A j = pos B H A j * pos B H A i := by
  have h := qSerre_pos B H A hij
  rw [h0] at h
  have h1 : (1 - (0 : ℤ)).toNat = 1 := rfl
  rw [h1] at h
  have h2 : pos B H A i * pos B H A j - pos B H A j * pos B H A i = 0 := by
    simpa [qSerre, Finset.sum_range_succ, sub_eq_add_neg] using h
  exact sub_eq_zero.1 h2

/-- Relation (4) for `A i j = 0`: `X_i⁻` and `X_j⁻` commute. -/
theorem serre_neg_of_cartan_zero (i j : I) (hij : i ≠ j) (h0 : A i j = 0) :
    neg B H A i * neg B H A j = neg B H A j * neg B H A i := by
  have h := qSerre_neg B H A hij
  rw [h0] at h
  have h1 : (1 - (0 : ℤ)).toNat = 1 := rfl
  rw [h1] at h
  have h2 : neg B H A i * neg B H A j - neg B H A j * neg B H A i = 0 := by
    simpa [qSerre, Finset.sum_range_succ, sub_eq_add_neg] using h
  exact sub_eq_zero.1 h2

/-- Relation (4) for `A i j = -1`, in its familiar form:
`(X_i⁺)² X_j⁺ - (v + v⁻¹) X_i⁺ X_j⁺ X_i⁺ + X_j⁺ (X_i⁺)² = 0` with `v = e^{h (H_i, H_i) / 4}`. -/
theorem serre_pos_of_cartan_neg_one (i j : I) (hij : i ≠ j) (h1 : A i j = -1) :
    pos B H A i ^ 2 * pos B H A j -
        (rescale (B (H i) (H i) / 4) (exp ℂ) + rescale (-(B (H i) (H i) / 4)) (exp ℂ)) •
          (pos B H A i * pos B H A j * pos B H A i) +
      pos B H A j * pos B H A i ^ 2 = 0 := by
  have h := qSerre_pos B H A hij
  rw [h1] at h
  have h2 : (1 - (-1 : ℤ)).toNat = 2 := rfl
  rw [h2] at h
  have e1 : qBinomial (expUnit (B (H i) (H i) / 4)) 2 1 =
      rescale (B (H i) (H i) / 4) (exp ℂ) + rescale (-(B (H i) (H i) / 4)) (exp ℂ) := by
    rw [qBinomial_one_right]
    exact (qInt_two _).trans (by rw [← expUnit_neg]; rfl)
  have e2 : qBinomial (expUnit (B (H i) (H i) / 4)) 2 2 = 1 := qBinomial_self _ 2
  rw [← h]
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right, e1, e2]
  simp only [pow_zero, pow_one, mul_one, one_mul, one_smul, zero_add, Nat.sub_zero,
    Nat.reduceSub, neg_mul, neg_smul, even_two, Even.neg_pow, one_pow]
  abel

end Relations

section Universal

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {I : Type*}
  (B : LinearMap.BilinForm ℂ 𝔥) (H : I → 𝔥) (A : Matrix I I ℤ)

/-- The series `2 sinh(h b / 2) / h` of an element `b` of a complete algebra is the sum
`∑ₘ h^{2m} b^{2m+1} / (2^{2m} (2m+1)!)`. -/
theorem sinhEval_eq_hsum {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R]
    [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R] (b : R) :
    sinhEval b =
      Hadic.hsum (X : ℂ⟦X⟧) fun n =>
        if Even n then (C (((2 : ℂ) ^ n * (n + 1).factorial)⁻¹) : ℂ⟦X⟧) • b ^ (n + 1) else 0 :=
  rfl

/-- The universal property: a map `f` on `𝔥` and families `p`, `m` in an algebra over `ℂ⟦X⟧`
that is separated and complete, which satisfy the relations (1) to (4) and the linearity of
`f`, come from exactly one algebra homomorphism on `U_h(𝔤)`. -/
theorem existsUnique_algHom {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R]
    [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R] (f : 𝔥 → R) (p m : I → R)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsmul : ∀ (c : ℂ) a, f (c • a) = (C c : ℂ⟦X⟧) • f a)
    (h1 : ∀ a b, f a * f b - f b * f a = 0)
    (h2 : ∀ a i, f a * p i - p i * f a = (C (B (H i) a) : ℂ⟦X⟧) • p i)
    (h2' : ∀ a i, f a * m i - m i * f a = -((C (B (H i) a) : ℂ⟦X⟧) • m i))
    (h3 : ∀ i, p i * m i - m i * p i = sinhEval (f (H i)))
    (h3' : ∀ i j, i ≠ j → p i * m j - m j * p i = 0)
    (h4 : ∀ i j, i ≠ j →
      serreSum (expUnit (B (H i) (H i) / 4)) (1 - A i j).toNat (p i) (p j) = 0)
    (h4' : ∀ i j, i ≠ j →
      serreSum (expUnit (B (H i) (H i) / 4)) (1 - A i j).toNat (m i) (m j) = 0) :
    ∃! φ : Carrier B H A →ₐ[ℂ⟦X⟧] R,
      (∀ a, φ (cartan B H A a) = f a) ∧ (∀ i, φ (pos B H A i) = p i) ∧
        ∀ i, φ (neg B H A i) = m i := by
  have hrel := preEval_eq_zero_of_relations (B := B) (H := H) (A := A) f p m hadd hsmul
    (fun a b => sub_eq_zero.1 (h1 a b)) h2 h2' h3 (fun i j hij => sub_eq_zero.1 (h3' i j hij))
    (fun i j hij => (sum_range_serre_eq_zero_iff _ _ _ _).1 (h4 i j hij))
    (fun i j hij => (sum_range_serre_eq_zero_iff _ _ _ _).1 (h4' i j hij))
  refine ⟨lift B H A f p m hrel, ⟨lift_cartan f p m hrel, lift_pos f p m hrel,
    lift_neg f p m hrel⟩, fun ψ hψ => ?_⟩
  exact hom_ext (fun a => (hψ.1 a).trans (lift_cartan f p m hrel a).symm)
    (fun i => (hψ.2.1 i).trans (lift_pos f p m hrel i).symm)
    (fun i => (hψ.2.2 i).trans (lift_neg f p m hrel i).symm)

end Universal

section Exponential

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {I : Type*}
  (B : LinearMap.BilinForm ℂ 𝔥) (H : I → 𝔥) (A : Matrix I I ℤ)

/-- The element `e^{s h a}` is the sum of the exponential series `∑ₙ (sⁿ / n!) hⁿ aⁿ`. -/
theorem expCartan_eq_hsum (s : ℂ) (a : 𝔥) :
    expCartan B H A s a =
      Hadic.hsum (X : ℂ⟦X⟧) fun n =>
        (C (s ^ n / n.factorial) : ℂ⟦X⟧) • cartan B H A a ^ n :=
  expCartan_eq_expEval s a

/-- `e^{0} = 1` and `e^{s h a} e^{t h a} = e^{(s + t) h a}`. -/
theorem expCartan_zero_add (s t : ℂ) (a : 𝔥) :
    expCartan B H A 0 a = 1 ∧
      expCartan B H A s a * expCartan B H A t a = expCartan B H A (s + t) a :=
  ⟨by rw [expCartan_eq_expEval, expEval_zero], expCartan_mul_expCartan s t a⟩

/-- `e^{s h a} = 1 + s h a + h² y`. -/
theorem expCartan_mod (s : ℂ) (a : 𝔥) :
    ∃ y : Carrier B H A,
      expCartan B H A s a = 1 + (C s * X : ℂ⟦X⟧) • cartan B H A a + (X : ℂ⟦X⟧) ^ 2 • y := by
  refine ⟨Hadic.hsum (X : ℂ⟦X⟧) fun n =>
    (C (s ^ (n + 1 + 1) / (n + 1 + 1).factorial) : ℂ⟦X⟧) • cartan B H A a ^ (n + 1 + 1), ?_⟩
  rw [expCartan_eq_expEval, expEval, Hadic.hsum_succ, Hadic.hsum_succ]
  have e0 : (C (s ^ 0 / (Nat.factorial 0 : ℂ)) : ℂ⟦X⟧) = 1 := by simp
  have e1 : (C (s ^ (0 + 1) / ((0 + 1).factorial : ℂ)) : ℂ⟦X⟧) = C s := by simp
  rw [e0, e1, pow_zero, one_smul, zero_add, pow_one, smul_add, smul_smul, smul_smul, ← pow_two,
    mul_comm (X : ℂ⟦X⟧) (C s), add_assoc]

/-- `e^{s h a} X_i⁺ = e^{s h (H_i, a)} X_i⁺ e^{s h a}` and
`e^{s h a} X_i⁻ = e^{-s h (H_i, a)} X_i⁻ e^{s h a}`. -/
theorem expCartan_mul_generator (s : ℂ) (a : 𝔥) (i : I) :
    expCartan B H A s a * pos B H A i =
        rescale (s * B (H i) a) (exp ℂ) • (pos B H A i * expCartan B H A s a) ∧
      expCartan B H A s a * neg B H A i =
        rescale (-(s * B (H i) a)) (exp ℂ) • (neg B H A i * expCartan B H A s a) :=
  ⟨expCartan_mul_pos s a i rfl, expCartan_mul_neg s a i rfl⟩

end Exponential

section Comultiplication

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {I : Type*}
  (B : LinearMap.BilinForm ℂ 𝔥) (H : I → 𝔥) (A : Matrix I I ℤ)
  (hB : B.IsSymm) (hA : ∀ i j, (A i j : ℂ) * B (H i) (H i) = 2 * B (H i) (H j))

/-- `Δ a = a ⊗̂ 1 + 1 ⊗̂ a` for `a` in `𝔥`. -/
theorem comul_cartan (a : 𝔥) :
    (quantizedEnveloping B H A hB hA).2 (cartan B H A a) =
      Hadic.tmul ℂ (cartan B H A a) 1 + Hadic.tmul ℂ 1 (cartan B H A a) :=
  quantizedEnveloping.comul_cartan hB hA a

/-- `Δ X_i⁺ = X_i⁺ ⊗̂ e^{h H_i / 4} + e^{-h H_i / 4} ⊗̂ X_i⁺`. -/
theorem comul_pos (i : I) :
    (quantizedEnveloping B H A hB hA).2 (pos B H A i) =
      Hadic.tmul ℂ (pos B H A i) (expCartan B H A (1 / 4) (H i)) +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i)) (pos B H A i) :=
  quantizedEnveloping.comul_pos hB hA i

/-- `Δ X_i⁻ = X_i⁻ ⊗̂ e^{h H_i / 4} + e^{-h H_i / 4} ⊗̂ X_i⁻`. -/
theorem comul_neg (i : I) :
    (quantizedEnveloping B H A hB hA).2 (neg B H A i) =
      Hadic.tmul ℂ (neg B H A i) (expCartan B H A (1 / 4) (H i)) +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i)) (neg B H A i) :=
  quantizedEnveloping.comul_neg hB hA i

/-- The comultiplication is determined by its values on the generators: an algebra
homomorphism to the completed tensor square with these values is `Δ`. -/
theorem comul_unique
    (Δ' : (quantizedEnveloping B H A hB hA).1 →ₐ[ℂ⟦X⟧]
      Hadic.completedTensor ℂ (quantizedEnveloping B H A hB hA).1
        (quantizedEnveloping B H A hB hA).1)
    (hc : ∀ a, Δ' (cartan B H A a) =
      Hadic.tmul ℂ (cartan B H A a) 1 + Hadic.tmul ℂ 1 (cartan B H A a))
    (hp : ∀ i, Δ' (pos B H A i) =
      Hadic.tmul ℂ (pos B H A i) (expCartan B H A (1 / 4) (H i)) +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i)) (pos B H A i))
    (hm : ∀ i, Δ' (neg B H A i) =
      Hadic.tmul ℂ (neg B H A i) (expCartan B H A (1 / 4) (H i)) +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i)) (neg B H A i)) :
    Δ' = (quantizedEnveloping B H A hB hA).2 :=
  hom_ext (fun a => (hc a).trans (comul_cartan B H A hB hA a).symm)
    (fun i => (hp i).trans (comul_pos B H A hB hA i).symm)
    fun i => (hm i).trans (comul_neg B H A hB hA i).symm

/-- The elements `e^{s h a}` are group-like: `Δ e^{s h a} = e^{s h a} ⊗̂ e^{s h a}`. -/
theorem comul_expCartan (s : ℂ) (a : 𝔥) :
    (quantizedEnveloping B H A hB hA).2 (expCartan B H A s a) =
      Hadic.tmul ℂ (expCartan B H A s a) (expCartan B H A s a) :=
  quantizedEnveloping.comul_expCartan hB hA s a

/-- In terms of `E_i = X_i⁺ e^{h H_i / 4}` and `K_i = e^{h H_i / 2}` the comultiplication takes
the form `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i`. -/
theorem comul_pos_mul_expCartan (i : I) :
    (quantizedEnveloping B H A hB hA).2 (pos B H A i * expCartan B H A (1 / 4) (H i)) =
      Hadic.tmul ℂ (pos B H A i * expCartan B H A (1 / 4) (H i))
          (expCartan B H A (1 / 2) (H i)) +
        Hadic.tmul ℂ 1 (pos B H A i * expCartan B H A (1 / 4) (H i)) := by
  have e1 : (1 / 4 : ℂ) + 1 / 4 = 1 / 2 := by norm_num
  have e2 : (-(1 / 4) : ℂ) + 1 / 4 = 0 := by norm_num
  have h : comul B H A hB hA (pos B H A i * expCartan B H A (1 / 4) (H i)) =
      Hadic.tmul ℂ (pos B H A i * expCartan B H A (1 / 4) (H i))
          (expCartan B H A (1 / 2) (H i)) +
        Hadic.tmul ℂ 1 (pos B H A i * expCartan B H A (1 / 4) (H i)) := by
    rw [map_mul, quantizedEnveloping.comul_pos, quantizedEnveloping.comul_expCartan, comulRoot,
      add_mul, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, expCartan_mul_expCartan,
      expCartan_mul_expCartan, e1, e2, expCartan_zero]
  exact h

/-- In terms of `F_i = e^{-h H_i / 4} X_i⁻` and `K_i⁻¹ = e^{-h H_i / 2}` the comultiplication
takes the form `Δ F_i = F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i`. -/
theorem comul_expCartan_mul_neg (i : I) :
    (quantizedEnveloping B H A hB hA).2 (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) =
      Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) 1 +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 2)) (H i))
          (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) := by
  have e1 : (-(1 / 4) : ℂ) + -(1 / 4) = -(1 / 2) := by norm_num
  have e2 : (-(1 / 4) : ℂ) + 1 / 4 = 0 := by norm_num
  have h : comul B H A hB hA (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) =
      Hadic.tmul ℂ (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) 1 +
        Hadic.tmul ℂ (expCartan B H A (-(1 / 2)) (H i))
          (expCartan B H A (-(1 / 4)) (H i) * neg B H A i) := by
    rw [map_mul, quantizedEnveloping.comul_neg, quantizedEnveloping.comul_expCartan, comulRoot,
      mul_add, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, expCartan_mul_expCartan,
      expCartan_mul_expCartan, e1, e2, expCartan_zero]
  exact h

/-- `e^{h H / 4} - e^{-h H / 4} = (h / 2) H + h² y`. -/
theorem expCartan_sub_expCartan_mod (a : 𝔥) :
    ∃ y : Carrier B H A,
      expCartan B H A (1 / 4) a - expCartan B H A (-(1 / 4)) a =
        (C (1 / 2) * X : ℂ⟦X⟧) • cartan B H A a + (X : ℂ⟦X⟧) ^ 2 • y := by
  obtain ⟨y₁, h₁⟩ := expCartan_mod B H A (1 / 4) a
  obtain ⟨y₂, h₂⟩ := expCartan_mod B H A (-(1 / 4)) a
  refine ⟨y₁ - y₂, ?_⟩
  have e : (C (1 / 2 : ℂ) : ℂ⟦X⟧) = C (1 / 4) - C (-(1 / 4)) := by
    rw [← map_sub]
    norm_num
  rw [h₁, h₂, e, smul_sub, sub_mul, sub_smul]
  abel

/-- Modulo `h` the generators `X_i⁺` and `X_i⁻` are primitive, as in the enveloping algebra
`U(𝔤)` with its cocommutative comultiplication:
`Δ X_i^± = X_i^± ⊗̂ 1 + 1 ⊗̂ X_i^± + h z`. -/
theorem comul_generator_mod (i : I) :
    (∃ z : Hadic.completedTensor ℂ (Carrier B H A) (Carrier B H A),
        comul B H A hB hA (pos B H A i) =
          Hadic.tmul ℂ (pos B H A i) 1 + Hadic.tmul ℂ 1 (pos B H A i) + (X : ℂ⟦X⟧) • z) ∧
      ∃ z : Hadic.completedTensor ℂ (Carrier B H A) (Carrier B H A),
        comul B H A hB hA (neg B H A i) =
          Hadic.tmul ℂ (neg B H A i) 1 + Hadic.tmul ℂ 1 (neg B H A i) + (X : ℂ⟦X⟧) • z := by
  obtain ⟨y₁, h₁⟩ := expCartan_mod B H A (1 / 4) (H i)
  obtain ⟨y₂, h₂⟩ := expCartan_mod B H A (-(1 / 4)) (H i)
  have e₁ : expCartan B H A (1 / 4) (H i) =
      1 + (X : ℂ⟦X⟧) • ((C (1 / 4) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₁) := by
    rw [h₁, smul_add, smul_smul, smul_smul, ← pow_two, mul_comm (X : ℂ⟦X⟧), add_assoc]
  have e₂ : expCartan B H A (-(1 / 4)) (H i) =
      1 + (X : ℂ⟦X⟧) • ((C (-(1 / 4)) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₂) := by
    rw [h₂, smul_add, smul_smul, smul_smul, ← pow_two, mul_comm (X : ℂ⟦X⟧), add_assoc]
  refine ⟨⟨Hadic.tmul ℂ (pos B H A i)
      ((C (1 / 4) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₁) +
    Hadic.tmul ℂ ((C (-(1 / 4)) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₂)
      (pos B H A i), ?_⟩, ⟨Hadic.tmul ℂ (neg B H A i)
      ((C (1 / 4) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₁) +
    Hadic.tmul ℂ ((C (-(1 / 4)) : ℂ⟦X⟧) • cartan B H A (H i) + (X : ℂ⟦X⟧) • y₂)
      (neg B H A i), ?_⟩⟩
  · rw [quantizedEnveloping.comul_pos, comulRoot, e₁, e₂, Hadic.tmul_add, Hadic.add_tmul,
      Hadic.tmul_smul, Hadic.smul_tmul, smul_add]
    abel
  · rw [quantizedEnveloping.comul_neg, comulRoot, e₁, e₂, Hadic.tmul_add, Hadic.add_tmul,
      Hadic.tmul_smul, Hadic.smul_tmul, smul_add]
    abel

/-- The comultiplication is cocommutative modulo `h`, and its antisymmetric part at first
order is the cobracket of the Lie bialgebra:
`Δ X_i⁺ - Δᵒᵖ X_i⁺ = (h / 2) (X_i⁺ ⊗̂ H_i - H_i ⊗̂ X_i⁺) + h² z`. -/
theorem comul_pos_sub_flip (i : I) :
    ∃ z : Hadic.completedTensor ℂ (Carrier B H A) (Carrier B H A),
      comul B H A hB hA (pos B H A i) -
          Hadic.completedTensorComm ℂ (Carrier B H A) (Carrier B H A)
            (comul B H A hB hA (pos B H A i)) =
        (C (1 / 2) * X : ℂ⟦X⟧) •
            (Hadic.tmul ℂ (pos B H A i) (cartan B H A (H i)) -
              Hadic.tmul ℂ (cartan B H A (H i)) (pos B H A i)) +
          (X : ℂ⟦X⟧) ^ 2 • z := by
  obtain ⟨y, hy⟩ := expCartan_sub_expCartan_mod B H A (H i)
  refine ⟨Hadic.tmul ℂ (pos B H A i) y - Hadic.tmul ℂ y (pos B H A i), ?_⟩
  have h : comul B H A hB hA (pos B H A i) -
      Hadic.completedTensorComm ℂ (Carrier B H A) (Carrier B H A)
        (comul B H A hB hA (pos B H A i)) =
      Hadic.tmul ℂ (pos B H A i)
          (expCartan B H A (1 / 4) (H i) - expCartan B H A (-(1 / 4)) (H i)) -
        Hadic.tmul ℂ (expCartan B H A (1 / 4) (H i) - expCartan B H A (-(1 / 4)) (H i))
          (pos B H A i) := by
    rw [quantizedEnveloping.comul_pos, comulRoot, map_add, Hadic.completedTensorComm_tmul,
      Hadic.completedTensorComm_tmul, sub_eq_add_neg (expCartan B H A (1 / 4) (H i)),
      Hadic.tmul_add, Hadic.add_tmul, ← neg_one_smul ℂ⟦X⟧ (expCartan B H A (-(1 / 4)) (H i)),
      Hadic.tmul_smul, Hadic.smul_tmul]
    simp only [neg_smul, one_smul]
    abel
  refine h.trans ?_
  rw [hy, Hadic.tmul_add, Hadic.add_tmul, Hadic.tmul_smul, Hadic.tmul_smul, Hadic.smul_tmul,
    Hadic.smul_tmul, smul_sub, smul_sub]
  abel

/-- The counit of `U_h(𝔤)` is the algebra homomorphism to `ℂ⟦X⟧` that kills the generators. -/
theorem counit_generators (a : 𝔥) (i : I) :
    counit B H A (cartan B H A a) = 0 ∧ counit B H A (pos B H A i) = 0 ∧
      counit B H A (neg B H A i) = 0 :=
  ⟨counit_cartan B H A a, counit_pos B H A i, counit_neg B H A i⟩

/-- The pair `(U_h(𝔤), Δ)` is a bialgebra for the completed tensor product: `Δ` is
coassociative, and the counit satisfies `(ε ⊗̂ id) ∘ Δ = id = (id ⊗̂ ε) ∘ Δ`. -/
theorem isBialgebra_comul_counit : Hadic.IsBialgebra ℂ (comul B H A hB hA) (counit B H A) :=
  isBialgebra hB hA

end Comultiplication

section SlTwo

/-- The data of `𝔰𝔩₂`: the Cartan subalgebra is the line of the matrices `z · diag(1, -1)`, in
the coordinate `z`, with the trace form `(x, y) = 2 x y`; the element that corresponds to the
simple root is `diag(1, -1)`, of coordinate `1`, and the Cartan matrix is `(2)`. -/
theorem slTwo_data (x y : ℂ) :
    SlTwo.form x y = 2 * (x * y) ∧ SlTwo.coroot () = 1 ∧ SlTwo.cartanMatrix () () = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The vector representation of `U_h(𝔰𝔩₂)`: there is an algebra homomorphism to the `2 × 2`
matrices over `ℂ⟦X⟧` with `z · diag(1, -1) ↦ z · diag(1, -1)`, `X⁺ ↦ !![0, 1; 0, 0]` and
`X⁻ ↦ !![0, 0; κ, 0]`, where `κ = 2 sinh(h / 2) / h = ∑ₘ h^{2m} / (2^{2m} (2m+1)!)`. -/
theorem exists_slTwo_representation :
    ∃ ρ : Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix →ₐ[ℂ⟦X⟧]
        Matrix (Fin 2) (Fin 2) ℂ⟦X⟧,
      (∀ z : ℂ, ρ (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix z) =
          !![C z, 0; 0, -C z]) ∧
        ρ (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = !![0, 1; 0, 0] ∧
        ρ (neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) =
          !![0, 0; PowerSeries.mk fun m =>
            if Even m then ((2 : ℂ) ^ m * (m + 1).factorial)⁻¹ else 0, 0] := by
  have hrel := preEval_eq_zero_of_relations (B := SlTwo.form) (H := SlTwo.coroot)
    (A := SlTwo.cartanMatrix) SlTwo.cartanMat (fun _ => SlTwo.posMat) (fun _ => SlTwo.negMat)
    SlTwo.cartanMat_add SlTwo.cartanMat_smul SlTwo.cartanMat_mul_cartanMat
    (fun a _ => SlTwo.cartanMat_mul_posMat_sub a) (fun a _ => SlTwo.cartanMat_mul_negMat_sub a)
    (fun _ => SlTwo.posMat_mul_negMat_sub) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  exact ⟨lift SlTwo.form SlTwo.coroot SlTwo.cartanMatrix _ _ _ hrel,
    fun z => (lift_cartan _ _ _ hrel z).trans (SlTwo.cartanMat_eq z),
    lift_pos _ _ _ hrel (), lift_neg _ _ _ hrel ()⟩

/-- In `U_h(𝔰𝔩₂)` the generators `X⁺` and `X⁻` do not commute. -/
theorem slTwo_pos_mul_neg_ne :
    pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix () *
        neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix () ≠
      neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix () *
        pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix () := by
  obtain ⟨ρ, -, hp, hm⟩ := exists_slTwo_representation
  intro h
  have h1 := congrArg ρ h
  rw [map_mul, map_mul, hp, hm] at h1
  exact SlTwo.posMat_mul_negMat_ne h1

/-- No power of `h` kills `U_h(𝔰𝔩₂)`. -/
theorem slTwo_X_pow_smul_one_ne_zero (n : ℕ) :
    (X : ℂ⟦X⟧) ^ n • (1 : Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix) ≠ 0 := by
  obtain ⟨ρ, -, -, -⟩ := exists_slTwo_representation
  intro h
  have h1 := congrArg ρ h
  rw [map_smul, map_one, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- The Cartan subalgebra of `𝔰𝔩₂` embeds in `U_h(𝔰𝔩₂)`. -/
theorem slTwo_cartan_injective :
    Function.Injective (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix) := by
  obtain ⟨ρ, hc, -, -⟩ := exists_slTwo_representation
  intro x y h
  have h1 := congrArg ρ h
  rw [hc, hc] at h1
  have h2 := congrFun (congrFun h1 0) 0
  exact C_injective (by simpa using h2)

/-- The undeformed matrices of `𝔰𝔩₂` do not give a representation of `U_h(𝔰𝔩₂)`: no algebra
homomorphism sends `diag(1, -1)`, `X⁺`, `X⁻` to `!![1, 0; 0, -1]`, `!![0, 1; 0, 0]`,
`!![0, 0; 1, 0]`. -/
theorem not_exists_slTwo_classical_representation :
    ¬ ∃ ρ : Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix →ₐ[ℂ⟦X⟧]
        Matrix (Fin 2) (Fin 2) ℂ⟦X⟧,
      ρ (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix 1) = !![1, 0; 0, -1] ∧
        ρ (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = !![0, 1; 0, 0] ∧
        ρ (neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = !![0, 0; 1, 0] := by
  rintro ⟨ρ, hc, hp, hm⟩
  have h := congrArg ρ (pos_mul_neg_sub SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ())
  rw [map_sub, map_mul, map_mul, map_sinhEval, hp, hm] at h
  have hc' : ρ (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix (SlTwo.coroot ())) =
      SlTwo.cartanMat 1 := hc.trans SlTwo.cartanMat_one.symm
  rw [hc'] at h
  exact SlTwo.classical_mul_sub_ne h

/-- The counit is the only character of `U_h(𝔰𝔩₂)`: an algebra homomorphism to `ℂ⟦X⟧` sends
`𝔥`, `X⁺` and `X⁻` to `0`. -/
theorem slTwo_algHom_generators
    (χ : Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix →ₐ[ℂ⟦X⟧] ℂ⟦X⟧) :
    (∀ a : ℂ, χ (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix a) = 0) ∧
      χ (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = 0 ∧
      χ (neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = 0 := by
  have h2 : (C (SlTwo.form (SlTwo.coroot ()) 1) : ℂ⟦X⟧) = C 2 := by
    rw [SlTwo.form_apply, SlTwo.coroot, mul_one, mul_one]
  have h0 : (C (2 : ℂ) : ℂ⟦X⟧) ≠ 0 := fun h =>
    two_ne_zero (C_injective (h.trans (map_zero C).symm))
  have hp : χ (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = 0 := by
    have h := congrArg χ (cartan_mul_pos_sub SlTwo.form SlTwo.coroot SlTwo.cartanMatrix 1 ())
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_smul, h2, smul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h0
  have hm : χ (neg SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) = 0 := by
    have h := congrArg χ (cartan_mul_neg_sub SlTwo.form SlTwo.coroot SlTwo.cartanMatrix 1 ())
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_neg, map_smul, h2, smul_eq_mul,
      zero_eq_neg] at h
    exact (mul_eq_zero.1 h).resolve_left h0
  have hc : χ (cartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix 1) = 0 := by
    have h := congrArg χ (pos_mul_neg_sub SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ())
    rw [map_sub, map_mul, map_mul, hp, hm, mul_zero, sub_zero, map_sinhEval] at h
    exact sinhEval_eq_zero_iff.1 h.symm
  refine ⟨fun a => ?_, hp, hm⟩
  have h := cartan_smul SlTwo.form SlTwo.coroot SlTwo.cartanMatrix a 1
  rw [smul_eq_mul, mul_one] at h
  rw [h, map_smul, hc, smul_zero]

/-- The comultiplication of `U_h(𝔰𝔩₂)` is not cocommutative: the flip of the completed tensor
square moves `Δ X⁺`. -/
theorem slTwo_comul_pos_ne_flip :
    Hadic.completedTensorComm ℂ (Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix)
        (Carrier SlTwo.form SlTwo.coroot SlTwo.cartanMatrix)
        (comul SlTwo.form SlTwo.coroot SlTwo.cartanMatrix SlTwo.form_isSymm
          SlTwo.cartanMatrix_mul_form (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ())) ≠
      comul SlTwo.form SlTwo.coroot SlTwo.cartanMatrix SlTwo.form_isSymm
        SlTwo.cartanMatrix_mul_form (pos SlTwo.form SlTwo.coroot SlTwo.cartanMatrix ()) := by
  obtain ⟨ρ, hc, hp, -⟩ := exists_slTwo_representation
  have hE : ∀ s : ℂ, ρ (expCartan SlTwo.form SlTwo.coroot SlTwo.cartanMatrix s
      (SlTwo.coroot ())) = expEval s (SlTwo.cartanMat 1) := fun s => by
    rw [expCartan_eq_expEval, map_expEval]
    congr 1
    exact (hc 1).trans (SlTwo.cartanMat_eq 1).symm
  intro h
  have h1 := congrArg (fun w => Hadic.mulMap ℂ LinearMap.id LinearMap.id
    (Hadic.completedTensorMap ℂ ρ ρ w)) h
  simp only [quantizedEnveloping.comul_pos, comulRoot, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply, hE, hp] at h1
  exact SlTwo.posMat_mul_expEval_add_ne (by rw [← SlTwo.posMat] at h1; rw [← h1, add_comm])

end SlTwo

section CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The scalar `c_i` of the comparison homomorphism to the `h`-adic quantum group of a Cartan
datum satisfies `h c_i = e^{d_i h} - 1`. -/
theorem X_mul_uhScalar (i : I) : X * uhScalar D i = rescale (D.d i : ℂ) (exp ℂ) - 1 := by
  have h := UhB.two_mul_sinhc_subst (A := ℂ) (c := X) ((D.d i : ℂ) / 2) (by simp)
  have e2 : (2 : ℂ⟦X⟧) * C ((D.d i : ℂ) / 2) = C (D.d i : ℂ) := by
    rw [← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 2, ← map_mul]
    congr 1
    ring
  have hx : X * (C (D.d i : ℂ) * (UhB.sinhc ℂ).subst (X * C ((D.d i : ℂ) / 2))) =
      ((expUnit ((D.d i : ℂ) / 2) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) -
        ((expUnit (-((D.d i : ℂ) / 2)) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    rw [expUnit_val, expUnit_val, rescale_eq_subst, rescale_eq_subst, smul_eq_C_mul,
      smul_eq_C_mul, map_neg, neg_mul, ← h, ← e2, mul_comm X (C ((D.d i : ℂ) / 2))]
    ring
  rw [uhScalar, mul_left_comm, hx, mul_sub, ← Units.val_mul, ← Units.val_mul, ← expUnit_add,
    ← expUnit_add, add_neg_cancel, expUnit_zero, Units.val_one, add_halves, expUnit_val]

variable [Fintype I] [DecidableEq I]

/-- Comparison with the `h`-adic quantum group `UhB` of a Cartan datum `D` on a finite set.
Take for `𝔥` the span of the simple coroots `h_i`, with the form `(h_i, h_j) = a_ji / d_i` and
`H_i = d_i h_i`.  There is an isomorphism of algebras from `U_h(𝔤)` to `UhB` at `q = e^{-h / 2}`
that sends `∑ a_i h_i` to `∑ a_i H i`, `X_i⁺` to `E_i e^{h H_i / 4}` and `X_i⁻` to
`c_i F_i e^{-h H_i / 4}`, where `h c_i = e^{d_i h} - 1`, and that carries the comultiplication of
`U_h(𝔤)` to the coproduct of `UhB`. -/
theorem exists_algHom_uhB :
    ∃ φ : Carrier (Matrix.toBilin' (Matrix.of fun i j => (D.cartan j i : ℂ) / D.d i))
        (fun i => Pi.single i (D.d i : ℂ)) D.cartan →ₐ[ℂ⟦X⟧] UhB ℂ D (C (-(1 / 2) : ℂ)),
      Function.Bijective φ ∧
      (∀ a : I → ℂ, φ (cartan _ _ _ a) =
        ∑ i, (C (a i) : ℂ⟦X⟧) • UhB.H ℂ D (C (-(1 / 2) : ℂ)) i) ∧
      (∀ i, φ (pos _ _ _ i) = UhB.E ℂ D (C (-(1 / 2) : ℂ)) i *
        φ (expCartan _ _ _ (1 / 4) (Pi.single i (D.d i : ℂ)))) ∧
      (∀ i, (X : ℂ⟦X⟧) • φ (neg _ _ _ i) =
        (rescale (D.d i : ℂ) (exp ℂ) - 1) • (UhB.F ℂ D (C (-(1 / 2) : ℂ)) i *
          φ (expCartan _ _ _ (-(1 / 4)) (Pi.single i (D.d i : ℂ))))) ∧
      ∀ x, UhB.comul ℂ D (C (-(1 / 2) : ℂ)) (φ x) = Hadic.completedTensorMap ℂ φ φ
        (comul _ _ _ (corootForm_isSymm D) (cartan_mul_corootForm D) x) := by
  refine ⟨toUh D, toUh_bijective D, toUh_cartan D, fun i => ?_, fun i => ?_, comul_toUh D⟩
  · exact (toUh_pos D i).trans (congrArg (fun z => UhB.E ℂ D uhT i * z)
      (toUh_expCartan D (1 / 4) (rootVector D i)).symm)
  · have h : (X : ℂ⟦X⟧) • uhNeg D i = (rescale (D.d i : ℂ) (exp ℂ) - 1) •
        (UhB.F ℂ D uhT i * expEval (-(1 / 4)) (uhCartan D (rootVector D i))) := by
      rw [uhNeg, smul_smul, X_mul_uhScalar]
    exact (congrArg (fun z => (X : ℂ⟦X⟧) • z) (toUh_neg D i)).trans (h.trans (congrArg (fun z =>
      (rescale (D.d i : ℂ) (exp ℂ) - 1) • (UhB.F ℂ D uhT i * z))
      (toUh_expCartan D (-(1 / 4)) (rootVector D i)).symm))

end CartanDatum

end QuantizedEnvelopingSanity

end QuantumGroup
