import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.KashiwaraBasis
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

open LaurentPolynomial TensorProduct

namespace QuantumSLTwo

/-- The Laurent unit `T⁴` of `ℤ[T;T⁻¹]`: the library's `q` at the instance, the print's `q²` for
the print's `q = T 2`. A test object; it does not mention the definition. -/
def kashiwaraLaurentQ : (ℤ[T;T⁻¹])ˣ := (isUnit_T 1).unit ^ 4

/-- At the instance, `(q : k) = T 4`. -/
theorem kashiwaraLaurentQ_val : ((kashiwaraLaurentQ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T 4 := by
  rw [kashiwaraLaurentQ, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
  norm_num

/-- At the instance, `((q⁻¹ : kˣ) : k) = T (-4)`, from `T (-4) * T 4 = T 0 = 1`. Plumbing; it does
not mention the definition. -/
theorem kashiwaraLaurentQ_inv_val :
    ((kashiwaraLaurentQ⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-4) := by
  apply Units.inv_eq_of_mul_eq_one_left
  rw [kashiwaraLaurentQ_val, ← T_add]
  norm_num [T_zero]

/-- D1, relation (54) `ca = q² ac` in the library's letters at the instance:
`c * a = T 4 • (a * c)`. It guards `q ↔ q⁻¹`. See more: costantino-le-stated-skein, §3.4, Definition 1, relation (54), pdf p. 24. -/
theorem kashiwaraDict_ca :
    (gen 1 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 0 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 0 0 * gen 1 0) := by
  simpa only [map_mul, map_smul, kashiwaraLaurentQ_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.ca (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D1, relation (54) `db = q² bd` at the instance: `d * b = T 4 • (b * d)`.
See more: costantino-le-stated-skein, §3.4, Definition 1, relation (54), pdf p. 24. -/
theorem kashiwaraDict_db :
    (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 1 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 0 1 * gen 1 1) := by
  simpa only [map_mul, map_smul, kashiwaraLaurentQ_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.db (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D1, relation (54) `ba = q² ab` at the instance: `b * a = T 4 • (a * b)`.
See more: costantino-le-stated-skein, §3.4, Definition 1, relation (54), pdf p. 24. -/
theorem kashiwaraDict_ba :
    (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 0 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 0 0 * gen 0 1) := by
  simpa only [map_mul, map_smul, kashiwaraLaurentQ_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.ba (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D1, relation (54) `dc = q² cd` at the instance: `d * c = T 4 • (c * d)`.
See more: costantino-le-stated-skein, §3.4, Definition 1, relation (54), pdf p. 24. -/
theorem kashiwaraDict_dc :
    (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 0 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 1 0 * gen 1 1) := by
  simpa only [map_mul, map_smul, kashiwaraLaurentQ_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.dc (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D1, relation (55) `bc = cb` at the instance: `b * c = c * b`, the symmetric form of the
library's `Rel.cb`.
See more: costantino-le-stated-skein, §3.4, Definition 1, relation (55), pdf p. 24. -/
theorem kashiwaraDict_bc :
    (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 0 = gen 1 0 * gen 0 1 := by
  have h := RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.cb (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))
  simp only [map_mul] at h
  exact h.symm

/-- D1, relation (55) `ad − q⁻² bc = 1` at the instance: `a * d = 1 + T (-4) • (b * c)`.
See more: costantino-le-stated-skein, §3.4, Definition 1, relation (55), pdf p. 24. -/
theorem kashiwaraDict_ad :
    (gen 0 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 1 =
      1 + (T (-4) : ℤ[T;T⁻¹]) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one, kashiwaraLaurentQ_inv_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.ad (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D1, relation (55) `da − q² cb = 1` at the instance: `d * a = 1 + T 4 • (c * b)`. The library's
`Rel.da` has `b * c`, rewritten by `kashiwaraDict_bc`. See more: costantino-le-stated-skein, §3.4, Definition 1, relation (55), pdf p. 24. -/
theorem kashiwaraDict_da :
    (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 0 =
      1 + (T 4 : ℤ[T;T⁻¹]) • (gen 1 0 * gen 0 1) := by
  rw [← kashiwaraDict_bc]
  simpa only [map_mul, map_smul, map_add, map_one, kashiwaraLaurentQ_val] using
    RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Rel.da (k := ℤ[T;T⁻¹]) (q := kashiwaraLaurentQ))

/-- D2, the coproduct of `b` at the instance: `Δ(b) = a ⊗ b + b ⊗ d`. It guards the swap of `b`
and `c`.
See more: costantino-le-stated-skein, §3.4, Definition 1 (coproduct), pdf p. 24. -/
theorem kashiwaraDict_comul_b :
    comulAlgHom (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) =
      gen 0 0 ⊗ₜ gen 0 1 + gen 0 1 ⊗ₜ gen 1 1 := by
  simp only [comulAlgHom, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- P1, printed instance `α₊₋ · α₋₊ = α₋₊ · α₊₋`, through `φ` of Theorem 3.4: `b * c = c * b`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28. -/
theorem kashiwaraPrinted_bc :
    (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 0 = gen 1 0 * gen 0 1 :=
  kashiwaraDict_bc

/-- P1, printed instance `α₊₋ · α₋₋ = q⁻² α₋₋ · α₊₋`: `b * d = T (-4) • (d * b)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28. -/
theorem kashiwaraPrinted_bd :
    (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 1 =
      (T (-4) : ℤ[T;T⁻¹]) • (gen 1 1 * gen 0 1) := by
  rw [kashiwaraDict_db, smul_smul, ← T_add]
  norm_num [T_zero]

/-- P1, printed instance `α₋₋ · α₋₊ = q² α₋₊ · α₋₋`: `d * c = T 4 • (c * d)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28. -/
theorem kashiwaraPrinted_dc :
    (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 0 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 1 0 * gen 1 1) :=
  kashiwaraDict_dc

/-- P1, printed instance `α₊₋ · α₊₊ = q² α₊₊ · α₊₋`: `b * a = T 4 • (a * b)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28. -/
theorem kashiwaraPrinted_ba :
    (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 0 =
      (T 4 : ℤ[T;T⁻¹]) • (gen 0 0 * gen 0 1) :=
  kashiwaraDict_ba

/-- P1, printed instance `α₊₊ · α₋₊ = q⁻² α₋₊ · α₊₊`: `a * c = T (-4) • (c * a)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28. -/
theorem kashiwaraPrinted_ac :
    (gen 0 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 0 =
      (T (-4) : ℤ[T;T⁻¹]) • (gen 1 0 * gen 0 0) := by
  rw [kashiwaraDict_ca, smul_smul, ← T_add]
  norm_num [T_zero]

/-- P3, from (55): `a * d = 1 + T (-4) • (b * c)`. See more: costantino-le-stated-skein, §3.4, Definition 1, relation (55), pdf p. 24. -/
theorem kashiwaraPrinted_ad :
    (gen 0 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 1 1 =
      1 + (T (-4) : ℤ[T;T⁻¹]) • (gen 0 1 * gen 1 0) :=
  kashiwaraDict_ad

/-- P3, from (55): `d * a = 1 + T 4 • (c * b)`. See more: costantino-le-stated-skein, §3.4, Definition 1, relation (55), pdf p. 24. -/
theorem kashiwaraPrinted_da :
    (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) * gen 0 0 =
      1 + (T 4 : ℤ[T;T⁻¹]) • (gen 1 0 * gen 0 1) :=
  kashiwaraDict_da

/-- An example for `kashiwaraBasis`: `c * a`, the right-hand monomial of the printed
`a * c = q⁻² c * a`, lies in the set at the instance, in the first family with `(l, m, n) = (1, 1, 0)`.
Here the order of the factors bites, since `c * a = T 4 • (a * c)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem ca_mem_kashiwaraBasis :
    (gen 1 0 * gen 0 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
      kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  Or.inl ⟨1, 1, 0, by simp⟩

/-- For `kashiwaraBasis`: `d * b`, the right-hand monomial of the printed
`b * d = q⁻² d * b`, lies in the set at the instance, in the second family with
`(l, m, n) = (0, 1, 1)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem db_mem_kashiwaraBasis :
    (gen 1 1 * gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
      kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  Or.inr ⟨0, 1, 1, Nat.one_pos, by simp⟩

/-- For `kashiwaraBasis`: `c * b`, the right-hand monomial of the printed
`b * c = c * b`, lies in the set at the instance, in the first family with `(l, m, n) = (1, 0, 1)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem cb_mem_kashiwaraBasis :
    (gen 1 0 * gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
      kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  Or.inl ⟨1, 0, 1, by simp⟩

/-- For `kashiwaraBasis`: `c * d`, the right-hand monomial of the printed
`d * c = q² c * d`, lies in the set at the instance, in the second family with
`(l, m, n) = (1, 1, 0)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem cd_mem_kashiwaraBasis :
    (gen 1 0 * gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
      kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  Or.inr ⟨1, 1, 0, Nat.one_pos, by simp⟩

/-- For `kashiwaraBasis`: `a * b`, the right-hand monomial of the printed
`b * a = q² a * b`, lies in the set at the instance, in the first family with `(l, m, n) = (0, 1, 1)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem ab_mem_kashiwaraBasis :
    (gen 0 0 * gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
      kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  Or.inl ⟨0, 1, 1, by simp⟩

/-- Lemma E: writing the second family with `m ≥ 0` in place of the printed `m > 0` gives the same
set, at every commutative ring `k` and every unit `q`. The members with `m = 0` are `c^l b^n`,
first-family members with `m = 0`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem setOf_secondFamily_nonneg_eq_kashiwaraBasis (k : Type*) [CommRing k] (q : kˣ) :
    {x : QuantumSLTwo k q | (∃ l m n : ℕ, x = gen 1 0 ^ l * gen 0 0 ^ m * gen 0 1 ^ n) ∨
      (∃ l m n : ℕ, x = gen 1 0 ^ l * gen 1 1 ^ m * gen 0 1 ^ n)} = kashiwaraBasis k q := by
  ext x
  simp only [kashiwaraBasis, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨l, m, n, rfl⟩)
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inl ⟨l, 0, n, by simp⟩
      · exact Or.inr ⟨l, m, n, hm, rfl⟩
  · rintro (h | ⟨l, m, n, _, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, m, n, rfl⟩

/-- Lemma E2: exchanging `a` and `d` between the two families,
`{c^l d^m b^n : all l, m, n} ∪ {c^l a^m b^n : m > 0}`, gives the same set, at every commutative
ring `k` and every unit `q`. Both sets equal `{c^l a^m b^n} ∪ {c^l d^m b^n}` over all `l, m, n`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem setOf_familiesSwapped_eq_kashiwaraBasis (k : Type*) [CommRing k] (q : kˣ) :
    {x : QuantumSLTwo k q | (∃ l m n : ℕ, x = gen 1 0 ^ l * gen 1 1 ^ m * gen 0 1 ^ n) ∨
      (∃ l m n : ℕ, 0 < m ∧ x = gen 1 0 ^ l * gen 0 0 ^ m * gen 0 1 ^ n)} =
      kashiwaraBasis k q := by
  ext x
  simp only [kashiwaraBasis, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, _, rfl⟩)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inl ⟨l, 0, n, by simp⟩
      · exact Or.inr ⟨l, m, n, hm, rfl⟩
    · exact Or.inl ⟨l, m, n, rfl⟩
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, _, rfl⟩)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inl ⟨l, 0, n, by simp⟩
      · exact Or.inr ⟨l, m, n, hm, rfl⟩
    · exact Or.inl ⟨l, m, n, rfl⟩

/-- `1, a, b, c, d` lie in the set at the instance: `1, a, b, c` in the first family with
`(0,0,0), (0,1,0), (0,0,1), (1,0,0)`, and `d` in the second family with `(0,1,0)`.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem generators_mem_kashiwaraBasis :
    (1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈ kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ ∧
      (gen 0 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ ∧
      (gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ ∧
      (gen 1 0 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ ∧
      (gen 1 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  ⟨Or.inl ⟨0, 0, 0, by simp⟩, Or.inl ⟨0, 1, 0, by simp⟩, Or.inl ⟨0, 0, 1, by simp⟩,
    Or.inl ⟨1, 0, 0, by simp⟩, Or.inr ⟨0, 1, 0, Nat.one_pos, by simp⟩⟩

/-- `c^2 * a * b` lies in the set at the instance via `(2, 1, 1)` in the first family, and
`d^2 * b` via `(0, 2, 1)` in the second family.
See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
theorem monomials_mem_kashiwaraBasis :
    (gen 1 0 ^ 2 * gen 0 0 * gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ ∧
      (gen 1 1 ^ 2 * gen 0 1 : QuantumSLTwo ℤ[T;T⁻¹] kashiwaraLaurentQ) ∈
        kashiwaraBasis ℤ[T;T⁻¹] kashiwaraLaurentQ :=
  ⟨Or.inl ⟨2, 1, 1, by simp⟩, Or.inr ⟨0, 2, 1, two_pos, by simp⟩⟩

end QuantumSLTwo
