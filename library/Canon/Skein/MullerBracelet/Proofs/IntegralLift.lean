/-
A positive basis of the skein algebra over the Laurent polynomials in `q` that lifts the bracelets.
-/
import Canon.Algebra.PositiveBasis
import Canon.Lemmas.Skein.MullerBaseChangeRing
import Canon.Lemmas.Skein.MullerSpecialization
import Canon.Skein.MullerBracelet

/-!
# From the square root of `q` to `q`

The quantum bracelets of a marked surface lie in its skein algebra over the Laurent polynomials in
`v = q ^ (1 / 2)`. Each of them comes from the skein algebra over the Laurent polynomials in `q`,
up to a factor `v`. If the quantum bracelets are a positive basis over the Laurent polynomials in
`v`, the elements from which they come are a positive basis over the Laurent polynomials in `q`,
and the specialisation `q = 1` carries it bijectively onto the bracelets.

So the conjecture on the quantum bracelets gives the conjecture on a positive basis that lifts the
bracelets, surface by surface.

## Main results

* `FurtherProofs.MullerBracelet.exists_retraction`: a retraction of the coefficients gives a
  retraction of the skein modules.
* `FurtherProofs.MullerBracelet.exists_lift_of_isLaurentPositiveBasis`: the positive basis.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial Pointwise

namespace FurtherProofs.MullerBracelet

open _root_.Skein _root_.Skein.MullerSkein

section Coefficients

/-- The substitution `q ↦ v ^ 2` of Laurent polynomials. -/
def double : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

/-- The part of a Laurent polynomial in `v` of even exponents, as a Laurent polynomial in
`q = v ^ 2`. -/
def evenPart : ℤ[T;T⁻¹] →+ ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.comapDomainAddMonoidHom (fun n : ℤ => 2 * n) (mul_right_injective₀ two_ne_zero)

theorem coeff_evenPart (p : ℤ[T;T⁻¹]) (n : ℤ) : (evenPart p).coeff n = p.coeff (2 * n) :=
  rfl

theorem double_single (n a : ℤ) :
    double (.single n a) = .single (2 * n) a :=
  AddMonoidAlgebra.mapDomain_single

theorem coeff_single_mul (n a : ℤ) (p : ℤ[T;T⁻¹]) (k : ℤ) :
    (AddMonoidAlgebra.single n a * p).coeff k = a * p.coeff (k - n) :=
  AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff _ fun m _ => by omega

/-- The even part is linear over the Laurent polynomials in `q`. -/
theorem evenPart_double_mul (a c : ℤ[T;T⁻¹]) : evenPart (double a * c) = a * evenPart c := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
  | C_mul_T n a =>
    ext k
    rw [← LaurentPolynomial.single_eq_C_mul_T, double_single, coeff_evenPart, coeff_single_mul,
      coeff_single_mul, coeff_evenPart, mul_sub]

theorem evenPart_one : evenPart 1 = 1 := by
  ext k
  rw [coeff_evenPart, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
    LaurentPolynomial.T_apply]
  exact if_congr (by omega) rfl rfl

theorem evenPart_double (a : ℤ[T;T⁻¹]) : evenPart (double a) = a := by
  rw [← mul_one (double a), evenPart_double_mul, evenPart_one, mul_one]

theorem evenPart_mem_nonneg {p : ℤ[T;T⁻¹]} (hp : p ∈ LaurentPolynomial.nonneg ℤ) :
    evenPart p ∈ LaurentPolynomial.nonneg ℤ := fun n => hp (2 * n)

end Coefficients

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : _root_.Manifold.Orientation I S) (P : Set S)
  {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] {q : Rˣ} {q' : R'ˣ}

theorem mapRange_smul_mapRange (f : R →+* R') (e : R' →+ R) (he : ∀ a c, e (f a * c) = a * e c)
    {X : Type*} (c : R') (y : X →₀ R) :
    Finsupp.mapRange.addMonoidHom e (c • Finsupp.mapRange.linearMap f.toSemilinearMap y) =
      e c • y := by
  ext i
  simp [mul_comm c, he, mul_comm (e c)]

/-- A map of the coefficients that is linear over `R` carries relations to relations. -/
theorem mapRange_mem_mullerSubmodule (f : R →+* R') (hq : f (q : R) = (q' : R')) (e : R' →+ R)
    (he : ∀ a c, e (f a * c) = a * e c) {y : StatedTangle.Class I P Unit →₀ R'}
    (hy : y ∈ mullerSubmodule o P R' q') :
    Finsupp.mapRange.addMonoidHom e y ∈ mullerSubmodule o P R q := by
  have hinv := map_units_inv_eq f hq
  suffices h : ∀ c : R', Finsupp.mapRange.addMonoidHom e (c • y) ∈ mullerSubmodule o P R q by
    simpa using h 1
  induction hy using Submodule.span_induction with
  | mem y hy =>
    suffices h : ∃ z ∈ mullerSubmodule o P R q,
        Finsupp.mapRange.linearMap f.toSemilinearMap z = y by
      obtain ⟨z, hz, rfl⟩ := h
      exact fun c => mapRange_smul_mapRange f e he c z ▸ Submodule.smul_mem _ _ hz
    obtain ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) := hy
    · exact ⟨_, Submodule.subset_span (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩)),
        mapRange_single_sub_smul_sub_smul _ _ _ _ hq hinv⟩
    · exact ⟨_, Submodule.subset_span (Or.inl (Or.inr ⟨T, T', h, rfl⟩)),
        mapRange_single_add_smul _ _ _ (by rw [map_add, map_mul, map_mul, hq, hinv])⟩
    · exact ⟨_, Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩),
        (Finsupp.mapRange_single (f := f) (hf := map_zero _)).trans
          (congrArg (Finsupp.single _) (map_one f))⟩
  | zero => simp
  | add y z _ _ hy hz => exact fun c => by rw [smul_add, map_add]; exact add_mem (hy c) (hz c)
  | smul a y _ hy => exact fun c => by rw [smul_smul]; exact hy (c * a)

/-- **A retraction of the coefficients gives a retraction of the skein modules.** -/
theorem exists_retraction (f : R →+* R') (hq : f (q : R) = (q' : R')) (e : R' →+ R)
    (he : ∀ a c, e (f a * c) = a * e c) :
    ∃ ρ : _root_.Skein.MullerSkein o P R' q' →+ _root_.Skein.MullerSkein o P R q,
      ∀ (c : R') (x : _root_.Skein.MullerSkein o P R q),
        ρ (c • baseChange o P f hq x) = e c • x := by
  refine ⟨QuotientAddGroup.map (mullerSubmodule o P R' q').toAddSubgroup
    (mullerSubmodule o P R q).toAddSubgroup (Finsupp.mapRange.addMonoidHom e)
    fun y hy => mapRange_mem_mullerSubmodule o P f hq e he hy, fun c x => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (mullerSubmodule o P R q) x
  exact congrArg (Submodule.Quotient.mk (p := mullerSubmodule o P R q))
    (mapRange_smul_mapRange f e he c y)

end Retraction

section PositiveBasis

variable {A : Type*} [Ring A] [Algebra ℤ[T;T⁻¹] A] {ι : Type*}

/-- The members of a positive basis, as a set, are a positive basis. -/
theorem isLaurentPositiveBasis_range {x : ι → A} (h : Algebra.IsLaurentPositiveBasis ℤ x) :
    Algebra.IsLaurentPositiveBasis ℤ (fun b : range x => (b : A)) := by
  refine ⟨LinearIndependent.linearIndepOn_id h.1, by rw [Subtype.range_coe]; exact h.2.1, ?_⟩
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
  obtain ⟨m, hm, hij⟩ := h.2.2 i j
  refine ⟨m.mapDomain (rangeFactorization x), fun z => ?_, ?_⟩
  · obtain ⟨_, k, rfl⟩ := z
    have := Finsupp.mapDomain_apply (rangeFactorization_injective.2 h.1.injective) m k
    exact this ▸ hm k
  · exact hij.trans (Finsupp.sum_mapDomain_index (f := rangeFactorization x)
      (h := fun (z : range x) (c : ℤ[T;T⁻¹]) => c • (z : A)) (fun z => zero_smul _ (z : A))
      fun z a b => add_smul a b (z : A)).symm

end PositiveBasis

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : _root_.Manifold.Orientation I S) (P : Set S)

/-- Two changes of coefficients in a row are one. -/
theorem baseChange_baseChange {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
    {q : Rˣ} {q' : R'ˣ} {q'' : R''ˣ} (f : R →+* R') (hf : f (q : R) = (q' : R')) (g : R' →+* R'')
    (hg : g (q' : R') = (q'' : R'')) (h : R →+* R'') (hh : h (q : R) = (q'' : R''))
    (hgf : ∀ a, g (f a) = h a) (x : _root_.Skein.MullerSkein o P R q) :
    baseChange o P g hg (baseChange o P f hf x) = baseChange o P h hh x := by
  induction x using _root_.Skein.MullerSkein.induction_on with
  | hmk K => rw [baseChange_mk, baseChange_mk, baseChange_mk]
  | hzero => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smulₛₗ, hx, hgf]

/-- The variable of the Laurent polynomials, as a unit. -/
private abbrev 𝔮 : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit

theorem double_variable :
    double (𝔮 : ℤ[T;T⁻¹]) = ((𝔮 ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow]
  exact double_single 1 1

theorem val_variable_zpow (n : ℤ) :
    ((𝔮 ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, LaurentPolynomial.T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]
    congr 1
    refine (Units.eq_inv_of_mul_eq_one_right ?_).symm
    rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- **The bracelets come from the Laurent polynomials in `q`**, up to a factor `v`. -/
theorem exists_eq_smul_baseChange {μ : Set S →₀ ℕ}
    {b : _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] (𝔮 ^ 2)}
    (hb : IsBraceletClass o P ℤ[T;T⁻¹] 𝔮 μ b) :
    ∃ (e : ℤ) (x : _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] 𝔮),
      b = (LaurentPolynomial.T e : ℤ[T;T⁻¹]) • baseChange o P double double_variable x ∧
        (e = 0 ∨ e = 1) := by
  obtain ⟨-, -, ⟨n, y, hy⟩, h⟩ := hb
  have hb := h n y hy
  obtain ⟨k, C, γ, η, r, T, -, -, -, rfl⟩ := hy
  refine ⟨n % 2, ((𝔮 ^ (n / 2) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
    (List.ofFn fun i => if C i ∩ P = ∅ then
      Polynomial.aeval (mk o P ℤ[T;T⁻¹] 𝔮 (T i)) (Polynomial.Chebyshev.C ℤ[T;T⁻¹] (μ (C i)))
    else mk o P ℤ[T;T⁻¹] 𝔮 (T i) ^ μ (C i)).prod, ?_, by omega⟩
  rw [hb, map_smulₛₗ, baseChange_prod_ofFn, smul_smul, val_variable_zpow, val_variable_zpow]
  congr 1
  rw [LaurentPolynomial.T, LaurentPolynomial.T, LaurentPolynomial.T, double_single,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  omega

/-- The value at `1` of the variable. -/
theorem eval₂_variable :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (𝔮 : ℤ[T;T⁻¹]) = ((1 : ℤˣ) : ℤ) :=
  eval₂_isUnit_T_unit 1

theorem eval₂_variable_sq :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 ((𝔮 ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((1 : ℤˣ) : ℤ) := by
  rw [Units.val_pow_eq_pow_val, map_pow, eval₂_variable, Units.val_one, one_pow]

theorem eval₂_double (a : ℤ[T;T⁻¹]) : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (double a) =
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 a := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, double_single, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, one_zpow, one_zpow]

/-- A family over the Laurent polynomials in `q` that is a positive basis over the Laurent
polynomials in `v`, up to powers of `v`, is a positive basis. -/
theorem isLaurentPositiveBasis_of_eq_smul_baseChange {ι : Type*}
    {b : ι → _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] (𝔮 ^ 2)}
    {X : ι → _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] 𝔮} {e : ι → ℤ}
    (hX : ∀ i, b i =
      (LaurentPolynomial.T (e i) : ℤ[T;T⁻¹]) • baseChange o P double double_variable (X i))
    (hb : Algebra.IsLaurentPositiveBasis ℤ b) : Algebra.IsLaurentPositiveBasis ℤ X := by
  obtain ⟨ρ, hρ⟩ := exists_retraction o P double double_variable evenPart evenPart_double_mul
  have hbc : ∀ i, baseChange o P double double_variable (X i) =
      (LaurentPolynomial.T (-e i) : ℤ[T;T⁻¹]) • b i := fun i => by
    rw [hX i, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_smul]
  have hρ1 : ∀ x, ρ (baseChange o P double double_variable x) = x := fun x => by
    have := hρ 1 x
    rwa [one_smul, evenPart_one, one_smul] at this
  have hρb : ∀ c i, ρ (c • b i) = evenPart (c * LaurentPolynomial.T (e i)) • X i := fun c i => by
    rw [hX i, smul_smul]
    exact hρ _ _
  have hT : ∀ n : ℤ, (LaurentPolynomial.T n : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.nonneg ℤ :=
    fun n k => by
      rw [LaurentPolynomial.T_apply]
      split_ifs <;> decide
  refine ⟨linearIndependent_iff'.2 fun s g hg i hi => ?_, eq_top_iff.2 fun y _ => ?_,
    fun i j => ?_⟩
  · have h := congrArg (baseChange o P double double_variable) hg
    simp only [map_sum, map_smulₛₗ, hbc, smul_smul, map_zero] at h
    have h1 := congrArg (fun c => evenPart (c * LaurentPolynomial.T (e i)))
      (linearIndependent_iff'.1 hb.1 s _ h i hi)
    simpa only [mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      evenPart_double, mul_one, zero_mul, map_zero] using h1
  · obtain ⟨m, hm⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hb.2.1 ▸ Submodule.mem_top :
        baseChange o P double double_variable y ∈ Submodule.span ℤ[T;T⁻¹] (range b))
    rw [← hρ1 y, ← hm, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hρb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨m, hm, hij⟩ := hb.2.2 i j
    let f : ι → ℤ[T;T⁻¹] := fun k =>
      evenPart (LaurentPolynomial.T (-e i) * LaurentPolynomial.T (-e j) * m k *
        LaurentPolynomial.T (e k))
    have hf : ∀ k, f k ≠ 0 → k ∈ m.support := fun k hk => by
      rw [Finsupp.mem_support_iff]
      intro h
      exact hk (by simp only [f, h, mul_zero, zero_mul, map_zero])
    refine ⟨Finsupp.onFinset m.support f hf, fun k => evenPart_mem_nonneg
      (mul_mem (mul_mem (mul_mem (hT _) (hT _)) (hm k)) (hT _)), ?_⟩
    rw [Finsupp.onFinset_sum (g := fun k c => c • X k) hf fun k => zero_smul _ (X k),
      ← hρ1 (X i * X j), baseChange_mul, hbc, hbc, smul_mul_smul_comm, hij, Finsupp.sum,
      Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, hρb]

/-- **A positive basis over the Laurent polynomials in `q` that lifts the bracelets.** If the
quantum bracelets are a positive basis over the Laurent polynomials in `v = q ^ (1 / 2)`, and every
bracelet at `q = 1` is the value of one of them, then the skein algebra over the Laurent
polynomials in `q` has a positive basis that the specialisation `q = 1` carries bijectively onto
the bracelets. -/
theorem exists_lift_of_isLaurentPositiveBasis
    (hB : Algebra.IsLaurentPositiveBasis ℤ
      (fun b : {x | ∃ μ, IsBraceletClass o P ℤ[T;T⁻¹] 𝔮 μ x} =>
        (b : _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] (𝔮 ^ 2))))
    (hS : ∀ (μ : Set S →₀ ℕ) (x : _root_.Skein.MullerSkein o P ℤ 1),
      IsBraceletClass o P ℤ 1 μ x → ∃ ν b, IsBraceletClass o P ℤ[T;T⁻¹] 𝔮 ν b ∧
        baseChange o P (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) eval₂_variable_sq b = x) :
    ∃ B : Set (_root_.Skein.MullerSkein o P ℤ[T;T⁻¹] 𝔮),
      Algebra.IsLaurentPositiveBasis ℤ
        (fun b : B => (b : _root_.Skein.MullerSkein o P ℤ[T;T⁻¹] 𝔮)) ∧
      BijOn (specialize o P (1 : ℤˣ)) B
        {x : _root_.Skein.MullerSkein o P ℤ 1 | ∃ μ, IsBraceletClass o P ℤ 1 μ x} := by
  classical
  choose e X hX _ using fun b : {x | ∃ μ, IsBraceletClass o P ℤ[T;T⁻¹] 𝔮 μ x} =>
    exists_eq_smul_baseChange o P b.2.choose_spec
  have hpos := isLaurentPositiveBasis_of_eq_smul_baseChange o P hX hB
  have hli := hpos.1
  have hval : ∀ b, specialize o P (1 : ℤˣ) (X b) = baseChange o P
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) eval₂_variable_sq b.1 := fun b => by
    conv_rhs => rw [hX b, map_smulₛₗ, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
    exact (baseChange_baseChange o P _ _ _ _ _ _ eval₂_double _).symm.trans (one_smul ℤ _).symm
  refine ⟨range X, isLaurentPositiveBasis_range hpos, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨μ, hμ⟩ := b.2
    exact ⟨μ, hval b ▸ hμ.baseChange o P _ eval₂_variable⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
    by_contra hne
    have hbb : b ≠ b' := fun h => hne (congrArg X h)
    have hker : X b - X b' ∈ LinearMap.ker (baseChange o P
        (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (eval₂_isUnit_T_unit 1)) := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.2 h
    rw [ker_baseChange_eval₂, Submodule.mem_smul_pointwise_iff_exists] at hker
    obtain ⟨z, -, hz⟩ := hker
    obtain ⟨m, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hpos.2.1 ▸ Submodule.mem_top : z ∈ Submodule.span ℤ[T;T⁻¹] (range X))
    have h0 := hli (a₁ := (LaurentPolynomial.T 1 - LaurentPolynomial.C 1 : ℤ[T;T⁻¹]) • m)
      (a₂ := Finsupp.single b 1 - Finsupp.single b' 1) (by
        rw [map_smul, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          one_smul, one_smul]
        exact hz)
    have h1 := congrArg (fun m => LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (m b)) h0
    simp [hbb.symm] at h1
  · rintro x ⟨μ, hμ⟩
    obtain ⟨ν, b, hb, rfl⟩ := hS μ x hμ
    exact ⟨X ⟨b, ν, hb⟩, ⟨_, rfl⟩, hval _⟩

end Lift

end FurtherProofs.MullerBracelet
