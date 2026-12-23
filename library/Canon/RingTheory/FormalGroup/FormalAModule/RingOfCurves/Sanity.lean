import Canon.Lemmas.ComplementaryLemmas.FormalGroup.EqualResidueFields
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.GlobalLaw
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.GlobalLubinTate
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HarmonicSeries
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UnequalResidueFields
import Canon.RingTheory.FormalGroup.FormalAModule.RingOfCurves
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Index

noncomputable section

universe u v

open IsDedekindDomain IsLocalRing

namespace FormalAModule.RingOfCurvesSanity

section Special

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Characterisation: `G_π` has `A`-logarithm `g_π = X + π⁻¹X^q + ⋯` as soon as some formal
`A`-module over `A` has (the functional equation lemma supplies one). -/
theorem special_isALogarithm (π : A)
    (h : ∃ M : FormalAModule A A, M.IsALogarithm (standardLog A K π 1)) :
    (special A K π).IsALogarithm (standardLog A K π 1) := by
  unfold special standard
  exact Classical.epsilon_spec h

/-- Agreement: the Witt polynomials `w^F_{A,n}` of `G_π` (from its logarithm, `Curves`) are the
ramified ghost polynomials `Z_0^{qⁿ} + πZ_1^{q^{n-1}} + ⋯ + πⁿZ_n` over `A`. -/
theorem ramifiedWittPolynomial_special (π : A) (hπ : algebraMap A K π ≠ 0)
    (hq : 1 < Nat.card (ResidueField A)) (n : ℕ) :
    (standardLog A K π 1).ramifiedWittPolynomial (algebraMap A K π) (Nat.card (ResidueField A)) n =
      MvPolynomial.map (algebraMap A K)
        (RamifiedWittVector.ghostPolynomial π (Nat.card (ResidueField A)) n) := by
  have hc : ∀ i, PowerSeries.coeff (Nat.card (ResidueField A) ^ i) (standardLog A K π 1) =
      (algebraMap A K π)⁻¹ ^ i := fun i ↦ by
    simp [standardLog, FormalGroup.lubinTateLog, Nat.log_pow hq]
  unfold PowerSeries.ramifiedWittPolynomial RamifiedWittVector.ghostPolynomial
  rw [map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hs : algebraMap A K π ^ n * (algebraMap A K π)⁻¹ ^ (n - i) = algebraMap A K (π ^ i) := by
    rw [inv_pow, ← pow_sub₀ _ hπ (Nat.sub_le n i), Nat.sub_sub_self hi', map_pow]
  rw [Nat.add_sub_cancel, hc, Nat.sub_sub_self hi', hs]
  simp

/-- Test (the unit of `𝒞_q(G_π; B)` is the curve `t`): `g_π(t) = Σ π⁻ⁱ t^{qⁱ}` is the unit of
`R_{q,π}`. -/
theorem standardLog_eq_ramifiedOne (π : A) (hπ : algebraMap A K π ≠ 0) :
    standardLog A K π 1 =
      PowerSeries.ramifiedOne (Units.mk0 _ hπ) (Nat.card (ResidueField A)) := by
  ext n
  simp [standardLog, FormalGroup.lubinTateLog, PowerSeries.ramifiedOne]

end Special

section Universal

variable {K : Type*} [Field K]

/-- Characterisation at `n = 0`: `L^F_0(S; T) = S_0 + T_0`. -/
theorem curveAddPoly_zero (f : PowerSeries K) (π : K) (q : ℕ) (hf : PowerSeries.coeff 1 f = 1) :
    curveAddPoly f π q 0 = MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) := by
  rw [curveAddPoly, ghostToCoord]
  simp [PowerSeries.ramifiedWittPolynomial, hf]

/-- Characterisation at `n = 0`: `Π^F_0(S; T) = S_0 T_0`. -/
theorem curveMulPoly_zero (f : PowerSeries K) (π : K) (q : ℕ) (hf : PowerSeries.coeff 1 f = 1) :
    curveMulPoly f π q 0 = MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) := by
  rw [curveMulPoly, ghostToCoord]
  simp [PowerSeries.ramifiedWittPolynomial, hf]

/-- Test (25.3.18)-(25.3.24): for `G_π` (logarithm `X + π⁻¹X^q + ⋯`), `Q^π_0(a) = a` and
`Q^π_1(a) = π⁻¹(a - a^q)`. -/
theorem curveSMulSeq_lubinTateLog (π : K) (q : ℕ) (hq : 1 < q) (a : K) :
    curveSMulSeq (FormalGroup.lubinTateLog π q) π q a 0 = a ∧
      curveSMulSeq (FormalGroup.lubinTateLog π q) π q a 1 = π⁻¹ * (a - a ^ q) := by
  have h0 : ghostToCoord (FormalGroup.lubinTateLog π q) π q (fun _ ↦ a) 0 = a := by
    rw [ghostToCoord]; simp
  have hc : PowerSeries.coeff q (FormalGroup.lubinTateLog π q) = π⁻¹ := by
    have hl : Nat.log q q = 1 := by simpa using Nat.log_pow hq 1
    simp [FormalGroup.lubinTateLog, hl]
  refine ⟨h0, ?_⟩
  rw [curveSMulSeq, ghostToCoord, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, h0, pow_one, hc, Algebra.algebraMap_self_apply]
  ring

end Universal

section Functor

variable {A : Type u} [CommRing A] {K : Type*} [Field K] [Algebra A K] {f : PowerSeries K} {π : K}
  {q : ℕ}

/-- Characterisation: in `W^F_{A,∞}(B)` the `0`-th coordinate is additive, `(x + y)_0 = x_0 + y_0`
(for `A ⊂ K`). -/
theorem WittCurveFunctor.coord_add_zero (hA : Function.Injective (algebraMap A K))
    (hf : PowerSeries.coeff 1 f = 1) (W : WittCurveFunctor.{u, v} A f π q)
    (B : CommAlgCat.{v} A) (x y : W.toFunctor.obj B) :
    W.coord B (x + y) 0 = W.coord B x 0 + W.coord B y 0 := by
  have h : W.addPoly 0 = MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) := by
    apply MvPolynomial.map_injective _ hA
    rw [W.map_addPoly, curveAddPoly_zero f π q hf]
    simp
  rw [W.coord_add, h]
  simp

/-- Characterisation: `(x y)_0 = x_0 y_0` in `W^F_{A,∞}(B)`. -/
theorem WittCurveFunctor.coord_mul_zero (hA : Function.Injective (algebraMap A K))
    (hf : PowerSeries.coeff 1 f = 1) (W : WittCurveFunctor.{u, v} A f π q)
    (B : CommAlgCat.{v} A) (x y : W.toFunctor.obj B) :
    W.coord B (x * y) 0 = W.coord B x 0 * W.coord B y 0 := by
  have h : W.mulPoly 0 = MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) := by
    apply MvPolynomial.map_injective _ hA
    rw [W.map_mulPoly, curveMulPoly_zero f π q hf]
    simp
  rw [W.coord_mul, h]
  simp

/-- Characterisation: the `0`-th coordinate of the structure map is `a ↦ a`, `(a · 1)_0 = a`. -/
theorem WittCurveFunctor.coord_algebraMap_zero (hA : Function.Injective (algebraMap A K))
    (W : WittCurveFunctor.{u, v} A f π q) (B : CommAlgCat.{v} A) (a : A) :
    W.coord B (algebraMap A (W.toFunctor.obj B) a) 0 = algebraMap A B a := by
  have h : W.smulSeq a 0 = a := by
    apply hA
    rw [W.algebraMap_smulSeq, curveSMulSeq, ghostToCoord]
    simp
  rw [W.coord_algebraMap, h]

end Functor

section ArtinHasse

variable {K Kn : Type*} [Field K] [Field Kn] [Algebra K Kn]

/-- The leading term of `Σ π⁻ⁱσⁱ(y)t^{qⁱ}` is `y t`. -/
theorem coeff_one_artinHasseLogSeries (π : K) (q : ℕ) (σ : Kn →ₐ[K] Kn) (y : Kn) :
    PowerSeries.coeff 1 (artinHasseLogSeries π q σ y) = y := by
  simp [artinHasseLogSeries]

/-- Test (the functional equation of (25.3.28)): the coefficient of `t^{q^{i+1}}` is `π⁻¹σ` of
that of `t^{qⁱ}`. -/
theorem coeff_artinHasseLogSeries_succ (π : K) (q : ℕ) (hq : 1 < q) (σ : Kn →ₐ[K] Kn) (y : Kn)
    (i : ℕ) : PowerSeries.coeff (q ^ (i + 1)) (artinHasseLogSeries π q σ y) =
      algebraMap K Kn π⁻¹ * σ (PowerSeries.coeff (q ^ i) (artinHasseLogSeries π q σ y)) := by
  simp only [artinHasseLogSeries, PowerSeries.coeff_mk, Nat.log_pow hq, ↓reduceIte]
  rw [pow_succ' π⁻¹, pow_succ' σ, AlgHom.mul_apply]
  simp only [map_mul, AlgHom.commutes]
  ring

/-- Characterisation: `E_F(y)` has logarithm `Σ π⁻ⁱσⁱ(y)t^{qⁱ}` whenever some curve has. -/
theorem logCurve_artinHasse {An : Type*} [CommRing An] [Algebra An Kn] (f : PowerSeries K)
    (π : K) (q : ℕ) (σ : Kn →ₐ[K] Kn) (G : MvFormalGroup An 1) (y : An)
    (h : ∃ γ : G.Curve, γ.logCurve Kn f = artinHasseLogSeries π q σ (algebraMap An Kn y)) :
    (artinHasse f π q σ G y).logCurve Kn f = artinHasseLogSeries π q σ (algebraMap An Kn y) :=
  Classical.epsilon_spec h

/-- Degenerate case: `Σ π⁻ⁱσⁱ(0)t^{qⁱ} = 0`. -/
theorem artinHasseLogSeries_zero (π : K) (q : ℕ) (σ : Kn →ₐ[K] Kn) :
    artinHasseLogSeries π q σ 0 = 0 := by
  ext n
  simp [artinHasseLogSeries]

/-- Degenerate case: `E_F(0)` has logarithm `0` (for `f(0) = 0`), with no existence hypothesis:
the zero curve has that logarithm. -/
theorem logCurve_artinHasse_zero {An : Type*} [CommRing An] [Algebra An Kn] (f : PowerSeries K)
    (hf : f.constantCoeff = 0) (π : K) (q : ℕ) (σ : Kn →ₐ[K] Kn) (G : MvFormalGroup An 1) :
    (artinHasse f π q σ G 0).logCurve Kn f = 0 := by
  have h0 : (0 : G.Curve).logCurve Kn f = 0 := by
    show PowerSeries.subst (PowerSeries.map (algebraMap An Kn) 0) _ = 0
    rw [map_zero]
    refine PowerSeries.subst_zero_of_constantCoeff_zero ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_zero]
  unfold artinHasse
  simp only [map_zero, artinHasseLogSeries_zero]
  exact Classical.epsilon_spec (p := fun γ : G.Curve ↦ γ.logCurve Kn f = 0) ⟨0, h0⟩

end ArtinHasse

section GlobalLT

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Degenerate case: over a field there are no finite places, so every law is global Lubin–Tate. -/
theorem isGlobalLubinTate_of_isField (hA : IsField A) (F : FormalGroup.FGL A) :
    F.IsGlobalLubinTate K := by
  intro v
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨y, hy⟩ := hA.mul_inv_cancel hx0
  exact absurd (Ideal.eq_top_of_isUnit_mem _ hx (IsUnit.of_mul_eq_one y hy)) v.isPrime.ne_top

/-- Characterisation: at every finite place the local `A_v`-height is finite and positive, in
fact `< 2`. -/
theorem IsGlobalLubinTate.aHeight_lt_two {F : FormalGroup.FGL A} (h : F.IsGlobalLubinTate K)
    (v : HeightOneSpectrum A) : ∃ M : FormalAModule (v.adicCompletionIntegers K)
      (v.adicCompletionIntegers K), M.law =
        (FormalGroup.FGL.baseChange (algebraMap A (v.adicCompletionIntegers K))).obj F ∧
      ∀ ϖ, Irreducible ϖ → 0 < M.aHeight ϖ ∧ M.aHeight ϖ < 2 := by
  obtain ⟨M, hM, hh⟩ := h v
  exact ⟨M, hM, fun ϖ hϖ ↦ by
    rw [hh ϖ hϖ]; exact ⟨zero_lt_one, by exact_mod_cast (by norm_num : (1 : ℕ) < 2)⟩⟩

/-- Non-instance: the additive law over `ℤ` is not global Lubin–Tate. At `v = (2)`, `[ϖ](X)` is an
endomorphism of `𝔾̂_a` over the torsion-free `ℤ_2`, so `[ϖ](2X) = 2[ϖ](X)` forces `[ϖ](X) = ϖX`,
which reduces to `0`: the `A_v`-height is `⊤`, not `1`. -/
theorem not_isGlobalLubinTate_additive :
    ¬ (⟨FormalGroup.𝔾ₐ⟩ : FormalGroup.FGL ℤ).IsGlobalLubinTate ℚ := by
  intro h
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two, by simp⟩
  obtain ⟨M, hM, hh⟩ := h v
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers ℚ)
  have hF : M.law.toFormalGroup.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 := by
    rw [hM]
    simp [FormalGroup.FGL.baseChange]
  have hs : ∀ a : Fin 2 → PowerSeries (v.adicCompletionIntegers ℚ),
      (∀ i, (a i).constantCoeff = 0) → M.law.toFormalGroup.toPowerSeries.subst a = a 0 + a 1 := by
    intro a ha
    rw [hF, MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero ha),
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero ha),
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)]
  have h2 : M.smul 2 = PowerSeries.X + PowerSeries.X := by
    rw [← one_add_one_eq_two, M.smul_add, M.smul_one, hs]
    · rfl
    · intro i; fin_cases i <;> simp
  set g := M.smul ϖ with hg
  have hg0 : g.constantCoeff = 0 := M.constantCoeff_smul ϖ
  have hr : PowerSeries.rescale 2 g = g + g := by
    have e1 := M.smul_mul ϖ 2
    rw [mul_comm, M.smul_mul 2 ϖ, h2] at e1
    rw [PowerSeries.rescale_eq_subst, two_smul, ← e1]
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero hg0
    rw [PowerSeries.subst_add hG, PowerSeries.subst_X hG]
  have hn : ∀ n, 2 ≤ n → PowerSeries.coeff n g = 0 := by
    intro n hn
    have e := congrArg (PowerSeries.coeff n) hr
    rw [PowerSeries.coeff_rescale, map_add, ← two_mul, ← sub_eq_zero, ← sub_mul] at e
    refine (mul_eq_zero.mp e).resolve_left fun h0 ↦ ?_
    have hz : ((2 : ℤ) ^ n - 2 : ℤ) ≠ 0 := by
      have : (2 : ℤ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      omega
    exact hz (FaithfulSMul.algebraMap_injective ℤ (v.adicCompletionIntegers ℚ) (by simpa using h0))
  have hred : PowerSeries.map (residue _) g = 0 := by
    ext n
    rw [PowerSeries.coeff_map, map_zero]
    rcases n with _ | _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, map_zero]
    · rw [zero_add, hg, M.coeff_one_smul, Algebra.algebraMap_self_apply, residue_eq_zero_iff]
      exact hϖ.not_isUnit
    · rw [hn _ (by omega), map_zero]
  have h1 := hh ϖ hϖ
  rw [FormalAModule.aHeight, ← hg, hred, PowerSeries.order_zero] at h1
  have : (2 : ℕ∞) ≤ 1 := h1 ▸ le_iSup₂_of_le 2 le_top le_rfl
  exact absurd this (by decide)

end GlobalLT

section GlobalLog

open ComplementaryLemmas ComplementaryLemmas.FunctionalEquation

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- The residue fields of `A` are finite, so all quotients by non-zero ideals are. -/
theorem hasFiniteQuotients (c : GlobalUniformizers A) :
    Ring.HasFiniteQuotients A where
  finiteQuotient {I} hI := by
    have (P : (UniqueFactorizationMonoid.factors I).toFinset) : Finite
        (A ⧸ (P : Ideal A) ^ (UniqueFactorizationMonoid.factors I).count (P : Ideal A)) := by
      have hP := UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.1 P.2)
      have := c.finite_residueField ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
      exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
    exact .of_equiv _ (IsDedekindDomain.quotientEquivPiFactors hI).symm.toEquiv

/-- The product `aₙ` has finitely many factors: `q_v` divides `n` for finitely many places `v`. -/
theorem finite_card_dvd (c : GlobalUniformizers A) {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum A | Nat.card (A ⧸ v.asIdeal) ∣ n}.Finite := by
  have := hasFiniteQuotients c
  exact (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le n).subset fun v hv ↦
    (Submodule.cardQuot_apply _).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv)

/-- There are generators of all places if and only if `A` has class number one and finite
quotients. -/
theorem nonempty_globalUniformizers_iff :
    Nonempty (GlobalUniformizers A) ↔ IsPrincipalIdealRing A ∧ Ring.HasFiniteQuotients A := by
  refine ⟨fun ⟨c⟩ ↦ ⟨.of_prime fun P hP ↦ ?_, hasFiniteQuotients c⟩, fun ⟨_, _⟩ ↦
    ⟨⟨fun v ↦ Submodule.IsPrincipal.generator v.asIdeal,
      fun v ↦ Ideal.span_singleton_generator v.asIdeal,
      fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot⟩⟩⟩
  rcases eq_or_ne P ⊥ with rfl | h
  · exact bot_isPrincipal
  · exact ⟨c.gen ⟨P, hP, h⟩, (c.span_gen ⟨P, hP, h⟩).symm⟩

open NumberField in
/-- The rings of integers of the number fields of class number one. -/
theorem nonempty_globalUniformizers_iff_classNumber (K : Type*) [Field K] [NumberField K] :
    Nonempty (GlobalUniformizers (𝓞 K)) ↔ classNumber K = 1 := by
  rw [nonempty_globalUniformizers_iff, classNumber_eq_one_iff,
    and_iff_left (inferInstanceAs (Ring.HasFiniteQuotients (𝓞 K)))]

variable (K : Type*) [Field K] [Algebra A K]

/-- The generator `π_w` is a uniformizer at `w` and a unit at every other place `v`. -/
theorem valuation_gen_eq [IsFractionRing A K] (c : GlobalUniformizers A)
    (v w : HeightOneSpectrum A) [Decidable (w = v)] :
    v.valuation K (algebraMap A K (c.gen w)) = if w = v then WithZero.exp (-1) else 1 :=
  valuation_gen K c.span_gen v w

/-- The law satisfies `f(F(X, Y)) = f(X) + f(Y)`. -/
theorem isLogarithm_globalLubinTate (c : GlobalUniformizers A) : FormalGroup.IsLogarithm
    (FormalGroup.FGL.globalLubinTate K c).toFormalGroup (FormalGroup.globalLubinTateLog K c) :=
  isLogarithm_ofLogarithm _ _ _

/-- If `v` is the only place with `q_v ∣ n`, and `q_v ∥ n`, then `a_n = π_v⁻¹`. -/
theorem coeff_globalLubinTateLog_single (c : GlobalUniformizers A) (n : ℕ) (hn : n ≠ 0)
    (v : HeightOneSpectrum A) (hv : multiplicity (Nat.card (A ⧸ v.asIdeal)) n = 1)
    (hw : ∀ w : HeightOneSpectrum A, w ≠ v → ¬ Nat.card (A ⧸ w.asIdeal) ∣ n) :
    PowerSeries.coeff n (FormalGroup.globalLubinTateLog K c) = (algebraMap A K (c.gen v))⁻¹ := by
  simp only [FormalGroup.globalLubinTateLog, placeProductSeries, PowerSeries.coeff_mk, hn, if_false]
  rw [finprod_eq_single _ v fun w hw' ↦ by rw [multiplicity_eq_zero.mpr (hw w hw'), pow_zero],
    hv, pow_one]

/-- If residue fields of the same characteristic have the same number of elements, then the law has
its coefficients in `A`, and over `A` it is a global Lubin–Tate formal group law. -/
theorem exists_isGlobalLubinTate_of_card_eq [IsFractionRing A K] (c : GlobalUniformizers A)
    (hcard : ∀ v w : HeightOneSpectrum A,
      (Nat.card (A ⧸ v.asIdeal)).Coprime (Nat.card (A ⧸ w.asIdeal)) ∨
        Nat.card (A ⧸ v.asIdeal) = Nat.card (A ⧸ w.asIdeal)) :
    ∃ F : FormalGroup.FGL A, F.toFormalGroup.map (algebraMap A K) =
      (FormalGroup.FGL.globalLubinTate K c).toFormalGroup ∧ F.IsGlobalLubinTate K := by
  have := hasFiniteQuotients c
  have hf := exists_functionalEquation_of_card_eq K c.span_gen hcard
  obtain ⟨F, hF⟩ := exists_fgl_isLogarithm_of_valuation
    (constantCoeff_placeProductSeries K c.gen) (coeff_one_placeProductSeries K c.gen)
    c.finite_residueField hf
  refine ⟨F, FormalGroup.ext ?_, isGlobalLubinTate_of_valuation c.finite_residueField hf hF⟩
  exact eq_of_subst_eq hF.1 hF.2.1 (FormalGroup.zero_constantCoeff _)
    (FormalGroup.zero_constantCoeff _) (hF.2.2.trans (isLogarithm_globalLubinTate K c).2.2.symm)

open NumberField in
/-- For a Galois extension of `ℚ` the law has its coefficients in the ring of integers, and over it
it is a global Lubin–Tate formal group law. -/
theorem exists_isGlobalLubinTate_of_isGalois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (c : GlobalUniformizers (𝓞 K)) : ∃ F : FormalGroup.FGL (𝓞 K),
      F.toFormalGroup.map (algebraMap (𝓞 K) K) =
        (FormalGroup.FGL.globalLubinTate K c).toFormalGroup ∧ F.IsGlobalLubinTate K :=
  exists_isGlobalLubinTate_of_card_eq K c (coprime_or_card_eq_of_isGalois K)

/-- The law may have coefficients that are not in `A`: so it is over a principal ideal domain with
residue fields of `3` and `9` elements. -/
theorem exists_globalLubinTate_not_integral : ∃ (A K : Type) (_ : CommRing A) (_ : IsDedekindDomain A)
    (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K) (c : GlobalUniformizers A),
    ∀ F : FormalGroup.FGL A, F.toFormalGroup.map (algebraMap A K) ≠
      (FormalGroup.FGL.globalLubinTate K c).toFormalGroup := by
  obtain ⟨A, K, _, _, _, _, _, π, hπ, hfin, h⟩ := UnequalResidueFields.exists_not_isLogarithm
  exact ⟨A, K, _, _, _, _, inferInstance, ⟨π, hπ, hfin⟩, fun F hF ↦
    h ⟨F, hF ▸ isLogarithm_globalLubinTate K _⟩⟩

/-- Over a field there are no finite places, and `f(X) = Σ_{n ≥ 1} Xⁿ`. -/
theorem globalLubinTateLog_field (A : Type*) [Field A] (c : GlobalUniformizers A) :
    FormalGroup.globalLubinTateLog A c = PowerSeries.mk fun n ↦ if n = 0 then 0 else 1 := by
  have : IsEmpty (HeightOneSpectrum A) := ⟨fun v ↦ by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (Ne.isUnit hx0))⟩
  ext n
  simp [FormalGroup.globalLubinTateLog, placeProductSeries, finprod_of_isEmpty]

end GlobalLog

section Int

open ComplementaryLemmas

/-- A prime ideal `P_v` of `ℤ` is generated by its residue characteristic. -/
theorem span_card_int (v : HeightOneSpectrum ℤ) :
    Ideal.span {(Nat.card (ℤ ⧸ v.asIdeal) : ℤ)} = v.asIdeal :=
  Int.ideal_span_absNorm_eq_self v.asIdeal

/-- The residue fields of `ℤ` have a prime number of elements. -/
theorem prime_card_int (v : HeightOneSpectrum ℤ) : (Nat.card (ℤ ⧸ v.asIdeal)).Prime := by
  rw [Nat.prime_iff_prime_int, ← Ideal.span_singleton_prime, span_card_int]
  · exact v.isPrime
  · intro h
    have := span_card_int v
    rw [h, Ideal.span_singleton_eq_bot.2 rfl] at this
    exact v.ne_bot this.symm

/-- `π_p = p` is an admissible choice of generators for `A = ℤ`. -/
theorem exists_globalUniformizers_int :
    ∃ c : GlobalUniformizers ℤ, c.gen = fun v ↦ (Nat.card (ℤ ⧸ v.asIdeal) : ℤ) :=
  ⟨⟨_, span_card_int, fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot⟩, rfl⟩

/-- For `A = ℤ` and `π_p = p` the logarithm is `f(X) = Σ Xⁿ/n`. -/
theorem coeff_globalLubinTateLog_int (c : GlobalUniformizers ℤ)
    (hc : c.gen = fun v ↦ (Nat.card (ℤ ⧸ v.asIdeal) : ℤ)) (n : ℕ) :
    PowerSeries.coeff n (FormalGroup.globalLubinTateLog ℚ c) = (n : ℚ)⁻¹ := by
  have hinj : Function.Injective fun v : HeightOneSpectrum ℤ ↦ Nat.card (ℤ ⧸ v.asIdeal) :=
    fun v w h ↦ HeightOneSpectrum.ext <| by
      rw [← span_card_int v, ← span_card_int w]
      exact congrArg (fun n : ℕ ↦ Ideal.span {(n : ℤ)}) h
  have hrange : Set.range (fun v : HeightOneSpectrum ℤ ↦ Nat.card (ℤ ⧸ v.asIdeal)) =
      {p | p.Prime} := by
    refine Set.Subset.antisymm ?_ fun p (hp : p.Prime) ↦ ?_
    · rintro _ ⟨v, rfl⟩
      exact prime_card_int v
    · refine ⟨⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.ne_zero)).2
          (Nat.prime_iff_prime_int.1 hp), by simpa using hp.ne_zero⟩, ?_⟩
      show Ideal.absNorm (Ideal.span {(p : ℤ)}) = p
      simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FormalGroup.globalLubinTateLog, placeProductSeries]
  rw [FormalGroup.globalLubinTateLog, hc, placeProductSeries, PowerSeries.coeff_mk, if_neg hn]
  simp only [eq_intCast, Int.cast_natCast]
  rw [← finprod_mem_range (f := fun p : ℕ ↦ (p : ℚ)⁻¹ ^ multiplicity p n) hinj, hrange,
    finprod_mem_eq_prod_of_inter_mulSupport_eq (t := n.primeFactors)]
  · have h := Nat.prod_factorization_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    conv_rhs => rw [← h]
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.multiplicity_eq_factorization (Nat.prime_of_mem_primeFactors hp) hn, Nat.cast_pow,
      inv_pow]
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, h⟩ ↦ ⟨⟨hp, ?_, hn⟩, h⟩, fun ⟨hp, h⟩ ↦ ⟨hp.1, h⟩⟩
    by_contra hd
    exact h (by simp only [multiplicity_eq_zero.2 hd, pow_zero])

/-- For `A = ℤ` and `π_p = p` the law is `F(X, Y) = X + Y - XY`. -/
theorem globalLubinTate_int (c : GlobalUniformizers ℤ)
    (hc : c.gen = fun v ↦ (Nat.card (ℤ ⧸ v.asIdeal) : ℤ)) :
    (FormalGroup.FGL.globalLubinTate ℚ c).toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  have h := isLogarithm_globalLubinTate ℚ c
  exact eq_of_subst_eq h.1 h.2.1 (FormalGroup.zero_constantCoeff _) (by simp)
    (h.2.2.trans (subst_harmonic (coeff_globalLubinTateLog_int c hc)).symm)

end Int

section GlobalRing

variable {K B : Type*} [Field K] [CommRing B] (L : Type*) [CommRing L] [Algebra K L] [Algebra B L]
  (f : PowerSeries K) {G : MvFormalGroup B 1}

/-- `f(t) = Σ aᵢtⁱ` is a unit for `*_f`, `f(t) *_f x = x` (all `aᵢ ≠ 0`, `x(0) = 0`). -/
theorem globalCurveMul_map_left (hf : ∀ i, i ≠ 0 → PowerSeries.coeff i f ≠ 0)
    (x : PowerSeries L) (hx : PowerSeries.constantCoeff x = 0) :
    PowerSeries.globalCurveMul f (PowerSeries.map (algebraMap K L) f) x = x := by
  ext i
  simp only [PowerSeries.globalCurveMul, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hx]
  · rw [← map_mul, inv_mul_cancel₀ (hf i hi), map_one, one_mul]

/-- The logarithm of `e_F(t) = t` is `f(t)`. -/
theorem logCurve_globalOne :
    (MvFormalGroup.Curve.globalOne G).logCurve L f = PowerSeries.map (algebraMap K L) f := by
  simp [MvFormalGroup.Curve.logCurve, MvFormalGroup.Curve.globalOne, PowerSeries.X_subst]

/-- `e_F *_F γ` has the logarithm of `γ` (the unit law, through logarithms). -/
theorem logCurve_globalMul_globalOne (hf : ∀ i, i ≠ 0 → PowerSeries.coeff i f ≠ 0)
    (γ : G.Curve) (hγ : PowerSeries.constantCoeff (γ.logCurve L f) = 0) :
    (MvFormalGroup.Curve.globalMul L f (MvFormalGroup.Curve.globalOne G) γ).logCurve L f =
      γ.logCurve L f := by
  have key : PowerSeries.globalCurveMul f ((MvFormalGroup.Curve.globalOne G).logCurve L f)
      (γ.logCurve L f) = γ.logCurve L f := by
    rw [logCurve_globalOne]
    exact globalCurveMul_map_left L f hf _ hγ
  unfold MvFormalGroup.Curve.globalMul
  exact (Classical.epsilon_spec (p := fun ε : G.Curve ↦ ε.logCurve L f =
    PowerSeries.globalCurveMul f ((MvFormalGroup.Curve.globalOne G).logCurve L f)
      (γ.logCurve L f)) ⟨γ, key.symm⟩).trans key

/-- Characterisation: `[1]_F γ` has the logarithm of `γ`. -/
theorem logCurve_globalSMul_one {A : Type*} [CommRing A] [Algebra A K] (γ : G.Curve) :
    (MvFormalGroup.Curve.globalSMul L f (1 : A) γ).logCurve L f = γ.logCurve L f := by
  have h : γ.logCurve L f =
      PowerSeries.C (algebraMap K L (algebraMap A K 1)) * γ.logCurve L f := by
    simp
  unfold MvFormalGroup.Curve.globalSMul
  exact (Classical.epsilon_spec (p := fun ε : G.Curve ↦ ε.logCurve L f =
    PowerSeries.C (algebraMap K L (algebraMap A K 1)) * γ.logCurve L f) ⟨γ, h⟩).trans h.symm

end GlobalRing

section GlobalRingExt

open MvFormalGroup
open PowerSeries (X)

/-- Curves of the additive law add coefficientwise. -/
theorem additive_curve_add {R : Type*} [CommRing R] (γ δ : (MvFormalGroup.additive R 1).Curve) :
    (γ + δ).toFun = γ.toFun + δ.toFun := by
  funext i
  show (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) :
      MvPowerSeries (Fin 2 × Fin 1) R).subst _ = _
  have ha : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin 1 ↦ ![γ.toFun, δ.toFun] p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [γ.constantCoeff_eq_zero j, δ.constantCoeff_eq_zero j]
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
  rfl

/-- For the additive law the universal curve is `γ_C = Σ_{n ≥ 1} Cₙtⁿ`. -/
theorem globalUniversalPair_additive {A : Type*} [CommRing A] (j : Fin 2) :
    ((MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1).globalUniversalPair j).toFun 0 =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else MvPolynomial.X (j, n) := by
  have hgo : ∀ k, (wittCurve.go (MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1)
      (fun i ↦ MvPolynomial.X (j, (i : ℕ))) k).toFun 0 =
      PowerSeries.mk fun n ↦ if n = 0 ∨ k < n then 0 else MvPolynomial.X (j, n) := by
    intro k
    induction k with
    | zero =>
      ext n : 1
      rw [PowerSeries.coeff_mk, if_pos (Nat.eq_zero_or_pos n)]
      exact map_zero (PowerSeries.coeff (R := MvPolynomial (Fin 2 × ℕ) A) n)
    | succ k ih =>
      rw [wittCurve.go, additive_curve_add, Pi.add_apply, ih]
      ext n : 1
      simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul_X_pow]
      rcases lt_trichotomy n (k + 1) with h | rfl | h
      · rw [if_neg h.ne]
        by_cases h0 : n = 0
        · simp [h0]
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
      · rw [if_pos rfl, if_pos (Or.inr k.lt_succ_self), if_neg (by omega), zero_add]; rfl
      · rw [if_neg h.ne', if_pos (Or.inr (by omega)), if_pos (Or.inr h), add_zero]
  ext n : 1
  simp only [globalUniversalPair, wittCurve, PowerSeries.coeff_mk, hgo, lt_irrefl, or_false]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Over `A[C; D] ⊂ K[C; D]` the logarithm `f = X` sends a curve to its image. -/
theorem logCurve_X_mvPolynomial {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    {U : MvFormalGroup (MvPolynomial (Fin 2 × ℕ) A) 1} (ε : U.Curve) :
    ε.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
      PowerSeries.map (MvPolynomial.map (algebraMap A K)) (ε.toFun 0) := by
  rw [Curve.logCurve, PowerSeries.map_X, PowerSeries.subst_X, MvPolynomial.algebraMap_def]
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, ε.constantCoeff_eq_zero, map_zero]

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] {B : Type*} [CommRing B] [Algebra A B]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Test for every `A`-algebra `B`, torsion included (e.g. `B = ℤ/2`, `A = ℤ`, `K = ℚ`): for the
additive law, `f = X` and `A ⊂ K`, `(Σ bₙtⁿ) *_F (Σ cₙtⁿ) = b₁c₁t`, computed by pull-back. -/
theorem globalMulExt_additive (hA : Function.Injective (algebraMap A K))
    (γ δ : (MvFormalGroup.additive B 1).Curve) :
    (Curve.globalMulExt (X : PowerSeries K)
      (MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1) γ δ).toFun 0 =
      PowerSeries.C (PowerSeries.coeff 1 (γ.toFun 0) * PowerSeries.coeff 1 (δ.toFun 0)) * X := by
  let U := MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1
  let ε₀ : U.Curve := ⟨fun _ ↦ PowerSeries.C (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1)) * X,
    fun _ ↦ by simp⟩
  have hmul : PowerSeries.globalCurveMul (X : PowerSeries K)
      ((U.globalUniversalPair 0).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K))
      ((U.globalUniversalPair 1).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)) =
      ε₀.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) := by
    rw [logCurve_X_mvPolynomial, logCurve_X_mvPolynomial, logCurve_X_mvPolynomial,
      globalUniversalPair_additive, globalUniversalPair_additive]
    ext n : 1
    simp only [PowerSeries.globalCurveMul, PowerSeries.coeff_mk, PowerSeries.coeff_map,
      PowerSeries.coeff_X, ε₀, PowerSeries.coeff_C_mul]
    by_cases hn : n = 1
    · subst hn
      simp
    · simp only [hn, if_false, inv_zero, map_zero, zero_mul, mul_zero]
  have hε : (Curve.globalMul (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)
      (U.globalUniversalPair 0) (U.globalUniversalPair 1)).toFun 0 = ε₀.toFun 0 := by
    have h := Classical.epsilon_spec (p := fun ε : U.Curve ↦
      ε.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
        PowerSeries.globalCurveMul (X : PowerSeries K)
          ((U.globalUniversalPair 0).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K))
          ((U.globalUniversalPair 1).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)))
      ⟨ε₀, hmul.symm⟩
    have hinj (ε : U.Curve) (he : ε.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
        ε₀.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)) :
        ε.toFun 0 = ε₀.toFun 0 := by
      rw [logCurve_X_mvPolynomial, logCurve_X_mvPolynomial] at he
      exact PowerSeries.map_injective _ (MvPolynomial.map_injective _ hA) he
    exact hinj _ (h.trans hmul)
  let φ₀ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B :=
    MvPolynomial.aeval fun p ↦ PowerSeries.coeff p.2 ((![γ, δ] p.1).toFun 0)
  have hφ (j : Fin 2) : PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair j).toFun 0) = (![γ, δ] j).toFun 0 := by
    rw [globalUniversalPair_additive]
    ext n : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (![γ, δ] j).constantCoeff_eq_zero]
    · simp [φ₀]
  have hs := Classical.epsilon_spec (p := fun ε : (MvFormalGroup.additive B 1).Curve ↦
    ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
    (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.toFun i) =
      (MvFormalGroup.additive B 1).toFun i) ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 0).toFun 0) = γ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 1).toFun 0) = δ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((Curve.globalMul (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)
        (U.globalUniversalPair 0) (U.globalUniversalPair 1)).toFun 0) = ε.toFun 0)
    ⟨⟨fun _ ↦ PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B) (ε₀.toFun 0),
      fun _ ↦ by simp [ε₀]⟩, φ₀, fun i ↦ by simp [U, MvFormalGroup.additive], hφ 0, hφ 1,
      by rw [hε]⟩
  obtain ⟨φ, -, h0, h1, hε'⟩ := hs
  have hc (j : Fin 2) (e : PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair j).toFun 0) = (![γ, δ] j).toFun 0) :
      φ (MvPolynomial.X (j, 1)) = PowerSeries.coeff 1 ((![γ, δ] j).toFun 0) := by
    have := congrArg (PowerSeries.coeff 1) e
    rwa [PowerSeries.coeff_map, globalUniversalPair_additive, PowerSeries.coeff_mk,
      if_neg one_ne_zero] at this
  unfold Curve.globalMulExt
  rw [← hε', hε]
  simp only [ε₀, PowerSeries.map_C, PowerSeries.map_X, map_mul, AlgHom.coe_toRingHom,
    hc 0 h0, hc 1 h1]
  rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Test for every `A`-algebra `B`, torsion included: for the additive law, `f = X` and `A ⊂ K`,
`[a]_F γ = aγ`, computed by pull-back (over `B = ℤ/2`, `[2]_F γ = 0` and `[3]_F γ = γ`). -/
theorem globalSMulExt_additive (hA : Function.Injective (algebraMap A K)) (a : A)
    (γ : (MvFormalGroup.additive B 1).Curve) :
    (Curve.globalSMulExt (X : PowerSeries K)
      (MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1) a γ).toFun 0 =
      PowerSeries.C (algebraMap A B a) * γ.toFun 0 := by
  let U := MvFormalGroup.additive (MvPolynomial (Fin 2 × ℕ) A) 1
  let ε₀ : U.Curve := ⟨fun _ ↦ PowerSeries.C (MvPolynomial.C a) * (U.globalUniversalPair 0).toFun 0,
    fun _ ↦ by simp [(U.globalUniversalPair 0).constantCoeff_eq_zero]⟩
  have hε : (Curve.globalSMul (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) a
      (U.globalUniversalPair 0)).toFun 0 = ε₀.toFun 0 := by
    have hlog : PowerSeries.C (algebraMap K (MvPolynomial (Fin 2 × ℕ) K) (algebraMap A K a)) *
        (U.globalUniversalPair 0).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
        ε₀.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) := by
      rw [logCurve_X_mvPolynomial, logCurve_X_mvPolynomial]
      simp [ε₀, MvPolynomial.algebraMap_eq]
    have h := Classical.epsilon_spec (p := fun ε : U.Curve ↦
      ε.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
        PowerSeries.C (algebraMap K (MvPolynomial (Fin 2 × ℕ) K) (algebraMap A K a)) *
          (U.globalUniversalPair 0).logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K))
      ⟨ε₀, hlog.symm⟩
    have hinj (ε : U.Curve) (he : ε.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) =
        ε₀.logCurve (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K)) :
        ε.toFun 0 = ε₀.toFun 0 := by
      rw [logCurve_X_mvPolynomial, logCurve_X_mvPolynomial] at he
      exact PowerSeries.map_injective _ (MvPolynomial.map_injective _ hA) he
    exact hinj _ (h.trans hlog)
  let φ₀ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B :=
    MvPolynomial.aeval fun p ↦ PowerSeries.coeff p.2 (γ.toFun 0)
  have hφ : PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 0).toFun 0) = γ.toFun 0 := by
    rw [globalUniversalPair_additive]
    ext n : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero]
    · simp [φ₀]
  have hs := Classical.epsilon_spec (p := fun ε : (MvFormalGroup.additive B 1).Curve ↦
    ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
    (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.toFun i) =
      (MvFormalGroup.additive B 1).toFun i) ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 0).toFun 0) = γ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((Curve.globalSMul (MvPolynomial (Fin 2 × ℕ) K) (X : PowerSeries K) a
        (U.globalUniversalPair 0)).toFun 0) = ε.toFun 0)
    ⟨⟨fun _ ↦ PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B) (ε₀.toFun 0),
      fun _ ↦ by simp [ε₀, hφ, γ.constantCoeff_eq_zero]⟩, φ₀,
      fun i ↦ by simp [U, MvFormalGroup.additive], hφ, by rw [hε]⟩
  obtain ⟨φ, -, h0, hε'⟩ := hs
  unfold Curve.globalSMulExt
  rw [← hε', hε]
  simp only [ε₀, map_mul, PowerSeries.map_C, AlgHom.coe_toRingHom, MvPolynomial.algHom_C, h0]

end GlobalRingExt

end FormalAModule.RingOfCurvesSanity
