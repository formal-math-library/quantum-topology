/-
Tests of the residues of differentials at the places of a function field.
-/
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Published3.FunctionField.Basic.Sanity
import Canon.Published3.FunctionField.Divisor
import Canon.Published3.FunctionField.LocalRing
import Canon.Published3.FunctionField.Residue
import Canon.Published3.FunctionField.TateResidue.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Residues at places, tested

In a function field of one variable exact differentials and differentials that are regular at the
place have the residue zero, and the residue of `f⁻¹ df` is the order of `f` times the degree of the
place.  If `t` is a coordinate at a place of degree one, then the residue is the coefficient of
`t⁻¹ dt`, and `f dt` is regular exactly if `f` has no pole.
-/

namespace Published3.FunctionField.ResidueSanity

open AlgebraicSet KaehlerDifferential Module

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (x : Place k K)

/-- The multiples of a regular differential by elements of the local ring are regular. -/
theorem smul_mem_regularForms {f : K} (hf : f ∈ x.ring) {ω : Ω[K⁄k]} (hω : ω ∈ regularForms x) :
    f • ω ∈ regularForms x := by
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact Submodule.subset_span ⟨f * a, x.ring.mul_mem _ _ hf ha, b, hb, smul_smul f a _⟩
  | zero => simp
  | add ω η _ _ hω hη => rw [smul_add]; exact add_mem hω hη
  | smul c ω _ hω => rw [smul_comm]; exact Submodule.smul_mem _ c hω

section

variable [IsFunctionField k K]

/-- The residue at a place of a function field is Tate's residue. -/
theorem residue_eq_tateResidue : residue x = tateResidue (isAlmostStable_localRing x) :=
  dif_pos _

/-- Exact differentials have the residue zero. -/
theorem residue_D (g : K) : residue x (D k K g) = 0 := by
  rw [residue_eq_tateResidue, TateResidueSanity.tateResidue_D]

/-- Regular differentials have the residue zero. -/
theorem residue_eq_zero {ω : Ω[K⁄k]} (hω : ω ∈ regularForms x) : residue x ω = 0 := by
  refine (Submodule.span_le (p := (residue x).ker)).2 ?_ hω
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, residue_eq_tateResidue]
  exact TateResidueSanity.tateResidue_eq_zero _ (fun c hc => x.ring.mul_mem _ _ ha hc)
    fun c hc => x.ring.mul_mem _ _ hb hc

end

/-- The constants in the local ring. -/
local instance : Algebra k x.ring :=
  ((algebraMap k K).codRestrict x.ring.toSubring x.algebraMap_mem).toAlgebra

/-- For a coordinate `t` at a place the space `O / t O` is the residue field. -/
theorem nonempty_equiv_residueField {t : K} (ht : x.ord t = 1) : Nonempty ((localRing x ⧸
    ((localRing x).map (LinearMap.mulLeft k t)).submoduleOf (localRing x)) ≃ₗ[k]
      IsLocalRing.ResidueField x.ring) := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  let φ : localRing x →ₗ[k] IsLocalRing.ResidueField x.ring :=
    { toFun a := IsLocalRing.residue x.ring ⟨a, a.2⟩
      map_add' a b := map_add (IsLocalRing.residue x.ring) ⟨a, a.2⟩ ⟨b, b.2⟩
      map_smul' c a := (congrArg _ (Subtype.ext (Algebra.smul_def c (a : K)))).trans
        ((map_mul (IsLocalRing.residue x.ring) ⟨_, x.algebraMap_mem c⟩ ⟨a, a.2⟩).trans
          (Algebra.smul_def c _).symm) }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨⟨a, a.2⟩, rfl⟩
  have hker : ((localRing x).map (LinearMap.mulLeft k t)).submoduleOf (localRing x) = φ.ker := by
    ext a
    have h1 : a ∈ ((localRing x).map (LinearMap.mulLeft k t)).submoduleOf (localRing x) ↔
        t⁻¹ * (a : K) ∈ x.ring :=
      ⟨fun ⟨b, hb, h⟩ => (inv_mul_eq_iff_eq_mul₀ ht0).2 h.symm ▸ hb,
        fun h => ⟨_, h, mul_inv_cancel_left₀ ht0 (a : K)⟩⟩
    have h2 : a ∈ φ.ker ↔ (a : K) = 0 ∨ (a : K)⁻¹ ∉ x.ring := by
      rw [← ValuationSubring.mem_nonunits_iff_or]
      exact (IsLocalRing.residue_eq_zero_iff _).trans
        (ValuationSubring.coe_mem_nonunits_iff (a := (⟨a, a.2⟩ : x.ring))).symm
    rw [h1, h2, ← x.ord_nonneg_iff, ← x.ord_nonneg_iff, x.ord_inv]
    rcases eq_or_ne (a : K) 0 with h | h
    · simp [h]
    · rw [x.ord_mul (inv_ne_zero ht0) h, x.ord_inv, ht]
      simp only [h, false_or]
      omega
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hφ)⟩

variable [IsFunctionField k K]

/-- The residue of `t⁻¹ dt` for a coordinate `t` at the place is the degree of the place. -/
theorem residue_inv_smul_D_of_ord_eq_one {t : K} (ht : x.ord t = 1) :
    residue x (t⁻¹ • D k K t) = placeDegree x := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have ht1 : t ∈ x.ring := x.ord_nonneg_iff.1 (by omega)
  rw [residue_eq_tateResidue, TateResidueSanity.tateResidue_inv_smul_D _ (inv_mul_cancel₀ ht0)
    fun a ha => x.ring.mul_mem _ _ ht1 ha]
  exact congrArg Nat.cast (nonempty_equiv_residueField x ht).some.finrank_eq

omit [IsFunctionField k K] in
/-- There is a coordinate at every place. -/
theorem exists_ord_eq_one : ∃ t : K, x.ord t = 1 := by
  obtain ⟨t, ht⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K
    (IsDiscreteValuationRing.maximalIdeal x.ring)
  refine ⟨t, ?_⟩
  rw [Place.ord, show x.adicValuation t = WithZero.exp (-1 : ℤ) from ht, WithZero.log_exp, neg_neg]

/-- The residue of `f⁻¹ df` is the order of `f` at the place times the degree of the place. -/
theorem residue_inv_smul_D {f : K} (hf : f ≠ 0) :
    residue x (f⁻¹ • D k K f) = x.ord f * placeDegree x := by
  obtain ⟨t, ht⟩ := exists_ord_eq_one x
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have hn (n : ℤ) : x.ord (t ^ n) = n := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [ht]
  set n := x.ord f
  have hu : x.ord (f * t ^ (-n)) = 0 := by
    rw [x.ord_mul hf (zpow_ne_zero _ ht0), hn]
    exact add_neg_cancel n
  have hu0 : f * t ^ (-n) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ ht0)
  have h1 : residue x ((f * t ^ (-n))⁻¹ • D k K (f * t ^ (-n))) = 0 :=
    residue_eq_zero x (Submodule.subset_span ⟨_,
      x.ord_nonneg_iff.1 (by rw [x.ord_inv, hu, neg_zero]), _, x.ord_nonneg_iff.1 hu.ge, rfl⟩)
  have h2 : (f * t ^ (-n))⁻¹ • D k K (f * t ^ (-n)) =
      f⁻¹ • D k K f - n • t⁻¹ • D k K t := by
    have h3 : (f * t ^ (-n))⁻¹ * t ^ (-n) = f⁻¹ := by
      rw [mul_inv, inv_mul_cancel_right₀ (zpow_ne_zero _ ht0)]
    have h4 : (f * t ^ (-n))⁻¹ * (f * t ^ (-n - 1)) = t⁻¹ := by
      rw [zpow_sub_one₀ ht0, ← mul_assoc, ← mul_assoc, mul_assoc _ f, inv_mul_cancel₀ hu0, one_mul]
    rw [Derivation.leibniz, Derivation.leibniz_zpow, smul_add,
      smul_smul _ (t ^ (-n)), h3, smul_comm f (-n), smul_smul f, smul_comm _ (-n), smul_smul, h4,
      neg_smul, add_comm, sub_eq_add_neg]
  rw [h2, map_sub, map_zsmul, residue_inv_smul_D_of_ord_eq_one x ht, sub_eq_zero] at h1
  rw [h1, zsmul_eq_mul]

/-- If `t` is a coordinate at a place whose degree is not zero in `k`, then `f dt` is regular
exactly if `f` has no pole. -/
theorem smul_D_mem_regularForms_iff {t : K} (ht : x.ord t = 1) (hx : (placeDegree x : k) ≠ 0)
    {f : K} : f • D k K t ∈ regularForms x ↔ f ∈ x.ring := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  refine ⟨fun h => by_contra fun hf => hx ?_, fun hf => Submodule.subset_span
    ⟨f, hf, t, x.ord_nonneg_iff.1 (by omega), rfl⟩⟩
  have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ x.ring.zero_mem)
  have h1 : t⁻¹ * f⁻¹ ∈ x.ring := by
    rw [← x.ord_nonneg_iff] at hf ⊢
    rw [x.ord_mul (inv_ne_zero ht0) (inv_ne_zero hf0), x.ord_inv, x.ord_inv]
    omega
  rw [← residue_inv_smul_D_of_ord_eq_one x ht, ← residue_eq_zero x (smul_mem_regularForms x h1 h),
    smul_smul, inv_mul_cancel_right₀ hf0]

/-- Over an algebraically closed field all places have the degree one. -/
theorem placeDegree_eq_one [IsAlgClosed k] : placeDegree x = 1 := by
  obtain ⟨t, ht⟩ := exists_ord_eq_one x
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have := finiteDimensional_localRing_quotient x ht0 (x.ord_nonneg_iff.1 (by omega))
  have := (nonempty_equiv_residueField x ht).some.finiteDimensional
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (IsLocalRing.ResidueField x.ring))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).finrank_eq.symm.trans (finrank_self k)

/-- In characteristic zero, if `t` is a coordinate at a place of degree one, then the residue of
`f dt` is the coefficient of `t⁻¹` in the polar part of `f`. -/
theorem residue_eq_coeff [CharZero k] (hx : placeDegree x = 1) {t : K} (ht : x.ord t = 1)
    (a : ℕ → k) (n : ℕ) {g : K} (hg : g ∈ x.ring) :
    residue x ((∑ i ∈ Finset.range (n + 1), a i • t⁻¹ ^ (i + 1) + g) • D k K t) = a 0 := by
  have h0 : residue x (g • D k K t) = 0 :=
    residue_eq_zero x (Submodule.subset_span ⟨g, hg, t, x.ord_nonneg_iff.1 (by omega), rfl⟩)
  have h1 (i : ℕ) : residue x (t⁻¹ ^ (i + 2) • D k K t) = 0 := by
    have h := residue_D x (t⁻¹ ^ (i + 1))
    rw [Derivation.leibniz_pow, Derivation.leibniz_inv, map_nsmul, smul_eq_zero] at h
    have h' := h.resolve_left (Nat.succ_ne_zero i)
    rwa [neg_smul, smul_neg, map_neg, neg_eq_zero, smul_smul, Nat.add_sub_cancel, ← pow_add] at h'
  rw [add_smul, map_add, h0, add_zero, Finset.sum_smul, map_sum, Finset.sum_range_succ']
  simp only [smul_assoc, map_smul, h1, smul_zero, Finset.sum_const_zero, zero_add, pow_one]
  rw [residue_inv_smul_D_of_ord_eq_one x ht, hx, Nat.cast_one, smul_eq_mul, mul_one]

/-- The function `X` is a coordinate at the point `0` of the complex line. -/
theorem ord_X : (placeAt (0 : ℂ)).ord (RatFunc.X : RatFunc ℂ) = 1 := by
  refine (Place.ord_ofPrime (Polynomial.idealXSubC 0) RatFunc.X).trans ?_
  rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ Polynomial.X_ne_zero
      (by simp [Polynomial.idealXSubC])]
  simp

/-- The residue of `X⁻¹ dX` at the point `0` of the complex line is one. -/
theorem residue_zero : residue (placeAt (0 : ℂ))
    ((RatFunc.X : RatFunc ℂ)⁻¹ • D ℂ (RatFunc ℂ) RatFunc.X) = 1 := by
  have := IsFunctionFieldSanity.ratFunc
  rw [residue_inv_smul_D _ RatFunc.X_ne_zero, placeDegree_eq_one, ord_X]
  simp

/-- The differential of `X⁻¹` is not regular at the point `0` of the complex line. -/
theorem not_mem_regularForms :
    D ℂ (RatFunc ℂ) (RatFunc.X : RatFunc ℂ)⁻¹ ∉ regularForms (placeAt (0 : ℂ)) := by
  have := IsFunctionFieldSanity.ratFunc
  rw [Derivation.leibniz_inv, smul_D_mem_regularForms_iff _ ord_X (by simp [placeDegree_eq_one]),
    ← Place.ord_nonneg_iff, Place.ord_neg, Place.ord_pow, Place.ord_inv, ord_X]
  norm_num

end Published3.FunctionField.ResidueSanity
