import Canon.RingTheory.LaurentSeries.Twisted
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Canon.Algebra.GroupWithZero.Associated

open IsLocalRing

namespace TwistedLaurentSeries

variable {A : Type*} [CommRing A] {Φ : RingAut A}

/-- The `n`-th coefficient `η ↦ x_n` as an additive map. -/
private noncomputable def coeffHom (n : ℤ) : TwistedLaurentSeries A Φ →+ A where
  toFun η := η.coeff n
  map_zero' := by simp [coeff]
  map_add' η ϑ := by
    simp only [coeff, Subring.coe_add, HahnSeries.coeff_add, LinearMap.add_apply, map_add]

/-- `coeffHom n η = η.coeff n`. -/
private lemma coeffHom_apply (n : ℤ) (η : TwistedLaurentSeries A Φ) :
    coeffHom n η = η.coeff n := rfl

/-- Coefficients are additive. -/
private lemma coeff_add' (η ϑ : TwistedLaurentSeries A Φ) (n : ℤ) :
    (η + ϑ).coeff n = η.coeff n + ϑ.coeff n :=
  (coeffHom n).map_add η ϑ

/-- Powers of `Φ⁻¹` as an additive endomorphism are powers in `RingAut A`. -/
private lemma t_pow_apply (k : ℕ) (y : A) :
    ((((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) ^ k) y = (Φ⁻¹ ^ k) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, RingAut.mul_apply, ih]
    simp

/-- The Hahn series realising `T^i b`. -/
private lemma coe_T_pow_mul_C (i : ℕ) (b : A) :
    ((T ^ i * C b : TwistedLaurentSeries A Φ) : HahnSeries ℤ (Module.End ℤ A)) =
      HahnSeries.single (i : ℤ)
        ((((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) ^ i * LinearMap.mulLeft ℤ b) := by
  change HahnSeries.single 1 (((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) ^ i *
    HahnSeries.single 0 (LinearMap.mulLeft ℤ b) = _
  rw [HahnSeries.single_pow, HahnSeries.single_mul_single, add_zero, nsmul_one]

/-- The coefficients of `T^i b` are `b` at `i` and `0` elsewhere. -/
private lemma coeff_T_pow_mul_C (i : ℕ) (b : A) (n : ℤ) :
    (T ^ i * C b : TwistedLaurentSeries A Φ).coeff n = if n = i then b else 0 := by
  rw [coeff, coe_T_pow_mul_C]
  split_ifs with h
  · subst h
    rw [HahnSeries.coeff_single_same, Module.End.mul_apply, LinearMap.mulLeft_apply, mul_one,
      t_pow_apply, ← RingAut.mul_apply, zpow_natCast, inv_pow, mul_inv_cancel, RingAut.one_apply]
  · rw [HahnSeries.coeff_single_of_ne h, LinearMap.zero_apply, map_zero]

/-- Coefficients of a constant. -/
private lemma coeff_C (b : A) (n : ℤ) :
    (C b : TwistedLaurentSeries A Φ).coeff n = if n = 0 then b else 0 := by
  simpa using coeff_T_pow_mul_C (Φ := Φ) 0 b n

/-- Coefficients of `T^k`. -/
private lemma coeff_T_pow (k : ℕ) (n : ℤ) :
    (T ^ k : TwistedLaurentSeries A Φ).coeff n = if n = k then 1 else 0 := by
  simpa using coeff_T_pow_mul_C (Φ := Φ) k 1 n

/-- Coefficients of `T`. -/
private lemma coeff_T (n : ℤ) :
    (T : TwistedLaurentSeries A Φ).coeff n = if n = 1 then 1 else 0 := by
  simpa using coeff_T_pow (Φ := Φ) 1 n

/-- Coefficients of `1`. -/
private lemma coeff_one (n : ℤ) :
    (1 : TwistedLaurentSeries A Φ).coeff n = if n = 0 then 1 else 0 := by
  simpa using coeff_T_pow (Φ := Φ) 0 n

/-- Coefficients of `∑_{i<h} T^i b_i` at natural positions. -/
private lemma coeff_sum_range (h : ℕ) (b : ℕ → A) (m : ℕ) :
    (∑ i ∈ Finset.range h, T ^ i * C (b i) : TwistedLaurentSeries A Φ).coeff m =
      if m < h then b m else 0 := by
  rw [← coeffHom_apply, map_sum]
  simp only [coeffHom_apply, coeff_T_pow_mul_C, Nat.cast_inj]
  rw [Finset.sum_ite_eq]
  exact if_congr Finset.mem_range rfl rfl

/-- The defining commutation rule of `𝔇`: `x T = T Φ(x)` for `x ∈ A`.
Checks: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem C_mul_T (x : A) : (C x * T : TwistedLaurentSeries A Φ) = T * C (Φ x) := by
  apply Subtype.ext
  change HahnSeries.single 0 (LinearMap.mulLeft ℤ x) *
      HahnSeries.single 1 (((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) =
    HahnSeries.single 1 (((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) *
      HahnSeries.single 0 (LinearMap.mulLeft ℤ (Φ x))
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, add_zero]
  congr 1
  ext y
  simp

/-- `T` is invertible in `𝔇` (Laurent, not power, series): its inverse is `T⁻¹ = single (-1) Φ`.
Checks: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem isUnit_T : IsUnit (T : TwistedLaurentSeries A Φ) := by
  let Tinv : TwistedLaurentSeries A Φ :=
    ⟨HahnSeries.single (-1) ((Φ : A →+ A).toIntLinearMap), fun n =>
      ⟨if n = -1 then 1 else 0, fun y => by
        rcases eq_or_ne n (-1) with rfl | hn
        · rw [HahnSeries.coeff_single_same]; simp
        · rw [HahnSeries.coeff_single_of_ne hn]; simp [hn]⟩⟩
  refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩ <;> apply Subtype.ext
  · change HahnSeries.single 1 _ * HahnSeries.single (-1) _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, add_neg_cancel]
    congr 1; ext y; simp
  · change HahnSeries.single (-1) _ * HahnSeries.single 1 _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, neg_add_cancel]
    congr 1; ext y; simp

/-- `𝔇` contains genuine infinite series: some `η` has `x_n = 1` for every `n ≥ 0`
(`η = ∑_{n ≥ 0} T^n`).
Checks: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem exists_coeff_eq_one : ∃ η : TwistedLaurentSeries A Φ, ∀ n : ℕ, η.coeff n = 1 := by
  let f : ℤ → Module.End ℤ A := fun n =>
    if 0 ≤ n then (((Φ⁻¹ ^ n.toNat : RingAut A) : A →+ A).toIntLinearMap) else 0
  have hbdd : BddBelow (Function.support f) := ⟨0, fun n hn => by
    by_contra h
    exact hn (if_neg h)⟩
  refine ⟨⟨HahnSeries.ofSuppBddBelow f hbdd, fun n => ⟨if 0 ≤ n then 1 else 0, fun y => ?_⟩⟩,
    fun n => ?_⟩
  · change f n y = _
    by_cases h : 0 ≤ n
    · lift n to ℕ using h
      rw [if_pos (Nat.cast_nonneg n), one_mul, zpow_neg, zpow_natCast, ← inv_pow]
      show (if 0 ≤ (n : ℤ) then (((Φ⁻¹ ^ (n : ℤ).toNat : RingAut A) : A →+ A).toIntLinearMap)
        else 0 : Module.End ℤ A) y = _
      rw [if_pos (Nat.cast_nonneg n), Int.toNat_natCast]
      rfl
    · simp [f, h]
  · change (Φ ^ (n : ℤ)) (f n 1) = 1
    simp [f]

/-- Under the standing hypotheses, `Φ` induces the `q`-th power map on the residue field:
the residue of `Φ a` is the `q`-th power of the residue of `a`. -/
theorem StandingHypotheses.residue_map_eq_pow [IsDomain A] [IsDiscreteValuationRing A] {q : ℕ}
    {π : A} (hS : StandingHypotheses A Φ q π) (a : A) :
    residue A (Φ a) = residue A a ^ q := by
  rw [← sub_eq_zero, ← map_pow, ← map_sub, residue_eq_zero_iff, hS.irreducible.maximalIdeal_eq]
  exact hS.frobenius_congr a

/-- The coefficients `x_n` determine `η = ∑ T^i x_i`: the carrier of `𝔇` is no larger than the
series with coefficients in `A`.
Checks: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem ext_coeff {η ϑ : TwistedLaurentSeries A Φ} (h : ∀ n, η.coeff n = ϑ.coeff n) :
    η = ϑ := by
  have key : ∀ (ζ : TwistedLaurentSeries A Φ) (n : ℤ) (x : A),
      (ζ : HahnSeries ℤ (Module.End ℤ A)).coeff n x = (Φ ^ (-n)) (ζ.coeff n * x) := by
    intro ζ n x
    obtain ⟨a, ha⟩ := ζ.2 n
    have hc : ζ.coeff n = a := by
      rw [coeff, ha, mul_one, ← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        RingAut.one_apply]
    rw [hc, ha]
  apply Subtype.ext
  ext n x
  rw [key, key, h]

/-- The convention `d(0) = 0` for the order of the zero series.
Checks: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem order_zero : (0 : TwistedLaurentSeries A Φ).order = 0 := by
  simp only [order, ZeroMemClass.coe_zero, HahnSeries.order_zero]

section DVR

variable [IsDomain A] [IsDiscreteValuationRing A]

/-- `s(0) = ∞`.
Checks: ht-def-the-function-s-on-the-twisted-laurent-series-ring. -/
theorem lowestCoeffVal_zero : lowestCoeffVal (0 : TwistedLaurentSeries A Φ) = ⊤ := by
  simp [lowestCoeffVal, coeff]

/-- `s(T) = 0`: the lowest coefficient of `T` is `x_1 = 1`.
Checks: ht-def-the-function-s-on-the-twisted-laurent-series-ring. -/
theorem lowestCoeffVal_T : lowestCoeffVal (T : TwistedLaurentSeries A Φ) = 0 := by
  have hord : (T : TwistedLaurentSeries A Φ).order = 1 := by
    show HahnSeries.order
      (HahnSeries.single (1 : ℤ) (((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap)) = 1
    refine HahnSeries.order_single fun h0 => ?_
    have := LinearMap.congr_fun h0 1
    simp at this
  have hc := coeff_T (Φ := Φ) 1
  rw [if_pos rfl] at hc
  rw [lowestCoeffVal, hord, hc, IsDiscreteValuationRing.addVal_one]

/-- `s(π + T) = 1` for a uniformizer `π`: `s` reads the valuation of the LOWEST coefficient `π`,
not the minimum valuation over all coefficients (which is `v(1) = 0`).
Checks: ht-def-the-function-s-on-the-twisted-laurent-series-ring. -/
theorem lowestCoeffVal_C_add_T {π : A} (hπ : Irreducible π) :
    lowestCoeffVal (C π + T : TwistedLaurentSeries A Φ) = 1 := by
  set η : TwistedLaurentSeries A Φ := C π + T with hη
  have hval : (η : HahnSeries ℤ (Module.End ℤ A)) = HahnSeries.single 0 (LinearMap.mulLeft ℤ π) +
      HahnSeries.single 1 (((Φ⁻¹ : RingAut A) : A →+ A).toIntLinearMap) := rfl
  have h0 : (η : HahnSeries ℤ (Module.End ℤ A)).coeff 0 ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h 1
    rw [hval, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (by norm_num)] at this
    simp at this
    exact hπ.ne_zero this
  have hord : η.order = 0 := by
    apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
    show 0 ≤ HahnSeries.order (η : HahnSeries ℤ (Module.End ℤ A))
    rw [HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)]
    intro j hj
    rw [hval, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.coeff_single_of_ne (by omega), add_zero]
  have hc : η.coeff 0 = π := by
    rw [hη, coeff_add', coeff_C, coeff_T, if_pos rfl, if_neg (by norm_num), add_zero]
  rw [lowestCoeffVal, hord, hc, IsDiscreteValuationRing.addVal_uniformizer hπ]

end DVR

/-- `T = T⁰·0 + T¹` is distinguished (`h = 1`, `b₀ = 0`).
Checks: ht-def-distinguished-element-of. -/
theorem isDistinguished_T [IsLocalRing A] : IsDistinguished (T : TwistedLaurentSeries A Φ) :=
  ⟨1, fun _ => 0, le_rfl, fun _ _ => zero_mem _, by simp⟩

/-- `π + T` is distinguished for `π` in the maximal ideal.
Checks: ht-def-distinguished-element-of. -/
theorem isDistinguished_C_add_T [IsLocalRing A] {π : A} (hπ : π ∈ maximalIdeal A) :
    IsDistinguished (C π + T : TwistedLaurentSeries A Φ) :=
  ⟨1, fun _ => π, le_rfl, fun _ _ => hπ, by simp⟩

/-- `1 = T⁰` is not distinguished: the degree `h` must be at least `1`.
Checks: ht-def-distinguished-element-of. -/
theorem not_isDistinguished_one [IsLocalRing A] :
    ¬ IsDistinguished (1 : TwistedLaurentSeries A Φ) := by
  rintro ⟨h, b, hh, -, heq⟩
  have hc := congrArg (fun η : TwistedLaurentSeries A Φ => η.coeff (h : ℤ)) heq
  simp only [coeff_add', coeff_sum_range, coeff_T_pow, coeff_one, lt_irrefl, if_false,
    if_true] at hc
  rw [if_neg (by omega)] at hc
  simp at hc

/-- `1 + T` is not distinguished: its constant coefficient `1` is not in `πA`.
Checks: ht-def-distinguished-element-of. -/
theorem not_isDistinguished_one_add_T [IsLocalRing A] :
    ¬ IsDistinguished (1 + T : TwistedLaurentSeries A Φ) := by
  rintro ⟨h, b, hh, hb, heq⟩
  have hc := congrArg (fun η : TwistedLaurentSeries A Φ => η.coeff ((0 : ℕ) : ℤ)) heq
  rw [coeff_add', coeff_add', coeff_sum_range, coeff_one, coeff_T, coeff_T_pow] at hc
  rw [if_pos (by simp), if_neg (by simp), if_pos (by omega), if_neg (by omega), add_zero,
    add_zero] at hc
  have h0 := hb 0 (by omega)
  rw [← hc] at h0
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h0)

section WittPlumbing

variable (p : ℕ) [Fact p.Prime]

/-- The maximal ideal of `W(𝔽̄_p)` is `(p)`. -/
theorem maximalIdeal_wittVector_eq_prepWitness :
    maximalIdeal (WittVector p (AlgebraicClosure (ZMod p))) =
      Ideal.span {(p : WittVector p (AlgebraicClosure (ZMod p)))} :=
  (WittVector.irreducible p).maximalIdeal_eq

/-- The residue field of `W(𝔽̄_p)` is `𝔽̄_p`. -/
noncomputable def wittResidueFieldEquiv_prepWitness :
    ResidueField (WittVector p (AlgebraicClosure (ZMod p))) ≃+* AlgebraicClosure (ZMod p) :=
  (Ideal.quotEquivOfEq (maximalIdeal_wittVector_eq_prepWitness p)).trans
    WittVector.quotientPEquiv

end WittPlumbing

/-- Hazewinkel's standing hypotheses (28.4.1) hold for `A = W(𝔽̄_p)`, the `p`-typical Witt
vectors of the algebraic closure of `𝔽_p`, with `Φ` the Witt vector Frobenius, `q = p` and
uniformizer `π = p`. That is, `A` is a complete DVR whose maximal ideal is generated by `p`, and
`Φ(a) ≡ a^p mod p`, `Φ(p) = p`.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem standingHypotheses_wittVector_prepWitness (p : ℕ) [hp : Fact p.Prime] :
    StandingHypotheses (WittVector p (AlgebraicClosure (ZMod p)))
      (WittVector.frobeniusEquiv p (AlgebraicClosure (ZMod p))) p
      (p : WittVector p (AlgebraicClosure (ZMod p))) where
  isAdicComplete := by
    rw [maximalIdeal_wittVector_eq_prepWitness]
    infer_instance
  isAlgClosed := IsAlgClosed.of_ringEquiv (AlgebraicClosure (ZMod p)) _
    (wittResidueFieldEquiv_prepWitness p).symm
  exists_charP := ⟨p, 1, hp.out, one_pos, (pow_one p).symm,
    charP_of_injective_ringHom (f := (wittResidueFieldEquiv_prepWitness p).symm.toRingHom)
      (wittResidueFieldEquiv_prepWitness p).symm.injective p⟩
  irreducible := WittVector.irreducible p
  frobenius_congr a := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_eq_map_frobenius, ← WittVector.constantCoeff_apply,
      map_sub, map_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.map_coeff, frobenius_def, sub_self]
  map_uniformizer := map_natCast _ p

/-- Hazewinkel's standing hypotheses (28.4.1) realised by `A = W(𝔽̄₂)`, the Witt vectors of the
algebraic closure of `𝔽₂` (a complete DVR, not a field), with `Φ` the Witt vector Frobenius
(not the identity), `q = 2` and uniformizer `π = 2`.
Catalogue: ht-def-twisted-laurent-series-ring-over-a-complete-dvr-with-algebra. -/
theorem witt2_prepWitness :
    StandingHypotheses (WittVector 2 (AlgebraicClosure (ZMod 2)))
      (WittVector.frobeniusEquiv 2 (AlgebraicClosure (ZMod 2))) 2
      (2 : WittVector 2 (AlgebraicClosure (ZMod 2))) := by
  exact_mod_cast standingHypotheses_wittVector_prepWitness 2

/-- Agreement of `LeftAssociated` with Hazewinkel §20.3.11: two elements `x, y` of a ring `R` are
left associate iff there is a unit `w ∈ R` with `x = w y` (multiplication on the left).
Catalogue: ht-def-left-associate-elements. -/
theorem leftAssociated_iff_exists_unit_mul {R : Type*} [Ring R] (x y : R) :
    LeftAssociated x y ↔ ∃ w : R, IsUnit w ∧ x = w * y := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w.isUnit, hw⟩
  · rintro ⟨w, ⟨u, rfl⟩, hw⟩
    exact ⟨u, hw⟩

end TwistedLaurentSeries

