import Canon.RingTheory.OreLocalization.Domain
import Canon.RingTheory.OreDomain
import Canon.Skein.BalancedChekhovFock
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Quaternion

open MulOpposite OreLocalization
open scoped nonZeroDivisors

section RightFractionSanity

attribute [local instance] IsRightOreDomain.oreSetMulOpposite

namespace OreDomainSanity

/-- Test ring: the free algebra `ℚ⟨x₀, x₁⟩`, as the monoid algebra of the free monoid on `Fin 2`. -/
abbrev FreeMonAlg : Type := MonoidAlgebra ℚ (FreeMonoid (Fin 2))

/-- The generator `xᵢ` of `ℚ⟨x₀, x₁⟩`. -/
noncomputable abbrev gen (i : Fin 2) : FreeMonAlg := MonoidAlgebra.single (FreeMonoid.of i) 1

/-- The quaternion `i`. -/
def qi : Quaternion ℚ := QuaternionAlgebra.mk 0 1 0 0

/-- The quaternion `j`. -/
def qj : Quaternion ℚ := QuaternionAlgebra.mk 0 0 1 0

/-- The quaternion `k`. -/
def qk : Quaternion ℚ := QuaternionAlgebra.mk 0 0 0 1

lemma qj_ne_zero : qj ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.imJ h : (1 : ℚ) = 0)

lemma qi_eq_neg_qk_mul_qj : qi = -qk * qj := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    norm_num [qi, qj, qk]

end OreDomainSanity

open OreDomainSanity

/-- Every commutative domain is a right Ore domain (`ab = ba` is a nonzero common right multiple).
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.of_commRing (R : Type*) [CommRing R] [IsDomain R] :
    IsRightOreDomain R :=
  { toIsDomain := inferInstance
    exists_mul_eq_mul_ne_zero := fun a b ha hb => ⟨b, a, mul_comm a b, mul_ne_zero ha hb⟩ }

/-- Every division ring is a right Ore domain (`a (a⁻¹ b) = b · 1 ≠ 0`).
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.of_divisionRing (K : Type*) [DivisionRing K] : IsRightOreDomain K :=
  { toIsDomain := inferInstance
    exists_mul_eq_mul_ne_zero := fun a b ha hb =>
      ⟨a⁻¹ * b, 1, by rw [mul_inv_cancel_left₀ ha, mul_one], by rwa [mul_inv_cancel_left₀ ha]⟩ }

attribute [local instance] IsRightOreDomain.of_divisionRing

/-- The zero ring is not a right Ore domain (a domain has `0 ≠ 1`).
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.not_punit : ¬ IsRightOreDomain PUnit := fun h =>
  not_nontrivial PUnit h.toIsDomain.toNontrivial

/-- The free algebra `ℚ⟨x₀, x₁⟩` is not a right Ore domain: `x₀R ∩ x₁R = 0`, since every word in
the support of `x₀ a` begins with `x₀` and every word in the support of `x₁ b` with `x₁`.
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.not_freeAlgebra : ¬ IsRightOreDomain FreeMonAlg := by
  intro h
  have hg : ∀ i, gen i ≠ 0 := fun i => MonoidAlgebra.single_ne_zero.2 one_ne_zero
  obtain ⟨x, y, hxy, hne⟩ := h.exists_mul_eq_mul_ne_zero (gen 0) (gen 1) (hg 0) (hg 1)
  apply hne
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hw : ∃ d, FreeMonoid.of 0 * d = w
  · obtain ⟨d, rfl⟩ := hw
    rw [hxy]
    refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ fun d' hd' => ?_
    have := congrArg FreeMonoid.toList hd'
    simp at this
  · simp only [not_exists] at hw
    exact MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ hw

/-- In a division ring every submonoid avoiding `0` is an Ore set (`dR = R = Rd`); e.g. the powers
of the quaternion `i`, which are normal but not central.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem Submonoid.IsNormalOreSet.of_divisionRing {K : Type*} [DivisionRing K] (D : Submonoid K)
    (h0 : (0 : K) ∉ D) : D.IsNormalOreSet := by
  refine ⟨h0, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
  have h1 : Set.range (d * ·) = Set.univ :=
    Set.eq_univ_of_forall fun r => ⟨d⁻¹ * r, mul_inv_cancel_left₀ hd0 r⟩
  have h2 : Set.range (· * d) = Set.univ :=
    Set.eq_univ_of_forall fun r => ⟨r * d⁻¹, inv_mul_cancel_right₀ hd0 r⟩
  rw [h1, h2]

/-- In `ℚ⟨x₀, x₁⟩` the powers of `x₀` do not form an Ore set: `x₀x₁ ∈ x₀R` but `x₀x₁ ∉ Rx₀`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem Submonoid.IsNormalOreSet.not_powers_gen :
    ¬ (Submonoid.powers (gen 0)).IsNormalOreSet := by
  intro h
  have hmem : gen 0 * gen 1 ∈ Set.range (· * gen 0) := by
    rw [← h.range_mul_left_eq _ (Submonoid.mem_powers _)]
    exact ⟨gen 1, rfl⟩
  obtain ⟨r, hr⟩ := hmem
  have hc := congrArg (fun z : FreeMonAlg => z.coeff (FreeMonoid.of 0 * FreeMonoid.of 1)) hr
  simp only at hc
  rw [MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d hd => ?_,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, one_mul,
    Finsupp.single_eq_same] at hc
  · exact zero_ne_one hc
  · have := congrArg (fun l => l.getLast?) (congrArg FreeMonoid.toList hd)
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this

/-- The full submonoid of `ℤ` is not an Ore set: it contains `0`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem Submonoid.IsNormalOreSet.not_top_int : ¬ (⊤ : Submonoid ℤ).IsNormalOreSet := fun h =>
  h.zero_notMem (Submonoid.mem_top 0)

namespace RightFractionRing

/-- The class of `(a, b)` is the right fraction `a b⁻¹` in `F(R)` (not the left fraction `b⁻¹ a`).
Catalogue: qt-def-classical-ring-of-right-fractions-of-an-ore-domain. -/
theorem mkFrac_eq_mul_inv {R : Type*} [Ring R] [IsRightOreDomain R] (a : R) (b : R⁰) :
    mkFrac a b = ofRing R a * (ofRing R b)⁻¹ := by
  set s : (Rᵐᵒᵖ)⁰ := ⟨op (b : R), mem_nonZeroDivisors_of_ne_zero
    ((op_ne_zero_iff _).2 (nonZeroDivisors.ne_zero b.2))⟩
  have hinv : ((op (b : R) /ₒ (1 : (Rᵐᵒᵖ)⁰)) : OreLocalization (Rᵐᵒᵖ)⁰ Rᵐᵒᵖ)⁻¹ =
      (1 : Rᵐᵒᵖ) /ₒ s :=
    inv_eq_of_mul_eq_one_right (OreLocalization.mul_inv (R := Rᵐᵒᵖ) s 1)
  have key : (op a /ₒ s : OreLocalization (Rᵐᵒᵖ)⁰ Rᵐᵒᵖ) =
      (op (b : R) /ₒ (1 : (Rᵐᵒᵖ)⁰))⁻¹ * (op a /ₒ 1) := by
    rw [hinv, OreLocalization.one_div_mul, one_mul]
  apply unop_injective
  exact key

/-- `R` embeds into its skew field of right fractions: `a ↦ a 1⁻¹` is injective.
Catalogue: qt-def-classical-ring-of-right-fractions-of-an-ore-domain. -/
theorem ofRing_injective (R : Type*) [Ring R] [IsRightOreDomain R] :
    Function.Injective (ofRing R) := by
  intro a b h
  apply op_injective
  refine numeratorHom_inj (S := (Rᵐᵒᵖ)⁰)
    (fun x hx y hy => eq_zero_of_ne_zero_of_mul_left_eq_zero (nonZeroDivisors.ne_zero hx) hy) ?_
  exact congrArg unop h

/-- In `F(ℍ[ℚ])` the right fraction `i j⁻¹` is `-k` (the left fraction `j⁻¹ i` would be `k`).
Catalogue: qt-def-classical-ring-of-right-fractions-of-an-ore-domain. -/
theorem mkFrac_quaternion_i_j :
    mkFrac qi ⟨qj, mem_nonZeroDivisors_of_ne_zero qj_ne_zero⟩ = ofRing (Quaternion ℚ) (-qk) := by
  rw [mkFrac_eq_mul_inv, mul_inv_eq_iff_eq_mul₀ ((map_ne_zero _).2 qj_ne_zero), ← map_mul]
  exact congrArg _ qi_eq_neg_qk_mul_qj

/-- Localizing at the trivial submonoid `{1}` gives back (the image of) `R`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem localization_bot (R : Type*) [Ring R] [IsRightOreDomain R] :
    localization (⊥ : Submonoid R) = (ofRing R).range := by
  refine le_antisymm (Subring.closure_le.2 ?_) fun x hx => ?_
  · rintro _ (⟨a, rfl⟩ | ⟨⟨d, hd⟩, rfl⟩)
    · exact ⟨a, rfl⟩
    · rw [Submonoid.mem_bot] at hd
      subst hd
      exact ⟨1, by simp⟩
  · obtain ⟨a, rfl⟩ := hx
    exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)

/-- Every right fraction `a d⁻¹` with `d ∈ D` lies in `R[D⁻¹]`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem mkFrac_mem_localization {R : Type*} [Ring R] [IsRightOreDomain R] (D : Submonoid R)
    (a : R) {d : R} (hd : d ∈ D) (hd0 : d ∈ R⁰) : mkFrac a ⟨d, hd0⟩ ∈ localization D := by
  rw [mkFrac_eq_mul_inv]
  exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨⟨d, hd⟩, rfl⟩))

end RightFractionRing

namespace OreDomainSanity

/-- The Lipschitz quaternion `i`. -/
def li : Quaternion ℤ := QuaternionAlgebra.mk 0 1 0 0

/-- The Lipschitz quaternion `j`. -/
def lj : Quaternion ℤ := QuaternionAlgebra.mk 0 0 1 0

/-- The Lipschitz quaternion `1 + i`: normal, not central, not a unit. -/
def onePlusI : Quaternion ℤ := QuaternionAlgebra.mk 1 1 0 0

/-- Conjugation by `1 + i` on `ℍ[ℤ]`: `(a, b, c, d) ↦ (a, b, -d, c)`. -/
def σ (x : Quaternion ℤ) : Quaternion ℤ := QuaternionAlgebra.mk x.re x.imI (-x.imK) x.imJ

/-- The inverse of `σ`: `(a, b, c, d) ↦ (a, b, d, -c)`. -/
def σinv (x : Quaternion ℤ) : Quaternion ℤ := QuaternionAlgebra.mk x.re x.imI x.imK (-x.imJ)

lemma onePlusI_ne_zero : onePlusI ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.re h : (1 : ℤ) = 0)

/-- `(1 + i) x = σ(x) (1 + i)`. -/
lemma onePlusI_mul (x : Quaternion ℤ) : onePlusI * x = σ x * onePlusI := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp only [onePlusI, σ] <;> ring

/-- `y (1 + i) = (1 + i) σ⁻¹(y)`. -/
lemma mul_onePlusI (y : Quaternion ℤ) : y * onePlusI = onePlusI * σinv y := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp only [onePlusI, σinv] <;> ring

/-- `1 + i` is normal: `(1 + i) R = R (1 + i)`. -/
lemma onePlusI_range_eq : Set.range (onePlusI * ·) = Set.range (· * onePlusI) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨σ x, (onePlusI_mul x).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨σinv y, (mul_onePlusI y).symm⟩

/-- `ℍ[ℤ]` is noncommutative, `i j ≠ j i`. -/
theorem li_mul_lj_ne : li * lj ≠ lj * li := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.imK_mul] at this
  simp only [li, lj] at this
  norm_num at this

/-- `1 + i` is not central, `(1 + i) j ≠ j (1 + i)`. -/
theorem onePlusI_mul_lj_ne : onePlusI * lj ≠ lj * onePlusI := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.imK_mul] at this
  simp only [onePlusI, lj] at this
  norm_num at this

/-- `N(1 + i) = 2`. -/
lemma normSq_onePlusI : Quaternion.normSq onePlusI = 2 := by
  rw [Quaternion.normSq_def']
  simp only [onePlusI]
  norm_num

/-- `1 + i` is not a unit of `ℍ[ℤ]` (its norm `2` is not a unit of `ℤ`). -/
theorem not_isUnit_onePlusI : ¬ IsUnit onePlusI := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 := congrArg Quaternion.normSq hb
  rw [map_mul, map_one, normSq_onePlusI] at h1
  omega

/-- `ℍ[ℤ]` is not a division ring, `2` is not a unit (its norm is `4`). -/
theorem not_isUnit_two : ¬ IsUnit (Quaternion.coe (2 : ℤ)) := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 := congrArg Quaternion.normSq hb
  rw [map_mul, map_one, Quaternion.normSq_coe, sq] at h1
  omega

/-- From `d R = R d`, every `d x` is some `x' d`. -/
lemma exists_eq_mul_right_of_range {R : Type*} [Mul R] {d : R}
    (hd : Set.range (d * ·) = Set.range (· * d)) (x : R) : ∃ x', d * x = x' * d := by
  have : d * x ∈ Set.range (· * d) := by
    rw [← hd]
    exact ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ := this
  exact ⟨x', hx'.symm⟩

/-- From `d R = R d`, every `y d` is some `d y'`. -/
lemma exists_eq_mul_left_of_range {R : Type*} [Mul R] {d : R}
    (hd : Set.range (d * ·) = Set.range (· * d)) (y : R) : ∃ y', y * d = d * y' := by
  have : y * d ∈ Set.range (d * ·) := by
    rw [hd]
    exact ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := this
  exact ⟨y', hy'.symm⟩

/-- A product of normal elements is normal. -/
lemma range_mul_left_eq_of_mul {R : Type*} [Semigroup R] {d e : R}
    (hd : Set.range (d * ·) = Set.range (· * d)) (he : Set.range (e * ·) = Set.range (· * e)) :
    Set.range (d * e * ·) = Set.range (· * (d * e)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := exists_eq_mul_right_of_range he x
    obtain ⟨x'', hx''⟩ := exists_eq_mul_right_of_range hd x'
    exact ⟨x'', show x'' * (d * e) = d * e * x by
      rw [mul_assoc d e x, hx', ← mul_assoc d x' e, hx'', mul_assoc x'' d e]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := exists_eq_mul_left_of_range hd y
    obtain ⟨y'', hy''⟩ := exists_eq_mul_left_of_range he y'
    exact ⟨y'', show d * e * y'' = y * (d * e) by
      rw [← mul_assoc y d e, hy', mul_assoc d y' e, hy'', ← mul_assoc d e y'']⟩

/-- Every power of a normal element is normal. -/
lemma range_mul_left_eq_pow {R : Type*} [Monoid R] {d : R}
    (hd : Set.range (d * ·) = Set.range (· * d)) (n : ℕ) :
    Set.range (d ^ n * ·) = Set.range (· * d ^ n) := by
  induction n with
  | zero => simp only [pow_zero, one_mul, mul_one]
  | succ n ih =>
    rw [pow_succ]
    exact range_mul_left_eq_of_mul ih hd

end OreDomainSanity

/-- The Lipschitz quaternions `ℍ[ℤ]` form a right Ore domain: for nonzero `a, b` the common right
multiple `a (ā b) = b N(a)` is nonzero. A genuine noncommutative model (`li_mul_lj_ne`) that is
not a division ring (`not_isUnit_two`), so `F(ℍ[ℤ]) = ℍ[ℚ]` is a proper extension of `ℍ[ℤ]`.
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.lipschitzQuaternion : IsRightOreDomain (Quaternion ℤ) where
  toIsDomain := inferInstance
  exists_mul_eq_mul_ne_zero a b ha hb := by
    have hN : Quaternion.coe (Quaternion.normSq a) ≠ 0 := fun h =>
      Quaternion.normSq_ne_zero.2 ha (Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm))
    refine ⟨star a * b, Quaternion.coe (Quaternion.normSq a), ?_, ?_⟩
    · rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.coe_commutes]
    · rw [← mul_assoc, Quaternion.self_mul_star]
      exact mul_ne_zero hN hb

/-- Commutative case: `ℤ` is a right Ore domain (`of_commRing` specialised); not a field
(`not_isUnit_two_int`), so `F(ℤ) = ℚ` has content.
Catalogue: qt-def-ore-domain. -/
theorem IsRightOreDomain.int : IsRightOreDomain ℤ := IsRightOreDomain.of_commRing ℤ

/-- Test for the commutative case: `2` is not a unit of `ℤ`.
Catalogue: qt-def-ore-domain. -/
theorem not_isUnit_two_int : ¬ IsUnit (2 : ℤ) := fun h => by
  rcases Int.isUnit_iff.1 h with h | h <;> omega

/-- The powers of `1 + i` form an Ore set in the Lipschitz quaternions `ℍ[ℤ]`: `0` is not a power
of `1 + i`, and `(1 + i)ⁿ R = R (1 + i)ⁿ` because `1 + i` is normal (`onePlusI_range_eq`). The
generator is neither central (`onePlusI_mul_lj_ne`) nor a unit (`not_isUnit_onePlusI`), so the
localization `ℍ[ℤ][(1 + i)⁻¹]` is a proper subring of `F(ℍ[ℤ])` strictly containing `ℍ[ℤ]`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem Submonoid.IsNormalOreSet.powers_onePlusI :
    (Submonoid.powers onePlusI).IsNormalOreSet := by
  refine ⟨fun h => ?_, fun d hd => ?_⟩
  · obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 h
    exact pow_ne_zero n onePlusI_ne_zero hn
  · obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hd
    exact range_mul_left_eq_pow onePlusI_range_eq n

/-- Commutative case: the powers of `2` form an Ore set in `ℤ` (every element of a commutative
ring is normal); `2` is not a unit (`not_isUnit_two_int`), so `ℤ[1/2] ≠ ℤ`.
Catalogue: qt-def-ore-set-and-ore-localization. -/
theorem Submonoid.IsNormalOreSet.powers_two_int : (Submonoid.powers (2 : ℤ)).IsNormalOreSet := by
  refine ⟨fun h => ?_, fun d _ => congrArg Set.range (funext fun x => mul_comm d x)⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 h
  exact pow_ne_zero n two_ne_zero hn

section OreCondition

/-- The class is the library's predicate `IsOreDomain`: a domain with the right Ore condition. -/
theorem isRightOreDomain_iff_isOreDomain (R : Type*) [Ring R] :
    IsRightOreDomain R ↔ IsOreDomain R :=
  ⟨fun h => ⟨h.toIsDomain, h.exists_mul_eq_mul_ne_zero⟩,
    fun h => { toIsDomain := h.1, exists_mul_eq_mul_ne_zero := h.2 }⟩

/-- The Ore condition in the source's form: for nonzero `a`, `b` the right ideals `aR` and `bR`
meet outside zero. -/
theorem IsRightOreDomain.exists_mem_range_inter (R : Type*) [Ring R] [IsRightOreDomain R]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ c ∈ Set.range (a * ·) ∩ Set.range (b * ·) := by
  obtain ⟨x, y, hxy, hne⟩ := IsRightOreDomain.exists_mul_eq_mul_ne_zero a b ha hb
  exact ⟨a * x, hne, ⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩

end OreCondition

namespace RightFractionRing

section Fractions

variable {R : Type*} [Ring R] [IsRightOreDomain R]

/-- The fraction `a 1⁻¹` is the image of `a` under the embedding `R → F(R)`. -/
theorem mkFrac_one (a : R) : mkFrac a 1 = ofRing R a := by
  rw [mkFrac_eq_mul_inv, OneMemClass.coe_one, map_one, inv_one, mul_one]

/-- Every element of `F(R)` is a right fraction `a b⁻¹` with `b ≠ 0`, so `F(R)` is no larger than
the set of classes of pairs. -/
theorem exists_mkFrac_eq (x : RightFractionRing R) : ∃ (a : R) (b : R⁰), mkFrac a b = x := by
  obtain ⟨y, rfl⟩ : ∃ y : OreLocalization (Rᵐᵒᵖ)⁰ Rᵐᵒᵖ, op y = x := ⟨unop x, rfl⟩
  induction y using OreLocalization.ind with
  | _ r s =>
    refine ⟨unop r, ⟨unop (s : Rᵐᵒᵖ), mem_nonZeroDivisors_of_ne_zero
      ((unop_ne_zero_iff _).2 (nonZeroDivisors.ne_zero s.2))⟩, ?_⟩
    rfl

/-- The image of a nonzero element is nonzero. -/
theorem ofRing_ne_zero (b : R⁰) : ofRing R (b : R) ≠ 0 :=
  fun h => nonZeroDivisors.ne_zero b.2 (ofRing_injective R (h.trans (map_zero _).symm))

/-- The equivalence of pairs: `a b⁻¹ = c d⁻¹` exactly when `a f = c g` and `b f = d g` for some
nonzero `f`, `g`. -/
theorem mkFrac_eq_mkFrac_iff (a c : R) (b d : R⁰) :
    mkFrac a b = mkFrac c d ↔
      ∃ f g : R, f ≠ 0 ∧ g ≠ 0 ∧ a * f = c * g ∧ (b : R) * f = d * g := by
  rw [mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  constructor
  · intro h
    obtain ⟨f, g, hfg, hne⟩ := IsRightOreDomain.exists_mul_eq_mul_ne_zero (b : R) (d : R)
      (nonZeroDivisors.ne_zero b.2) (nonZeroDivisors.ne_zero d.2)
    have hf : f ≠ 0 := right_ne_zero_of_mul hne
    have hg : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hne)
    have hιf : ofRing R f ≠ 0 := fun h0 => hf (ofRing_injective R (h0.trans (map_zero _).symm))
    have hιg : ofRing R g ≠ 0 := fun h0 => hg (ofRing_injective R (h0.trans (map_zero _).symm))
    refine ⟨f, g, hf, hg, ofRing_injective R ?_, hfg⟩
    have h1 : ofRing R (a * f) / ofRing R ((b : R) * f) =
        ofRing R (c * g) / ofRing R ((d : R) * g) := by
      rw [map_mul, map_mul, map_mul, map_mul, mul_div_mul_right _ _ hιf,
        mul_div_mul_right _ _ hιg, h]
    rw [hfg] at h1
    exact (div_left_inj' ((map_ne_zero_iff _ (ofRing_injective R)).2 (hfg ▸ hne))).1 h1
  · rintro ⟨f, g, hf, hg, h1, h2⟩
    have hιf : ofRing R f ≠ 0 := fun h0 => hf (ofRing_injective R (h0.trans (map_zero _).symm))
    have hιg : ofRing R g ≠ 0 := fun h0 => hg (ofRing_injective R (h0.trans (map_zero _).symm))
    rw [← mul_div_mul_right _ _ hιf, ← mul_div_mul_right (ofRing R c) _ hιg, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, h1, h2]

/-- The sum of right fractions over a common right multiple `b e = d f = g` of the denominators:
`a b⁻¹ + c d⁻¹ = (a e + c f) g⁻¹`. -/
theorem mkFrac_add_mkFrac (a c e f : R) (b d g : R⁰) (he : (b : R) * e = g)
    (hf : (d : R) * f = g) : mkFrac a b + mkFrac c d = mkFrac (a * e + c * f) g := by
  have hg := ofRing_ne_zero g
  have hιe : ofRing R e ≠ 0 := fun h0 => hg (by rw [← he, map_mul, h0, mul_zero])
  have hιf : ofRing R f ≠ 0 := fun h0 => hg (by rw [← hf, map_mul, h0, mul_zero])
  rw [mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv, ← mul_div_mul_right (ofRing R a) _ hιe, ← mul_div_mul_right (ofRing R c) _ hιf,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, he, hf, ← add_div, ← map_add]

/-- The product of right fractions: if `c f = b e` with `f ≠ 0`, then
`a b⁻¹ · c d⁻¹ = (a e) (d f)⁻¹`. -/
theorem mkFrac_mul_mkFrac (a c e : R) (b d f : R⁰) (h : c * f = b * e) :
    mkFrac a b * mkFrac c d = mkFrac (a * e) (d * f) := by
  have hb := ofRing_ne_zero b
  have hf := ofRing_ne_zero f
  have key : (ofRing R (b : R))⁻¹ * ofRing R c = ofRing R e * (ofRing R (f : R))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hf, mul_assoc, ← map_mul, h, map_mul, inv_mul_cancel_left₀ hb]
  rw [mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, Submonoid.coe_mul, map_mul, map_mul,
    mul_inv_rev, mul_assoc (ofRing R a), ← mul_assoc _ (ofRing R c), key]
  simp only [mul_assoc]

/-- A product with zero numerator on the right is zero: `a b⁻¹ · 0 d⁻¹ = 0 · 1⁻¹`. -/
theorem mkFrac_mul_mkFrac_zero (a : R) (b d : R⁰) : mkFrac a b * mkFrac 0 d = mkFrac 0 1 := by
  rw [mkFrac_eq_mul_inv, mkFrac_eq_mul_inv, mkFrac_eq_mul_inv]
  simp

end Fractions

/-- In `F(ℤ)` the image of `2` is invertible, although `2` is not a unit of `ℤ`. -/
theorem isUnit_ofRing_two_int : IsUnit (@ofRing ℤ _ IsRightOreDomain.int 2) :=
  isUnit_iff_ne_zero.2 fun h => two_ne_zero
    (@ofRing_injective ℤ _ IsRightOreDomain.int _ _ (h.trans (map_zero _).symm))

/-- The embedding `ℤ → F(ℤ)` is not surjective: `2⁻¹` is not the image of an integer. -/
theorem not_surjective_ofRing_int : ¬ Function.Surjective (@ofRing ℤ _ IsRightOreDomain.int) := by
  let _ := IsRightOreDomain.int
  intro h
  obtain ⟨n, hn⟩ := h (ofRing ℤ 2)⁻¹
  have h2 : ofRing ℤ 2 ≠ 0 :=
    fun h0 => two_ne_zero (ofRing_injective ℤ (h0.trans (map_zero _).symm))
  have h1 : ofRing ℤ (2 * n) = ofRing ℤ 1 := by
    rw [map_mul, hn, mul_inv_cancel₀ h2, map_one]
  have := ofRing_injective ℤ h1
  omega

section Universal

variable {R : Type*} [Ring R] [IsRightOreDomain R]

/-- An embedding of `R` in a division ring `K` extends uniquely to `F(R) → K`, so `F(R)` is the
skew field generated by `R`; the extension sends `a b⁻¹` to `φ a (φ b)⁻¹`. -/
theorem existsUnique_extension {K : Type*} [DivisionRing K] (φ : R →+* K)
    (hφ : Function.Injective φ) :
    ∃! ψ : RightFractionRing R →+* K, ψ.comp (ofRing R) = φ := by
  let f : Rᵐᵒᵖ →+* Kᵐᵒᵖ := RingHom.op φ
  have hf : ∀ s : (Rᵐᵒᵖ)⁰, f (s : Rᵐᵒᵖ) ≠ 0 := fun s h0 => by
    refine nonZeroDivisors.ne_zero s.2 (unop_injective (hφ ?_))
    simpa [f] using congrArg unop h0
  let fS : (Rᵐᵒᵖ)⁰ →* Kᵐᵒᵖˣ :=
    { toFun := fun s => Units.mk0 (f s) (hf s)
      map_one' := Units.ext (map_one f)
      map_mul' := fun s t => Units.ext (map_mul f _ _) }
  let u := OreLocalization.universalHom f fS (fun _ => rfl)
  let ψ : RightFractionRing R →+* K :=
    (RingEquiv.opOp K).symm.toRingHom.comp (RingHom.op u)
  refine ⟨ψ, RingHom.ext fun a => ?_, fun χ hχ => RingHom.ext fun x => ?_⟩
  · change unop (u (numeratorHom (op a))) = φ a
    rw [show u (numeratorHom (op a)) = f (op a) from OreLocalization.universalHom_commutes f fS _]
    rfl
  · obtain ⟨a, b, rfl⟩ := exists_mkFrac_eq x
    have hψ : ∀ c, ψ (ofRing R c) = φ c := fun c => by
      change unop (u (numeratorHom (op c))) = φ c
      rw [show u (numeratorHom (op c)) = f (op c) from OreLocalization.universalHom_commutes f fS _]
      rfl
    have hχ' : ∀ c, χ (ofRing R c) = φ c := fun c => DFunLike.congr_fun hχ c
    rw [mkFrac_eq_mul_inv, map_mul, map_mul, map_inv₀, map_inv₀, hχ', hχ', hψ, hψ]

end Universal

section ChekhovFock

open Skein

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R]

/-- A quantum torus over a domain, on a lattice, is a right Ore domain. -/
theorem isRightOreDomain_quantumTorus {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] (q : Rˣ)
    (ω : Λ →+ Λ →+ ℤ) : IsRightOreDomain (QuantumTorus R q ω) :=
  { toIsDomain := inferInstance
    exists_mul_eq_mul_ne_zero := fun _ _ ha hb => by
      obtain ⟨u, v, hu, -, h⟩ := QuantumTorus.exists_right_common_multiple ha hb
      exact ⟨u, v, h, mul_ne_zero ha hu⟩ }

/-- The source's example, the balanced Chekhov–Fock algebra `Z` of a triangulated surface over a
domain: it is a right Ore domain, it embeds in its fraction algebra `F(Z)`, every element of
`F(Z)` is a fraction `U V⁻¹`, and the fraction of two monomials is a monomial,
`Z^k (Z^l)⁻¹ = ω ^ (-(k - l, l)) Z^(k - l)` for the Weil–Petersson form. -/
theorem balancedChekhovFock_fractions (ω : Rˣ) (side : F → Fin 3 → E)
    (k l : Surface.balancedExponents side) :
    ∃ h : IsRightOreDomain (BalancedChekhovFock R ω side),
      Function.Injective (@ofRing _ _ h) ∧ (∀ x, ∃ U V, @mkFrac _ _ h U V = x) ∧
      ∀ hl : QuantumTorus.e ω (weilPeterssonForm side) l ∈ (BalancedChekhovFock R ω side)⁰,
        @mkFrac _ _ h (QuantumTorus.e ω (weilPeterssonForm side) k) ⟨_, hl⟩ =
          @ofRing _ _ h (((ω ^ (-weilPeterssonForm side (k - l) l) : Rˣ) : R) •
            QuantumTorus.e ω (weilPeterssonForm side) (k - l)) := by
  let h : IsRightOreDomain (BalancedChekhovFock R ω side) :=
    isRightOreDomain_quantumTorus ω (weilPeterssonForm side)
  refine ⟨h, ofRing_injective _, exists_mkFrac_eq, fun hl => ?_⟩
  let hn := ofRing_ne_zero (R := BalancedChekhovFock R ω side) ⟨_, hl⟩
  rw [mkFrac_eq_mul_inv, mul_inv_eq_iff_eq_mul₀ hn, ← map_mul]
  congr 1
  show _ = (((ω ^ (-weilPeterssonForm side (k - l) l) : Rˣ) : R) •
    QuantumTorus.e ω (weilPeterssonForm side) (k - l) : QuantumTorus R ω (weilPeterssonForm side))
      * QuantumTorus.e ω (weilPeterssonForm side) l
  rw [smul_mul_assoc, QuantumTorus.e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul, sub_add_cancel]

end ChekhovFock

end RightFractionRing

end RightFractionSanity
