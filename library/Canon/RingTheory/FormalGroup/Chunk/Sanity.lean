import Canon.RingTheory.FormalGroup.Chunk
import Canon.AlgebraicGeometry.Group.Multiplicative
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.LinearCombination

open MvPowerSeries Finset

/-- `C_2(X, Y) = XY` over `ℤ`. `2` is a prime power, so `d = 2` and
`(1/2)[(X + Y)^2 - X^2 - Y^2] = XY`.
Catalogue: ht-def-symmetric-2-cocycle-lazard. -/
theorem FormalGroup.lazardCocycle_two :
    FormalGroup.lazardCocycle ℤ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hv : Nat.primePowerBase 2 = 2 := by
    rw [Nat.primePowerBase, if_pos Nat.prime_two.isPrimePow, Nat.prime_two.minFac_eq]
  have hI : Ioo 0 2 = {1} := by
    ext x; simp only [mem_Ioo, mem_singleton]; omega
  rw [FormalGroup.lazardCocycle, hI, sum_singleton, hv]
  norm_num

/-- Characterisation at a prime power: `C_4(X, Y) = 2X Y^3 + 3X^2 Y^2 + 2X^3 Y` over `ℤ`
(`d = 2`, so `2 C_4 = (X + Y)^4 - X^4 - Y^4`).
Catalogue: ht-def-symmetric-2-cocycle-lazard. -/
theorem FormalGroup.lazardCocycle_four :
    FormalGroup.lazardCocycle ℤ 4 =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 := by
  have hv : Nat.primePowerBase (2 ^ 2) = 2 := by
    rw [Nat.primePowerBase, if_pos (Nat.prime_two.isPrimePow.pow two_ne_zero),
      Nat.prime_two.pow_minFac two_ne_zero]
  norm_num at hv
  have hI : Ioo 0 4 = {1, 2, 3} := by
    ext x; simp only [mem_Ioo, mem_insert, mem_singleton]; omega
  rw [FormalGroup.lazardCocycle, hI, hv]
  simp [sum_insert, Nat.choose]
  ring

/-- Characterisation at a non-prime-power: `C_6(X, Y) = (X + Y)^6 - X^6 - Y^6` over `ℤ` (`d = 1`).
Catalogue: ht-def-symmetric-2-cocycle-lazard. -/
theorem FormalGroup.lazardCocycle_six :
    FormalGroup.lazardCocycle ℤ 6 =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 6 - MvPolynomial.X 0 ^ 6 -
        MvPolynomial.X 1 ^ 6 := by
  have hv : Nat.primePowerBase 6 = 1 := by
    rw [Nat.primePowerBase, if_neg]
    rw [isPrimePow_iff_unique_prime_dvd]
    rintro ⟨p, -, hu⟩
    have h2 := hu 2 ⟨Nat.prime_two, by norm_num⟩
    have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
    omega
  have hI : Ioo 0 6 = {1, 2, 3, 4, 5} := by
    ext x; simp only [mem_Ioo, mem_insert, mem_singleton]; omega
  rw [FormalGroup.lazardCocycle, hI, hv]
  simp [sum_insert, Nat.choose]
  ring

/-- Degenerate cases, decided in the definition: `C_0 = 0` (the formula would give `-1`) and
`C_1 = 0` (as the formula), over any commutative semiring.
Catalogue: ht-def-symmetric-2-cocycle-lazard. -/
theorem FormalGroup.lazardCocycle_zero_and_one (R : Type*) [CommSemiring R] :
    FormalGroup.lazardCocycle R 0 = 0 ∧ FormalGroup.lazardCocycle R 1 = 0 := by
  constructor <;>
  · rw [FormalGroup.lazardCocycle, show Ioo 0 _ = ∅ by decide, sum_empty]

/-- Degenerate case: over `ℤ` there is no chunk of order `0` (the linear part `X + Y` has degree
`1 > 0`).
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroupChunk.isEmpty_zero : IsEmpty (FormalGroupChunk ℤ 0) := by
  refine ⟨fun c => ?_⟩
  have h := c.lin_coeff_X
  rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by have := c.totalDegree_le; simp; omega)] at h
  exact zero_ne_one h

/-- Non-instance (degree bound): `X + Y + XY` is not a chunk of order `1` over `ℤ`, although it is
associative.
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroupChunk.not_exists_order_one_mul :
    ¬ ∃ c : FormalGroupChunk ℤ 1, c.toPolynomial =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rintro ⟨c, hc⟩
  have h0 : c.toPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      have := c.totalDegree_le
      rw [Finsupp.support_add_eq (by simp),
        sum_union (by simp)]
      simp
      omega)
  rw [hc, show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul]] at h0
  simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial] at h0

/-- Non-instance (associativity modulo degree `m + 1`): `X + Y + X^2 + Y^2` is not a chunk of
order `2` over `𝔽₂`. It is symmetric with linear part `X + Y`, but the coefficients of `X^2` in
`F(F(X, Y), Z)` and `F(X, F(Y, Z))` are `0` and `1`.
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroupChunk.not_exists_sq_zmod_two :
    ¬ ∃ c : FormalGroupChunk (ZMod 2) 2, c.toPolynomial =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
  rintro ⟨c, hc⟩
  have h2 : (2 : MvPowerSeries (Fin 3) (ZMod 2)) = 0 := by
    have : ((2 : ℕ) : MvPowerSeries (Fin 3) (ZMod 2)) = 0 := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin 3) (R := ZMod 2)), ZMod.natCast_self,
        map_zero]
    exact_mod_cast this
  have hL : (c.toPolynomial : MvPowerSeries (Fin 2) (ZMod 2)).subst
      ![(c.toPolynomial : MvPowerSeries (Fin 2) (ZMod 2)).subst
        ![(X 0 : MvPowerSeries (Fin 3) (ZMod 2)), X 1], X 2] =
      X 0 + X 1 + X 2 + X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 2 := by
    rw [hc, subst_coe, subst_coe]
    simp
    linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 0 * X 1 + X 0 ^ 3 + X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1 +
      X 1 ^ 3 + X 0 ^ 2 * X 1 ^ 2 : MvPowerSeries (Fin 3) (ZMod 2)) * h2
  have hR : (c.toPolynomial : MvPowerSeries (Fin 2) (ZMod 2)).subst
      ![(X 0 : MvPowerSeries (Fin 3) (ZMod 2)),
        (c.toPolynomial : MvPowerSeries (Fin 2) (ZMod 2)).subst
          ![(X 1 : MvPowerSeries (Fin 3) (ZMod 2)), X 2]] =
      X 0 + X 1 + X 2 + X 0 ^ 2 + X 1 ^ 4 + X 2 ^ 4 := by
    rw [hc, subst_coe, subst_coe]
    simp
    linear_combination (X 1 ^ 2 + X 2 ^ 2 + X 1 * X 2 + X 1 ^ 3 + X 1 * X 2 ^ 2 + X 1 ^ 2 * X 2 +
      X 2 ^ 3 + X 1 ^ 2 * X 2 ^ 2 : MvPowerSeries (Fin 3) (ZMod 2)) * h2
  have h := c.assoc (Finsupp.single 0 2) (by simp)
  rw [hL, hR] at h
  simp [coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff] at h

/-- Characterisation: over any commutative ring, every chunk of order `1` is `X + Y` (degree
`≤ 1`, no constant term, linear part `X + Y`).
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroupChunk.toPolynomial_eq_of_order_one {R : Type*} [CommRing R]
    (c : FormalGroupChunk R 1) :
    c.toPolynomial = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  ext d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  have hsum : ∑ i ∈ d.support, d i = d 0 + d 1 := by
    rw [sum_subset (subset_univ _) (fun i _ hi => by simpa using hi), Fin.sum_univ_two]
  by_cases hd : d 0 + d 1 ≤ 1
  · rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1))
      with h | h | h
    · obtain rfl : d = 0 := by ext i; fin_cases i <;> simp [h.1, h.2]
      rw [← MvPolynomial.constantCoeff_eq, c.zero_constantCoeff]
      simp
    · obtain rfl : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h.1, h.2]
      simp [c.lin_coeff_X, Finsupp.single_left_inj one_ne_zero]
    · obtain rfl : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h.1, h.2]
      simp [c.lin_coeff_Y, Finsupp.single_left_inj one_ne_zero]
  · rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by have := c.totalDegree_le; omega)]
    have h0 : Finsupp.single (0 : Fin 2) 1 ≠ d := by
      rintro rfl; simp at hd
    have h1 : Finsupp.single (1 : Fin 2) 1 ≠ d := by
      rintro rfl; simp at hd
    simp [h0, h1]

/-- For every commutative formal group law `F` over a commutative ring, the degree-`≤ 1`
truncation of `F`, a chunk of order `1`, is `X + Y`.
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroup.toChunk_one_toPolynomial {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] :
    (F.toChunk 1 one_ne_zero).toPolynomial = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  FormalGroupChunk.toPolynomial_eq_of_order_one _

/-- The order-`1` truncation of the multiplicative formal group law `X + Y + XY` over `ℤ`
is `X + Y`.
Catalogue: ht-con-truncation-f-m-x-y-of-a-formal-group-law-to-a-chunk. -/
theorem FormalGroup.toChunk_mul_one :
    ((FormalGroup.𝔾ₘ (R := ℤ)).toChunk 1 one_ne_zero).toPolynomial =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have hm : (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) +
        ((MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 :
          MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial]
  have h1 : truncTotal 2 ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :
      MvPowerSeries (Fin 2) ℤ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [truncTotal_coe_eq_self_iff _ two_ne_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans_lt ?_
    simp [MvPolynomial.totalDegree_X]
  have h2 : truncTotal 2 ((MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 :
      MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) = 0 := by
    ext d
    rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
    split_ifs with hd he
    · subst he
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hd
      omega
    all_goals simp
  show truncTotal (1 + 1) _ = _
  rw [hm, map_add, h1, h2, _root_.add_zero]

/-- Agreement: a polynomial formal group law of total degree `≤ m` is its own truncation; for the
multiplicative law `X + Y + XY` over `ℤ` and `m = 2`, `F^{[2]} = X + Y + XY`.
Catalogue: ht-con-truncation-f-m-x-y-of-a-formal-group-law-to-a-chunk. -/
theorem FormalGroup.toChunk_mul_two :
    ((FormalGroup.𝔾ₘ (R := ℤ)).toChunk 2 two_ne_zero).toPolynomial =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hm : (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) := by
    simp
  show truncTotal (2 + 1) _ = _
  rw [hm, truncTotal_coe_eq_self_iff _ (by norm_num)]
  refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt
    ((MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_))
    ((MvPolynomial.totalDegree_mul _ _).trans_lt ?_)) <;>
  simp [MvPolynomial.totalDegree_X]

/-- Characterisation: for every commutative formal group law `F` over a commutative ring and every
order `m ≥ 1`, the coefficient of `F^{[m]}` at the monomial `d` is that of `F` when `d` has total
degree `≤ m` and `0` otherwise.
Catalogue: ht-con-truncation-f-m-x-y-of-a-formal-group-law-to-a-chunk. -/
theorem FormalGroup.coeff_toChunk {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (m : ℕ) (hm : m ≠ 0) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (F.toChunk m hm).toPolynomial =
      if d.degree ≤ m then MvPowerSeries.coeff d F.toPowerSeries else 0 := by
  show MvPolynomial.coeff d (truncTotal (m + 1) F.toPowerSeries) = _
  rw [coeff_truncTotal_eq_ite]
  simp only [Nat.lt_succ_iff]

open CategoryTheory MonoidalCategory AlgebraicGeometry.FunctorOfPoints in
/-- Agreement with Canon's additive group scheme `AlgebraicGeometry.additiveGroupFunctor`
(ht-def-additive-group-scheme) over `ℤ`: for every commutative ring `A`, the points of
`additiveGroup ℤ` at `A` are those of `additiveGroupFunctor` at `A` (both are `A`), and the
addition of the group object `additiveGroup ℤ` is the addition of `additiveGroupFunctor.obj A`.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
theorem AlgebraicGeometry.FunctorOfPoints.additiveGroup_add_app (A : Type) [CommRing A]
    (a b : A) :
    (AddMonObj.add : additiveGroup.{0} ℤ ⊗ additiveGroup.{0} ℤ ⟶ additiveGroup ℤ).app
        (CommAlgCat.of ℤ A) ((a, b) : A × A) =
      ((a : AlgebraicGeometry.additiveGroupFunctor.obj (CommRingCat.of A)) + b :
        AlgebraicGeometry.additiveGroupFunctor.obj (CommRingCat.of A)) :=
  rfl

open AlgebraicGeometry.FunctorOfPoints in
/-- For `n = 4` (`d_4 = 2`) `a ∈ 𝔾ₐ(ℤ)` acts on `x ∈ A¹⟨4⟩(ℤ)` by `x ↦ x - 2a` (the
source's `(x, a) ↦ x - 2a`; the action map takes the pair `(a, x)`); in particular `(0, 1) ↦ -2`.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
theorem AlgebraicGeometry.FunctorOfPoints.gaShiftAction_four (x a : ℤ) :
    (gaShiftAction.{0} ℤ 4).app (CommAlgCat.of ℤ ℤ) ((a, x) : ℤ × ℤ) = x - 2 * a := by
  have hv : Nat.primePowerBase (2 ^ 2) = 2 := by
    rw [Nat.primePowerBase, if_pos (Nat.prime_two.isPrimePow.pow two_ne_zero),
      Nat.prime_two.pow_minFac two_ne_zero]
  norm_num at hv
  show x - ((Nat.primePowerBase 4 : ℕ) : ℤ) * a = x - 2 * a
  rw [hv]
  norm_num

open AlgebraicGeometry.FunctorOfPoints in
/-- For `n = 6` (not a prime power, `d_6 = 1`) `a ∈ 𝔾ₐ(ℤ)` acts on `x ∈ A¹⟨6⟩(ℤ)` by
`x ↦ x - a` (the source's `(x, a) ↦ x - a`; the action map takes the pair `(a, x)`).
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
theorem AlgebraicGeometry.FunctorOfPoints.gaShiftAction_six (x a : ℤ) :
    (gaShiftAction.{0} ℤ 6).app (CommAlgCat.of ℤ ℤ) ((a, x) : ℤ × ℤ) = x - a := by
  have hv : Nat.primePowerBase 6 = 1 := by
    rw [Nat.primePowerBase, if_neg]
    rw [isPrimePow_iff_unique_prime_dvd]
    rintro ⟨p, -, hu⟩
    have h2 := hu 2 ⟨Nat.prime_two, by norm_num⟩
    have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
    omega
  show x - ((Nat.primePowerBase 6 : ℕ) : ℤ) * a = x - a
  rw [hv]
  norm_num

open AlgebraicGeometry.FunctorOfPoints in
/-- Degenerate case: over `𝔽₂` the action of `𝔾ₐ` on `A¹⟨2⟩` is trivial, since `d_2 = 2 = 0`.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
theorem AlgebraicGeometry.FunctorOfPoints.gaShiftAction_two_zmod_two (x a : ZMod 2) :
    (gaShiftAction.{0} (ZMod 2) 2).app (CommAlgCat.of (ZMod 2) (ZMod 2))
      ((a, x) : ZMod 2 × ZMod 2) = x := by
  have hv : Nat.primePowerBase 2 = 2 := by
    rw [Nat.primePowerBase, if_pos Nat.prime_two.isPrimePow, Nat.prime_two.minFac_eq]
  show x - ((Nat.primePowerBase 2 : ℕ) : ZMod 2) * a = x
  rw [hv, ZMod.natCast_self, zero_mul, sub_zero]

/-- Inhabitant: the chunk of order `2` over `ℤ` given by the truncation `F^{[2]} = X + Y + XY` of
the multiplicative formal group law (Hazewinkel, Example (5.7.2), applied to `𝔾ₘ`); its quadratic
term is nonzero (`FormalGroup.toChunk_mul_two`), so it is not the additive chunk `X + Y`.
Catalogue: ht-def-formal-group-law-chunk. -/
noncomputable def FormalGroupChunk.mulOrderTwo : FormalGroupChunk ℤ 2 :=
  (FormalGroup.𝔾ₘ (R := ℤ)).toChunk 2 two_ne_zero

/-- The inhabitant `FormalGroupChunk.mulOrderTwo` is the polynomial `X + Y + XY`.
Catalogue: ht-def-formal-group-law-chunk. -/
theorem FormalGroupChunk.mulOrderTwo_toPolynomial :
    FormalGroupChunk.mulOrderTwo.toPolynomial =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :=
  FormalGroup.toChunk_mul_two
