/-
Integrals of the small quantum group of sl₂.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.IntegralField
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# Integrals in and on `u_ζ(sl₂)`

For `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` the coordinate along
`F ^ (ℓ-1) K E ^ (ℓ-1)` in the basis `F ^ a K ^ b E ^ c` satisfies `(φ ⊗ id) Δ x = φ x • 1` and
the coordinate along `F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)` satisfies `(id ⊗ φ) Δ x = φ x • 1`.  The element
`F ^ (ℓ-1) π₁ E ^ (ℓ-1)`, with `π₁ = ℓ⁻¹ ∑ ζ ^ (2 i) K ^ i`, is a left and right integral.

## Main results

* `QuantumGroup.SmallSlTwo.isRightIntegralOn_pbwCoord`,
  `QuantumGroup.SmallSlTwo.isLeftIntegralOn_pbwCoord`: the two integrals on the algebra.
* `QuantumGroup.SmallSlTwo.isUnimodular`: the algebra is unimodular.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] isSmallRoot

/-- The basis `F ^ a K ^ b E ^ c`, `a, c < ℓ`, `b` modulo `ℓ`. -/
def pbwBasis : Module.Basis (Fin ℓ × ZMod ℓ × Fin ℓ) k (SmallSlTwo ζ ℓ) :=
  (UqSl2.smallPbwBasis ζ ℓ).map (algEquivQuotient ζ ℓ).symm.toLinearEquiv

/-- The members of the basis. -/
theorem pbwBasis_apply (σ : Fin ℓ × ZMod ℓ × Fin ℓ) :
    pbwBasis ζ ℓ σ = F ζ ℓ ^ (σ.1 : ℕ) * K ζ ℓ ^ σ.2.1.val * E ζ ℓ ^ (σ.2.2 : ℕ) := by
  rw [pbwBasis, Module.Basis.map_apply, UqSl2.smallPbwBasis_apply]
  show ofQuotient ζ ℓ _ = _
  simp [quotientGen]

omit hodd hζ in
/-- `K ^ n` depends on `n` modulo `ℓ` only. -/
theorem K_pow_val_natCast (n : ℕ) : K ζ ℓ ^ ((n : ZMod ℓ).val) = K ζ ℓ ^ n := by
  rw [ZMod.val_natCast]
  exact (pow_eq_pow_mod n (K_pow ζ ℓ)).symm

variable [NeZero ℓ]

/-- The coordinate along `F ^ (ℓ-1) K ^ b E ^ (ℓ-1)`. -/
def pbwCoord (b : ZMod ℓ) : SmallSlTwo ζ ℓ →ₗ[k] k :=
  (pbwBasis ζ ℓ).coord (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos⟩, b,
    ⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) Nat.one_pos⟩)

/-- The value of the coordinate at every monomial. -/
theorem pbwCoord_monomial (b : ZMod ℓ) (i n j : ℕ) :
    pbwCoord ζ ℓ b (F ζ ℓ ^ i * K ζ ℓ ^ n * E ζ ℓ ^ j) =
      if i = ℓ - 1 ∧ (n : ZMod ℓ) = b ∧ j = ℓ - 1 then 1 else 0 := by
  rcases Nat.lt_or_ge i ℓ with hi | hi
  · rcases Nat.lt_or_ge j ℓ with hj | hj
    · rw [← K_pow_val_natCast, ← pbwBasis_apply ζ ℓ (⟨i, hi⟩, (n : ZMod ℓ), ⟨j, hj⟩), pbwCoord,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [Prod.ext_iff, Fin.ext_iff]
    · rw [pow_eq_zero_of_le hj (E_pow ζ ℓ), mul_zero, map_zero, if_neg]
      have := NeZero.pos ℓ
      omega
  · rw [pow_eq_zero_of_le hi (F_pow ζ ℓ), zero_mul, zero_mul, map_zero, if_neg]
    have := NeZero.pos ℓ
    omega

omit hodd hζ [NeZero ℓ] in
/-- `E ^ n K` is a multiple of `K E ^ n`. -/
theorem exists_E_pow_mul_K (n : ℕ) :
    ∃ c : k, E ζ ℓ ^ n * K ζ ℓ = c • (K ζ ℓ * E ζ ℓ ^ n) := by
  refine ⟨((((ζ : k) ^ 2) ^ n))⁻¹, ?_⟩
  rw [QOscillator.mul_pow_of_mul_eq_smul (K_mul_E ζ ℓ) n, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ζ.ne_zero)), one_smul]

omit [NeZero ℓ] in
/-- `Δ (F ^ a)` by its first legs `F ^ i K ^ (-(a - i))`, and by its second legs `F ^ i`, with
the complementary leg of the top term. -/
theorem exists_comul_F_pow (a : ℕ) :
    (∃ u : ℕ → SmallSlTwo ζ ℓ, u a = 1 ∧
      Coalgebra.comul (R := k) (F ζ ℓ ^ a) =
        ∑ i ∈ Finset.range (a + 1), (F ζ ℓ ^ i * (K ζ ℓ ^ (ℓ - 1)) ^ (a - i)) ⊗ₜ[k] u i) ∧
    ∃ u : ℕ → SmallSlTwo ζ ℓ, u a = (K ζ ℓ ^ (ℓ - 1)) ^ a ∧
      Coalgebra.comul (R := k) (F ζ ℓ ^ a) =
        ∑ i ∈ Finset.range (a + 1), u i ⊗ₜ[k] (F ζ ℓ ^ i) := by
  constructor
  · induction a with
    | zero => exact ⟨fun _ => 1, rfl, by simp [Algebra.TensorProduct.one_def]⟩
    | succ a ih =>
      obtain ⟨u, hu, he⟩ := ih
      refine ⟨fun i =>
        (if 1 ≤ i then (((ζ : k) ^ 2)⁻¹) ^ ((ℓ - 1) * (a + 1 - i)) • u (i - 1) else 0) +
        (if i ≤ a then u i * F ζ ℓ else 0), by simp [hu], ?_⟩
      · rw [pow_succ, Bialgebra.comul_mul, he, comul_F, Finset.sum_mul]
        simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, tmul_add,
          Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ' _ (a + 1), if_neg (by omega), tmul_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := K_pow_mul_F ζ ℓ ((ℓ - 1) * (a - i))
          rw [pow_mul (K ζ ℓ)] at h
          rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, ← pow_succ, if_pos (by omega),
            tmul_smul, smul_tmul', show a + 1 - (i + 1) = a - i by omega, Nat.add_sub_cancel]
        · rw [Finset.sum_range_succ _ (a + 1), if_neg (by omega), tmul_zero, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          rw [if_pos hi, mul_assoc, ← pow_succ, show a + 1 - i = a - i + 1 by omega]
  · induction a with
    | zero => exact ⟨fun _ => 1, by simp, by simp [Algebra.TensorProduct.one_def]⟩
    | succ a ih =>
      obtain ⟨u, hu, he⟩ := ih
      refine ⟨fun i => (if i ≤ a then F ζ ℓ * u i else 0) +
        (if 1 ≤ i then K ζ ℓ ^ (ℓ - 1) * u (i - 1) else 0), by simp [hu, pow_succ'], ?_⟩
      rw [pow_succ', Bialgebra.comul_mul, comul_F, he, Finset.mul_sum]
      simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', add_tmul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ _ (a + 1), if_neg (by omega), zero_tmul, add_zero]
        exact Finset.sum_congr rfl fun i hi => by
          rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · rw [Finset.sum_range_succ' _ (a + 1), if_neg (by omega), zero_tmul, add_zero]
        simp

omit [NeZero ℓ] in
/-- `Δ (E ^ c)` by its first legs `E ^ j`, and by its second legs `K ^ (c - j) E ^ j`, with the
complementary leg of the top term. -/
theorem exists_comul_E_pow (c : ℕ) :
    (∃ w : ℕ → SmallSlTwo ζ ℓ, w c = K ζ ℓ ^ c ∧
      Coalgebra.comul (R := k) (E ζ ℓ ^ c) =
        ∑ j ∈ Finset.range (c + 1), (E ζ ℓ ^ j) ⊗ₜ[k] w j) ∧
    ∃ w : ℕ → SmallSlTwo ζ ℓ, w c = 1 ∧
      Coalgebra.comul (R := k) (E ζ ℓ ^ c) =
        ∑ j ∈ Finset.range (c + 1), w j ⊗ₜ[k] (K ζ ℓ ^ (c - j) * E ζ ℓ ^ j) := by
  constructor
  · induction c with
    | zero => exact ⟨fun _ => 1, by simp, by simp [Algebra.TensorProduct.one_def]⟩
    | succ c ih =>
      obtain ⟨w, hw, he⟩ := ih
      refine ⟨fun j => (if 1 ≤ j then w (j - 1) * K ζ ℓ else 0) +
        (if j ≤ c then w j * E ζ ℓ else 0), by simp [hw, pow_succ], ?_⟩
      rw [pow_succ, Bialgebra.comul_mul, he, comul_E, Finset.sum_mul]
      simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ, tmul_add,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ' _ (c + 1), if_neg (by omega), tmul_zero, add_zero]
        simp
      · rw [Finset.sum_range_succ _ (c + 1), if_neg (by omega), tmul_zero, add_zero]
        exact Finset.sum_congr rfl fun j hj => by
          rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  · induction c with
    | zero => exact ⟨fun _ => 1, rfl, by simp [Algebra.TensorProduct.one_def]⟩
    | succ c ih =>
      obtain ⟨w, hw, he⟩ := ih
      choose t ht using exists_E_pow_mul_K ζ ℓ
      refine ⟨fun j => (if j ≤ c then t j • (w j * E ζ ℓ) else 0) +
        (if 1 ≤ j then w (j - 1) else 0), by simp [hw], ?_⟩
      rw [pow_succ, Bialgebra.comul_mul, he, comul_E, Finset.sum_mul]
      simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, add_tmul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ _ (c + 1), if_neg (by omega), zero_tmul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        rw [if_pos hj, mul_assoc, ht, mul_smul_comm, tmul_smul, smul_tmul', ← mul_assoc,
          ← pow_succ, show c - j + 1 = c + 1 - j by omega]
      · rw [Finset.sum_range_succ' _ (c + 1), if_neg (by omega), zero_tmul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_assoc, pow_succ]

/-- The coordinate along `F ^ (ℓ-1) K E ^ (ℓ-1)` is a right integral on the algebra. -/
theorem isRightIntegralOn_pbwCoord : Hopf.IsRightIntegralOn k (pbwCoord ζ ℓ 1) := by
  intro x
  set L : SmallSlTwo ζ ℓ →ₗ[k] SmallSlTwo ζ ℓ :=
    (TensorProduct.lid k (SmallSlTwo ζ ℓ)).toLinearMap ∘ₗ
      (pbwCoord ζ ℓ 1).rTensor (SmallSlTwo ζ ℓ) ∘ₗ Coalgebra.comul with hL
  suffices L = (pbwCoord ζ ℓ 1).smulRight (1 : SmallSlTwo ζ ℓ) by
    simpa [hL] using LinearMap.congr_fun this x
  refine (pbwBasis ζ ℓ).ext fun ⟨a, b, c⟩ => ?_
  obtain ⟨u, hu, hF⟩ := (exists_comul_F_pow ζ ℓ (a : ℕ)).1
  obtain ⟨w, hw, hE⟩ := (exists_comul_E_pow ζ ℓ (c : ℕ)).1
  rw [pbwBasis_apply, LinearMap.smulRight_apply, pbwCoord_monomial]
  simp only [hL, LinearMap.comp_apply, LinearEquiv.coe_coe, Bialgebra.comul_mul, hF, hE,
    Bialgebra.comul_pow, comul_K, Algebra.TensorProduct.tmul_pow, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  have e : ∀ i j : ℕ, pbwCoord ζ ℓ 1 (F ζ ℓ ^ i * (K ζ ℓ ^ (ℓ - 1)) ^ ((a : ℕ) - i) *
      K ζ ℓ ^ b.val * E ζ ℓ ^ j) =
      if i = ℓ - 1 ∧ ((((ℓ - 1) * ((a : ℕ) - i) + b.val : ℕ)) : ZMod ℓ) = 1 ∧ j = ℓ - 1
      then 1 else 0 := fun i j => by
    rw [← pbwCoord_monomial ζ ℓ, pow_add, pow_mul, mul_assoc (F ζ ℓ ^ i)]
  simp only [e]
  have ha := a.isLt
  have hc := c.isLt
  by_cases hac : (a : ℕ) = ℓ - 1 ∧ (c : ℕ) = ℓ - 1
  · rw [Finset.sum_eq_single (c : ℕ) (fun j hj hj' => Finset.sum_eq_zero fun i _ => by
        rw [if_neg (fun e => hj' (by omega)), zero_smul]) (by simp),
      Finset.sum_eq_single (a : ℕ) (fun i hi hi' => by
        rw [if_neg (fun e => hi' (by omega)), zero_smul]) (by simp), hu, hw, Nat.sub_self,
      mul_zero, zero_add, one_mul]
    simp only [hac, true_and, and_true, ZMod.natCast_zmod_val]
    split_ifs with hb
    · rw [← pow_add, ← K_pow_val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, hb,
        show (1 : ZMod ℓ) + ((ℓ - 1 : ℕ) : ZMod ℓ) = 0 by
          rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]; simp,
        ZMod.val_zero, pow_zero]
    · simp
  · rw [if_neg fun e => hac ⟨e.1, e.2.2⟩, zero_smul]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi hj
    rw [if_neg fun e => hac ⟨by omega, by omega⟩, zero_smul]

/-- The coordinate along `F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)` is a left integral on the algebra. -/
theorem isLeftIntegralOn_pbwCoord : Hopf.IsLeftIntegralOn k (pbwCoord ζ ℓ (-1)) := by
  intro x
  set L : SmallSlTwo ζ ℓ →ₗ[k] SmallSlTwo ζ ℓ :=
    (TensorProduct.rid k (SmallSlTwo ζ ℓ)).toLinearMap ∘ₗ
      (pbwCoord ζ ℓ (-1)).lTensor (SmallSlTwo ζ ℓ) ∘ₗ Coalgebra.comul with hL
  suffices L = (pbwCoord ζ ℓ (-1)).smulRight (1 : SmallSlTwo ζ ℓ) by
    simpa [hL] using LinearMap.congr_fun this x
  refine (pbwBasis ζ ℓ).ext fun ⟨a, b, c⟩ => ?_
  obtain ⟨u, hu, hF⟩ := (exists_comul_F_pow ζ ℓ (a : ℕ)).2
  obtain ⟨w, hw, hE⟩ := (exists_comul_E_pow ζ ℓ (c : ℕ)).2
  rw [pbwBasis_apply, LinearMap.smulRight_apply, pbwCoord_monomial]
  simp only [hL, LinearMap.comp_apply, LinearEquiv.coe_coe, Bialgebra.comul_mul, hF, hE,
    Bialgebra.comul_pow, comul_K, Algebra.TensorProduct.tmul_pow, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have e : ∀ i j : ℕ, pbwCoord ζ ℓ (-1) (F ζ ℓ ^ i * K ζ ℓ ^ b.val *
      (K ζ ℓ ^ ((c : ℕ) - j) * E ζ ℓ ^ j)) =
      if i = ℓ - 1 ∧ ((b.val + ((c : ℕ) - j) : ℕ) : ZMod ℓ) = -1 ∧ j = ℓ - 1
      then 1 else 0 := fun i j => by
    rw [← pbwCoord_monomial ζ ℓ, pow_add, ← mul_assoc, mul_assoc (F ζ ℓ ^ i)]
  simp only [e]
  have ha := a.isLt
  have hc := c.isLt
  by_cases hac : (a : ℕ) = ℓ - 1 ∧ (c : ℕ) = ℓ - 1
  · rw [Finset.sum_eq_single (c : ℕ) (fun j hj hj' => Finset.sum_eq_zero fun i _ => by
        rw [if_neg (fun e => hj' (by omega)), zero_smul]) (by simp),
      Finset.sum_eq_single (a : ℕ) (fun i hi hi' => by
        rw [if_neg (fun e => hi' (by omega)), zero_smul]) (by simp), hu, hw, Nat.sub_self,
      add_zero, mul_one]
    simp only [hac, true_and, and_true, ZMod.natCast_zmod_val]
    split_ifs with hb
    · rw [← pow_mul, ← pow_add, ← K_pow_val_natCast, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, hb, Nat.cast_sub NeZero.one_le, ZMod.natCast_self,
        show ((0 : ZMod ℓ) - ((1 : ℕ) : ZMod ℓ)) * (0 - ((1 : ℕ) : ZMod ℓ)) + -1 = 0 by simp,
        ZMod.val_zero, pow_zero]
    · simp
  · rw [if_neg fun e => hac ⟨e.1, e.2.2⟩, zero_smul]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi hj
    rw [if_neg fun e => hac ⟨by omega, by omega⟩, zero_smul]

/-! ### The integral in the algebra -/

/-- The idempotent `π_j = ℓ⁻¹ ∑ ζ ^ (2 i j) K ^ i`. -/
def cartanIdem (j : ℕ) : SmallSlTwo ζ ℓ :=
  (ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, (ζ : k) ^ (2 * i * j) • K ζ ℓ ^ i

omit hodd [NeZero ℓ] in
/-- `K π_j = ζ ^ (-2 j) π_j`. -/
theorem K_mul_cartanIdem (j : ℕ) :
    K ζ ℓ * cartanIdem ζ ℓ j = ((ζ : k) ^ (2 * j))⁻¹ • cartanIdem ζ ℓ j := by
  have hz : (ζ : k) ^ (2 * j) ≠ 0 := pow_ne_zero _ ζ.ne_zero
  set g : ℕ → SmallSlTwo ζ ℓ := fun i => (ζ : k) ^ (2 * i * j) • K ζ ℓ ^ i
  have hg : g ℓ = g 0 := by
    simp only [g, K_pow, mul_zero, zero_mul, pow_zero]
    rw [show 2 * ℓ * j = ℓ * (2 * j) by ring, pow_mul, hζ.out.pow_eq_one, one_pow]
  have hs : ∑ i ∈ Finset.range ℓ, g (i + 1) = ∑ i ∈ Finset.range ℓ, g i := by
    have h1 := Finset.sum_range_succ' g ℓ
    rw [Finset.sum_range_succ, hg] at h1
    exact add_right_cancel h1.symm
  have e : ∀ i, K ζ ℓ * g i = ((ζ : k) ^ (2 * j))⁻¹ • g (i + 1) := fun i => by
    simp only [g, mul_smul_comm, ← pow_succ', smul_smul]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ hz, ← pow_add]
    congr 1
    ring
  rw [cartanIdem, mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun i _ => e i,
    ← Finset.smul_sum, hs, smul_comm]

omit hodd hζ [NeZero ℓ] in
/-- `π_j` commutes with `K`. -/
theorem commute_K_cartanIdem (j : ℕ) : Commute (K ζ ℓ) (cartanIdem ζ ℓ j) :=
  (Commute.sum_right _ _ _ fun i _ => ((Commute.refl _).pow_right i).smul_right _).smul_right _

/-- The two-sided integral `F ^ (ℓ-1) π₁ E ^ (ℓ-1)`. -/
def twoSidedIntegral : SmallSlTwo ζ ℓ :=
  F ζ ℓ ^ (ℓ - 1) * cartanIdem ζ ℓ 1 * E ζ ℓ ^ (ℓ - 1)

/-- It is not zero. -/
theorem twoSidedIntegral_ne_zero : twoSidedIntegral ζ ℓ ≠ 0 := by
  intro h
  have e : pbwCoord ζ ℓ 0 (twoSidedIntegral ζ ℓ) = (ℓ : k)⁻¹ := by
    simp only [twoSidedIntegral, cartanIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, map_smul, map_sum, pbwCoord_monomial, smul_eq_mul]
    rw [Finset.sum_eq_single 0 (fun i hi h0 => ?_) (by simp [NeZero.pos ℓ])]
    · simp
    · rw [if_neg, mul_zero, mul_zero]
      intro h'
      have hi' := h'.2.1
      rw [Finset.mem_range] at hi
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
        ((ZMod.natCast_eq_zero_iff i ℓ).1 hi')) (by omega)
  rw [h, map_zero] at e
  exact inv_ne_zero hζ.out.neZero'.out e.symm

omit [NeZero ℓ] in
/-- `∑_{0 < i < ℓ} (ζ ^ (-2 i) - ζ ^ (2 i)) = 0`. -/
theorem sum_pow_sub_inv_pow :
    ∑ m ∈ Finset.range (ℓ - 1), ((((ζ : k) ^ 2)⁻¹) ^ (m + 1) - ((ζ : k) ^ 2) ^ (m + 1)) = 0 := by
  have hz : (ζ : k) ^ 2 ≠ 0 := pow_ne_zero _ ζ.ne_zero
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [inv_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add,
    show ℓ - 1 - 1 - m + 1 + (m + 1) = ℓ by omega]
  exact (isPrimitiveRoot_sq ζ ℓ).pow_eq_one

omit [NeZero ℓ] in
/-- `E F ^ n = F ^ n E` plus a sum, multiplied on the right by `π₁`. -/
theorem E_mul_F_pow_mul_cartanIdem (n : ℕ) :
    E ζ ℓ * F ζ ℓ ^ (n + 1) * cartanIdem ζ ℓ 1 =
      F ζ ℓ ^ (n + 1) * E ζ ℓ * cartanIdem ζ ℓ 1 +
        (((ζ : k) - (ζ : k)⁻¹)⁻¹ * ∑ m ∈ Finset.range (n + 1),
          ((((ζ : k) ^ 2)⁻¹) ^ (m + 1) - ((ζ : k) ^ 2) ^ (m + 1))) •
          (F ζ ℓ ^ n * cartanIdem ζ ℓ 1) := by
  have hK : K ζ ℓ * cartanIdem ζ ℓ 1 = ((ζ : k) ^ 2)⁻¹ • cartanIdem ζ ℓ 1 := by
    simpa using K_mul_cartanIdem ζ ℓ 1
  have hKi : K ζ ℓ ^ (ℓ - 1) * cartanIdem ζ ℓ 1 = (ζ : k) ^ 2 • cartanIdem ζ ℓ 1 := by
    have e := congrArg (fun x => (ζ : k) ^ 2 • (K ζ ℓ ^ (ℓ - 1) * x)) hK
    simp only [← mul_assoc, K_pow_mul_K, one_mul, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 ζ.ne_zero), one_smul] at e
    exact e.symm
  have hEF : E ζ ℓ * F ζ ℓ = F ζ ℓ * E ζ ℓ +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (K ζ ℓ - K ζ ℓ ^ (ℓ - 1)) := by
    rw [← E_mul_F_sub]; abel
  have hm : ∀ m : ℕ, (K ζ ℓ - K ζ ℓ ^ (ℓ - 1)) * F ζ ℓ ^ m * cartanIdem ζ ℓ 1 =
      ((((ζ : k) ^ 2)⁻¹) ^ (m + 1) - ((ζ : k) ^ 2) ^ (m + 1)) •
        (F ζ ℓ ^ m * cartanIdem ζ ℓ 1) := fun m => by
    rw [sub_mul, sub_mul, QOscillator.mul_pow_of_mul_eq_smul (K_mul_F ζ ℓ) m,
      QOscillator.mul_pow_of_mul_eq_smul (Kinv_mul_F ζ ℓ) m, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc, hK, hKi, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      ← pow_succ, ← pow_succ, sub_smul]
  induction n with
  | zero =>
    have h0 := hm 0
    simp only [pow_zero, mul_one, zero_add, pow_one, one_mul] at h0
    simp only [zero_add, pow_one, pow_zero, one_mul, Finset.sum_range_one]
    rw [hEF, add_mul, smul_mul_assoc, h0, smul_smul]
  | succ n ih =>
    rw [pow_succ' (F ζ ℓ) (n + 1), ← mul_assoc, hEF, add_mul, add_mul, mul_assoc (F ζ ℓ) (E ζ ℓ),
      mul_assoc (F ζ ℓ), ih, smul_mul_assoc, smul_mul_assoc, hm, smul_smul, mul_add,
      mul_smul_comm, ← mul_assoc (F ζ ℓ), ← mul_assoc (F ζ ℓ) (_ ^ n), ← pow_succ', add_assoc,
      ← add_smul, ← mul_add, Finset.sum_range_succ _ (n + 1), mul_assoc (F ζ ℓ) (_ ^ (n + 1))]

omit hζ [NeZero ℓ] in
/-- `E π_j E ^ (ℓ-1) = 0` and `F ^ (ℓ-1) π_j F = 0`. -/
theorem E_mul_cartanIdem_mul (j : ℕ) :
    E ζ ℓ * cartanIdem ζ ℓ j * E ζ ℓ ^ (ℓ - 1) = 0 ∧
      F ζ ℓ ^ (ℓ - 1) * cartanIdem ζ ℓ j * F ζ ℓ = 0 := by
  have hE : ∀ i, E ζ ℓ * K ζ ℓ ^ i = (((ζ : k) ^ 2) ^ i)⁻¹ • (K ζ ℓ ^ i * E ζ ℓ) := fun i => by
    rw [K_pow_mul_E, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ζ.ne_zero)), one_smul]
  have hEℓ : E ζ ℓ * E ζ ℓ ^ (ℓ - 1) = 0 := by
    rw [← pow_succ', Nat.sub_add_cancel (order_pos ℓ), E_pow]
  have hFℓ : F ζ ℓ ^ (ℓ - 1) * F ζ ℓ = 0 := by
    rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), F_pow]
  constructor
  · simp only [cartanIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, hE]
    simp [mul_assoc, hEℓ]
  · simp only [cartanIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp [mul_assoc, K_pow_mul_F, ← mul_assoc (F ζ ℓ ^ (ℓ - 1)) (F ζ ℓ), hFℓ]

omit [NeZero ℓ] in
/-- `π₁ E ^ n F`: the mirror of `E_mul_F_pow_mul_cartanIdem`. -/
theorem cartanIdem_mul_E_pow_mul_F (n : ℕ) :
    cartanIdem ζ ℓ 1 * (E ζ ℓ ^ (n + 1) * F ζ ℓ) =
      cartanIdem ζ ℓ 1 * (F ζ ℓ * E ζ ℓ ^ (n + 1)) +
        (((ζ : k) - (ζ : k)⁻¹)⁻¹ * ∑ m ∈ Finset.range (n + 1),
          ((((ζ : k) ^ 2)⁻¹) ^ (m + 1) - ((ζ : k) ^ 2) ^ (m + 1))) •
          (cartanIdem ζ ℓ 1 * E ζ ℓ ^ n) := by
  have hz : (ζ : k) ^ 2 ≠ 0 := pow_ne_zero _ ζ.ne_zero
  have hK : cartanIdem ζ ℓ 1 * K ζ ℓ = ((ζ : k) ^ 2)⁻¹ • cartanIdem ζ ℓ 1 := by
    rw [← (commute_K_cartanIdem ζ ℓ 1).eq]; simpa using K_mul_cartanIdem ζ ℓ 1
  have hKi : cartanIdem ζ ℓ 1 * K ζ ℓ ^ (ℓ - 1) = (ζ : k) ^ 2 • cartanIdem ζ ℓ 1 := by
    have e := congrArg (fun x => (ζ : k) ^ 2 • (x * K ζ ℓ ^ (ℓ - 1))) hK
    simp only [mul_assoc, K_mul_K_pow, mul_one, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hz, one_smul] at e
    exact e.symm
  have hEF : E ζ ℓ * F ζ ℓ = F ζ ℓ * E ζ ℓ +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (K ζ ℓ - K ζ ℓ ^ (ℓ - 1)) := by
    rw [← E_mul_F_sub]; abel
  have hm : ∀ m : ℕ, cartanIdem ζ ℓ 1 * (E ζ ℓ ^ m * (K ζ ℓ - K ζ ℓ ^ (ℓ - 1))) =
      ((((ζ : k) ^ 2)⁻¹) ^ (m + 1) - ((ζ : k) ^ 2) ^ (m + 1)) •
        (cartanIdem ζ ℓ 1 * E ζ ℓ ^ m) := fun m => by
    have e1 : E ζ ℓ ^ m * K ζ ℓ = (((ζ : k) ^ 2)⁻¹) ^ m • (K ζ ℓ * E ζ ℓ ^ m) := by
      rw [QOscillator.mul_pow_of_mul_eq_smul (K_mul_E ζ ℓ) m, smul_smul, ← mul_pow,
        inv_mul_cancel₀ hz, one_pow, one_smul]
    have e2 : E ζ ℓ ^ m * K ζ ℓ ^ (ℓ - 1) =
        ((ζ : k) ^ 2) ^ m • (K ζ ℓ ^ (ℓ - 1) * E ζ ℓ ^ m) := by
      rw [QOscillator.mul_pow_of_mul_eq_smul (Kinv_mul_E ζ ℓ) m, smul_smul, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, one_smul]
    rw [mul_sub, mul_sub, e1, e2, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, hK,
      hKi, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ← pow_succ, ← pow_succ, sub_smul]
  induction n with
  | zero =>
    have h0 := hm 0
    simp only [pow_zero, mul_one, zero_add, pow_one, one_mul] at h0
    simp only [zero_add, pow_one, pow_zero, mul_one, Finset.sum_range_one]
    rw [hEF, mul_add, mul_smul_comm, h0, smul_smul]
  | succ n ih =>
    rw [pow_succ (E ζ ℓ) (n + 1), mul_assoc, hEF, mul_add, mul_add, ← mul_assoc (E ζ ℓ ^ (n + 1)),
      ← mul_assoc _ _ (E ζ ℓ), ih, mul_smul_comm, mul_smul_comm, hm, smul_smul, add_mul,
      smul_mul_assoc, mul_assoc _ _ (E ζ ℓ), mul_assoc (F ζ ℓ), mul_assoc _ _ (E ζ ℓ), ← pow_succ,
      ← pow_succ, add_assoc, ← add_smul, ← mul_add, Finset.sum_range_succ _ (n + 1)]

omit [NeZero ℓ] in
/-- `F ^ (ℓ-1) π₁ E ^ (ℓ-1)` is a left and a right integral in the algebra. -/
theorem isIntegral_twoSidedIntegral :
    Hopf.IsLeftIntegral k (twoSidedIntegral ζ ℓ) ∧
      Hopf.IsRightIntegral k (twoSidedIntegral ζ ℓ) := by
  obtain ⟨hEπ, hπF⟩ := E_mul_cartanIdem_mul ζ ℓ 1
  have hz : (ζ : k) ^ 2 ≠ 0 := pow_ne_zero _ ζ.ne_zero
  have hℓ : (((ζ : k) ^ 2)⁻¹) ^ (ℓ - 1) * ((ζ : k) ^ 2)⁻¹ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), inv_pow,
      (isPrimitiveRoot_sq ζ ℓ).pow_eq_one, inv_one]
  have hπK : cartanIdem ζ ℓ 1 * K ζ ℓ = ((ζ : k) ^ 2)⁻¹ • cartanIdem ζ ℓ 1 := by
    rw [← (commute_K_cartanIdem ζ ℓ 1).eq]; simpa using K_mul_cartanIdem ζ ℓ 1
  have gen : ∀ i : Fin 3,
      ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i * twoSidedIntegral ζ ℓ =
        Coalgebra.counit (R := k) (![E ζ ℓ, F ζ ℓ, K ζ ℓ] i) • twoSidedIntegral ζ ℓ ∧
      twoSidedIntegral ζ ℓ * ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i =
        Coalgebra.counit (R := k) (![E ζ ℓ, F ζ ℓ, K ζ ℓ] i) • twoSidedIntegral ζ ℓ := by
    have hsplit : ℓ - 1 = 0 ∨ ∃ n, ℓ - 1 = n + 1 := by
      rcases Nat.eq_zero_or_pos (ℓ - 1) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ℓ - 2, by omega⟩
    have hEℓ : E ζ ℓ ^ (ℓ - 1) * E ζ ℓ = 0 := by
      rw [← pow_succ, Nat.sub_add_cancel (order_pos ℓ), E_pow]
    have hFℓ : F ζ ℓ * F ζ ℓ ^ (ℓ - 1) = 0 := by
      rw [← pow_succ', Nat.sub_add_cancel (order_pos ℓ), F_pow]
    intro i
    fin_cases i
    · refine ⟨?_, ?_⟩ <;> simp only [Fin.zero_eta, Matrix.cons_val_zero, counit_E, zero_smul]
      · rcases hsplit with h | ⟨n, hn⟩
        · have : E ζ ℓ = 0 := by
            simpa [show ℓ = 1 by have := order_pos ℓ; omega] using E_pow ζ ℓ
          simp [this]
        · rw [twoSidedIntegral, hn, ← mul_assoc, ← mul_assoc, E_mul_F_pow_mul_cartanIdem,
            add_mul, ← hn, sum_pow_sub_inv_pow, mul_zero, zero_smul, zero_mul, add_zero,
            mul_assoc (F ζ ℓ ^ (ℓ - 1)) (E ζ ℓ), mul_assoc (F ζ ℓ ^ (ℓ - 1)), hEπ, mul_zero]
      · rw [twoSidedIntegral, mul_assoc, hEℓ, mul_zero]
    · refine ⟨?_, ?_⟩ <;>
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, counit_F, zero_smul]
      · rw [twoSidedIntegral, ← mul_assoc, ← mul_assoc, hFℓ, zero_mul, zero_mul]
      · rcases hsplit with h | ⟨n, hn⟩
        · have : F ζ ℓ = 0 := by
            simpa [show ℓ = 1 by have := order_pos ℓ; omega] using F_pow ζ ℓ
          simp [this]
        · rw [twoSidedIntegral, hn, mul_assoc, mul_assoc, cartanIdem_mul_E_pow_mul_F,
            mul_add, ← hn, sum_pow_sub_inv_pow, mul_zero, zero_smul, mul_zero, add_zero,
            ← mul_assoc, ← mul_assoc, hπF, zero_mul]
    · refine ⟨?_, ?_⟩ <;> simp only [Fin.reduceFinMk, Matrix.cons_val, counit_K, one_smul]
      · rw [twoSidedIntegral, ← mul_assoc, ← mul_assoc,
          QOscillator.mul_pow_of_mul_eq_smul (K_mul_F ζ ℓ), smul_mul_assoc, mul_assoc,
          (commute_K_cartanIdem ζ ℓ 1).eq, hπK, mul_smul_comm, smul_smul, smul_mul_assoc, hℓ,
          one_smul]
      · rw [twoSidedIntegral, mul_assoc,
          show E ζ ℓ ^ (ℓ - 1) * K ζ ℓ =
            (((ζ : k) ^ 2)⁻¹) ^ (ℓ - 1) • (K ζ ℓ * E ζ ℓ ^ (ℓ - 1)) by
            rw [QOscillator.mul_pow_of_mul_eq_smul (K_mul_E ζ ℓ), smul_smul, ← mul_pow,
              inv_mul_cancel₀ hz, one_pow, one_smul],
          mul_smul_comm, ← mul_assoc, mul_assoc _ _ (K ζ ℓ), hπK, mul_smul_comm, smul_mul_assoc,
          smul_smul, hℓ, one_smul]
  constructor <;> intro x <;>
    obtain ⟨y, rfl⟩ : ∃ y, mk ζ ℓ y = x := RingQuot.mkAlgHom_surjective k (rel ζ ℓ) x
  · induction y using FreeAlgebra.induction with
    | grade0 r => simp [Algebra.smul_def]
    | grade1 i =>
      rw [show mk ζ ℓ (FreeAlgebra.ι k i) = ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i by fin_cases i <;> rfl]
      exact (gen i).1
    | mul a b ha hb =>
      rw [map_mul, mul_assoc, hb, mul_smul_comm, ha, smul_smul, Bialgebra.counit_mul, mul_comm]
    | add a b ha hb => rw [map_add, add_mul, ha, hb, map_add, add_smul]
  · induction y using FreeAlgebra.induction with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 i =>
      rw [show mk ζ ℓ (FreeAlgebra.ι k i) = ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i by fin_cases i <;> rfl]
      exact (gen i).2
    | mul a b ha hb =>
      rw [map_mul, ← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, Bialgebra.counit_mul]
    | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, add_smul]

/-- `u_ζ(sl₂)` is unimodular. -/
theorem isUnimodular : Hopf.IsUnimodular k (SmallSlTwo ζ ℓ) := by
  have := module_finite ζ ℓ
  exact Hopf.isUnimodular_iff_exists.mpr
    ⟨twoSidedIntegral ζ ℓ, twoSidedIntegral_ne_zero ζ ℓ, isIntegral_twoSidedIntegral ζ ℓ⟩

end SmallSlTwo

end QuantumGroup

end
