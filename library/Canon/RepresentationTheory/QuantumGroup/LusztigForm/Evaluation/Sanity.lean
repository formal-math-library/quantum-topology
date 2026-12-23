import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Evaluation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the evaluation of rational functions

`1 / (v - b)` is regular at `a` exactly for `a ≠ b`, so neither all rational functions nor only
the polynomials are; values at polynomials and at `1 / (v - 1)`; evaluation is the only algebra map
sending `v` to `a`; the ring is the localisation of `k[v]` at `v - a` and, for `a ≠ 0`, contains
the Laurent polynomials, on which evaluation is the substitution `k[v, v⁻¹] → k` of `a` for `v`, of
which it is therefore the only extension to that ring. At `a ≠ 0` the ring is the localisation of
the Laurent polynomials at the kernel of that substitution, so specialising a module at `a` over
either ring gives the same space; over an algebraically closed field the Laurent polynomials are
the functions regular at every `a ≠ 0`. The units are the functions with non-zero value, the
others the multiples of `v - a`, so for `a = 1` this is Kolb's local ring with residue field `k`.
-/

noncomputable section

namespace QuantumGroup.LusztigEvaluationSanity

variable (k : Type) [Field k]

/-- The variable is regular everywhere. -/
theorem X_mem_regularAt (a : k) : (RatFunc.X : RatFunc k) ∈ regularAt k a := by
  change Polynomial.eval₂ _ _ (RatFunc.denom RatFunc.X) ≠ 0
  simp only [RatFunc.denom_X, Polynomial.eval₂_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Evaluation at `a` sends the variable to `a`. -/
theorem evalAt_X (a : k) : evalAt k a ⟨RatFunc.X, X_mem_regularAt k a⟩ = a :=
  RatFunc.eval_X _ _

/-- Evaluation at `3` of `v ^ 2 + 1` is `10`. -/
theorem evalAt_three :
    evalAt ℚ 3 (⟨RatFunc.X, X_mem_regularAt ℚ 3⟩ ^ 2 + 1) = 10 := by
  rw [map_add, map_pow, evalAt_X, map_one]
  norm_num

/-- `1 / (v - b)` is regular at `a` exactly when `a` is not `b`. -/
theorem inv_X_sub_C_mem_regularAt_iff (a b : k) :
    (RatFunc.X - RatFunc.C b)⁻¹ ∈ regularAt k a ↔ a ≠ b := by
  have h : (RatFunc.X - RatFunc.C b : RatFunc k) =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C b) := by simp
  change Polynomial.eval₂ _ _ (RatFunc.denom _) ≠ 0 ↔ _
  rw [h, ← one_div, ← map_one (algebraMap (Polynomial k) (RatFunc k)),
    RatFunc.denom_div _ (Polynomial.X_sub_C_ne_zero b)]
  simp [sub_eq_zero]

/-- Evaluation at `3` of `1 / (v - 1)` is `1 / 2`. -/
theorem evalAt_inv_three :
    evalAt ℚ 3 ⟨(RatFunc.X - RatFunc.C 1)⁻¹,
      (inv_X_sub_C_mem_regularAt_iff ℚ 3 1).2 (by norm_num)⟩ = 1 / 2 := by
  have h₁ : (⟨RatFunc.X, X_mem_regularAt ℚ 3⟩ - 1 : regularAt ℚ (3 : ℚ)) *
      ⟨(RatFunc.X - RatFunc.C 1)⁻¹, (inv_X_sub_C_mem_regularAt_iff ℚ 3 1).2 (by norm_num)⟩ = 1 := by
    refine Subtype.ext ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, map_one]
    refine mul_inv_cancel₀ fun h => ?_
    have h' := congrArg RatFunc.num (sub_eq_zero.1 h)
    simp at h'
    exact Polynomial.X_ne_C 1 (h'.trans Polynomial.C_1.symm)
  have h₂ := congrArg (evalAt ℚ 3) h₁
  rw [map_mul, map_sub, evalAt_X, map_one] at h₂
  linarith

/-- The functions regular at a point are not all rational functions. -/
theorem exists_notMem_regularAt (a : k) : ∃ f : RatFunc k, f ∉ regularAt k a :=
  ⟨_, fun h => (inv_X_sub_C_mem_regularAt_iff k a a).1 h rfl⟩

/-- The inverse of `v` is not regular at `0`. -/
theorem inv_X_notMem_regularAt_zero : (RatFunc.X : RatFunc k)⁻¹ ∉ regularAt k 0 := by
  have h := inv_X_sub_C_mem_regularAt_iff k 0 0
  simpa using h

/-- Evaluation at `a` sends a polynomial to its value at `a`. -/
theorem evalAt_polynomial (a : k) (p : Polynomial k) (h : algebraMap (Polynomial k) (RatFunc k) p ∈ regularAt k a) :
    evalAt k a ⟨_, h⟩ = p.eval a := by
  change RatFunc.eval (RingHom.id k) a (algebraMap _ _ p) = _
  simp [RatFunc.eval]

/-- The ring is the localisation of `k[v]` at `v - a`: the quotients `p / r` with `r a ≠ 0`. -/
theorem mem_regularAt_iff (a : k) (f : RatFunc k) :
    f ∈ regularAt k a ↔ ∃ p r : Polynomial k, r.eval a ≠ 0 ∧
      f = algebraMap _ (RatFunc k) p / algebraMap _ (RatFunc k) r := by
  refine ⟨fun (h : Polynomial.eval₂ (RingHom.id k) a f.denom ≠ 0) =>
    ⟨f.num, f.denom, by simpa using h, (RatFunc.num_div_denom f).symm⟩, ?_⟩
  rintro ⟨p, r, hr, rfl⟩ h
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd p r) h
  exact hr (by simpa using this)

/-- For `a ≠ 0` every power of `v` is regular at `a`, with value that power of `a`. -/
theorem evalAt_zpow {a : k} (ha : a ≠ 0) (n : ℤ) :
    ∃ h : (RatFunc.X : RatFunc k) ^ n ∈ regularAt k a, evalAt k a ⟨_, h⟩ = a ^ n := by
  have hi : (RatFunc.X : RatFunc k)⁻¹ ∈ regularAt k a := by
    simpa using (inv_X_sub_C_mem_regularAt_iff k a 0).2 ha
  have hv : evalAt k a ⟨_, hi⟩ = a⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h := congrArg (evalAt k a) (show (⟨_, hi⟩ : regularAt k a) *
      ⟨RatFunc.X, X_mem_regularAt k a⟩ = 1 from Subtype.ext (inv_mul_cancel₀ RatFunc.X_ne_zero))
    rwa [map_mul, evalAt_X, map_one] at h
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, zpow_natCast]
    refine ⟨pow_mem (X_mem_regularAt k a) m, ?_⟩
    exact (map_pow (evalAt k a) ⟨RatFunc.X, X_mem_regularAt k a⟩ m).trans (by rw [evalAt_X])
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    refine ⟨pow_mem hi m, ?_⟩
    exact (map_pow (evalAt k a) ⟨_, hi⟩ m).trans (by rw [hv])

/-- Evaluation at `a` is the only algebra map on the ring that sends `v` to `a`. -/
theorem eq_evalAt_of_apply_X (a : k) (f : regularAt k a →ₐ[k] k)
    (hf : f ⟨RatFunc.X, X_mem_regularAt k a⟩ = a) : f = evalAt k a := by
  let P : Polynomial k →ₐ[k] regularAt k a := Polynomial.aeval ⟨RatFunc.X, X_mem_regularAt k a⟩
  have hP : ∀ p, ((P p : regularAt k a) : RatFunc k) = algebraMap (Polynomial k) (RatFunc k) p :=
    fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [P, map_add] at hp hq ⊢
      | monomial n c => simp [P, ← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_eq_C]
  have hpoly : ∀ g : regularAt k a →ₐ[k] k, g ⟨RatFunc.X, X_mem_regularAt k a⟩ = a →
      ∀ p, g (P p) = p.eval a := fun g hg p => by
    rw [← Polynomial.aeval_algHom_apply, hg, Polynomial.coe_aeval_eq_eval]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, r, hr, hx⟩ := (mem_regularAt_iff k a _).1 x.2
  have hmul : x * P r = P p := Subtype.ext (by
    rw [Subalgebra.coe_mul, hP, hP, hx, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2
      fun h0 => hr (by simp [h0]))
  refine mul_right_cancel₀ hr ?_
  calc f x * r.eval a = f (x * P r) := by rw [map_mul, hpoly f hf]
    _ = evalAt k a x * r.eval a := by
      rw [hmul, hpoly f hf, ← hpoly _ (evalAt_X k a), ← hmul, map_mul, hpoly _ (evalAt_X k a)]

/-- The source's map: for a unit `a` every Laurent polynomial is regular at `a`, and evaluation
restricts on `k[v, v⁻¹]` to the ring map that substitutes `a` for `v`. -/
theorem evalAt_laurent (a : kˣ) (L : LaurentPolynomial k) :
    ∃ h : LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L ∈
        regularAt k (a : k),
      evalAt k (a : k) ⟨_, h⟩ = LaurentPolynomial.eval₂ (RingHom.id k) a L := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hp, ep⟩ := hp
    obtain ⟨hq, eq⟩ := hq
    refine ⟨by simpa using add_mem hp hq, ?_⟩
    refine Eq.trans ?_ ((congrArg₂ (· + ·) ep eq).trans (map_add _ p q).symm)
    exact Eq.trans (congrArg (evalAt k (a : k)) (Subtype.ext (map_add _ p q)))
      (map_add (evalAt k (a : k)) ⟨_, hp⟩ ⟨_, hq⟩)
  | C_mul_T n c =>
    obtain ⟨hn, en⟩ := evalAt_zpow k a.ne_zero n
    have he : LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LaurentPolynomial.C c * LaurentPolynomial.T n) = c • (RatFunc.X : RatFunc k) ^ n := by
      simp [Algebra.smul_def, RatFunc.algebraMap_eq_C]
    refine ⟨he ▸ (regularAt k (a : k)).smul_mem hn c, ?_⟩
    refine Eq.trans (congrArg (evalAt k (a : k)) (Subtype.ext he :
      _ = c • (⟨_, hn⟩ : regularAt k (a : k)))) ?_
    rw [map_smul, en, smul_eq_mul]
    simp

/-- The inclusion of the Laurent polynomials `k[v, v⁻¹]` in `k(v)`. -/
def laurentToRat : LaurentPolynomial k →+* RatFunc k :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- On polynomials the inclusion is the usual one. -/
theorem laurentToRat_toLaurent (p : Polynomial k) :
    laurentToRat k (Polynomial.toLaurent p) = algebraMap (Polynomial k) (RatFunc k) p := by
  rw [laurentToRat, LaurentPolynomial.eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- The inclusion of the Laurent polynomials in `k(v)` is injective. -/
theorem laurentToRat_injective : Function.Injective (laurentToRat k) := by
  refine (injective_iff_map_eq_zero _).2 fun L hL => ?_
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow L
  have h0 : Polynomial.toLaurent p = 0 := by
    rw [(IsFractionRing.injective (Polynomial k) (RatFunc k) (a₁ := p) (a₂ := 0)
      (by rw [← laurentToRat_toLaurent, hp, map_mul, hL, zero_mul, map_zero])), map_zero]
  exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.1 (hp.symm.trans h0)

/-- For `a ≠ 0` the ring is the localisation of the Laurent polynomials at the kernel of the
substitution of `a` for `v`: the quotients `L / M` with `M` not killed by it. -/
theorem mem_regularAt_iff_laurent (a : kˣ) (f : RatFunc k) :
    f ∈ regularAt k (a : k) ↔ ∃ L M : LaurentPolynomial k,
      LaurentPolynomial.eval₂ (RingHom.id k) a M ≠ 0 ∧
        f = laurentToRat k L / laurentToRat k M := by
  constructor
  · intro hf
    obtain ⟨p, r, hr, rfl⟩ := (mem_regularAt_iff k _ f).1 hf
    refine ⟨Polynomial.toLaurent p, Polynomial.toLaurent r, ?_, ?_⟩
    · rwa [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id]
    · rw [laurentToRat_toLaurent, laurentToRat_toLaurent]
  · rintro ⟨L, M, hM, rfl⟩
    obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow L
    obtain ⟨n, r, hr⟩ := LaurentPolynomial.exists_T_pow M
    have hT : ∀ j : ℕ, laurentToRat k (LaurentPolynomial.T (j : ℤ)) =
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ j) := fun j => by
      rw [← Polynomial.toLaurent_X_pow, laurentToRat_toLaurent]
    have hne : ∀ j : ℕ, algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ j) ≠ 0 :=
      fun j => by rw [map_pow, RatFunc.algebraMap_X]; exact pow_ne_zero j RatFunc.X_ne_zero
    refine (mem_regularAt_iff k _ _).2
      ⟨p * Polynomial.X ^ n, r * Polynomial.X ^ m, ?_, ?_⟩
    · have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) a) hr
      rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id, map_mul,
        LaurentPolynomial.eval₂_T] at h
      rw [Polynomial.eval_mul, h]
      exact mul_ne_zero (mul_ne_zero hM (Units.ne_zero _)) (by simp)
    · have hL := congrArg (laurentToRat k) hp
      have hR := congrArg (laurentToRat k) hr
      rw [laurentToRat_toLaurent, map_mul, hT] at hL hR
      rw [map_mul, map_mul, hL, hR, mul_assoc, mul_assoc,
        mul_comm (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ n)),
        mul_div_mul_right _ _ (mul_ne_zero (hne m) (hne n))]

/-- Over an algebraically closed field the Laurent polynomials are the rational functions regular
at every point other than `0`. -/
theorem mem_range_laurentToRat_iff [IsAlgClosed k] (f : RatFunc k) :
    f ∈ (laurentToRat k).range ↔ ∀ a : k, a ≠ 0 → f ∈ regularAt k a := by
  constructor
  · rintro ⟨L, rfl⟩ a ha
    exact (evalAt_laurent k (Units.mk0 a ha) L).1
  · intro h
    have hroots : f.denom.roots = Multiset.replicate f.denom.roots.card 0 := by
      refine Multiset.eq_replicate_card.2 fun b hb => by_contra fun hb0 => ?_
      refine (h b hb0 : Polynomial.eval₂ (RingHom.id k) b f.denom ≠ 0) ?_
      simpa using (Polynomial.mem_roots'.1 hb).2
    have hd : f.denom = Polynomial.X ^ f.denom.roots.card := by
      conv_lhs => rw [Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits f.denom)
        (RatFunc.monic_denom f)]
      rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero,
        Multiset.card_replicate]
    refine ⟨Polynomial.toLaurent f.num * LaurentPolynomial.T (-(f.denom.roots.card : ℤ)), ?_⟩
    conv_rhs => rw [← RatFunc.num_div_denom f, hd]
    rw [map_mul, laurentToRat_toLaurent, div_eq_mul_inv, map_pow, RatFunc.algebraMap_X,
      laurentToRat, LaurentPolynomial.eval₂_T]
    simp [zpow_neg, zpow_natCast]

/-- The units of the ring are the functions whose value at `a` is not `0`, so it is local. -/
theorem isUnit_iff_evalAt_ne_zero (a : k) (x : regularAt k a) :
    IsUnit x ↔ evalAt k a x ≠ 0 := by
  refine ⟨fun h => (h.map (evalAt k a)).ne_zero, fun h => ?_⟩
  obtain ⟨p, r, hr, hx⟩ := (mem_regularAt_iff k a _).1 x.2
  have hr0 : algebraMap (Polynomial k) (RatFunc k) r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2
      fun h0 => hr (by simp [h0])
  have hp : p.eval a ≠ 0 := fun hp0 => by
    have hmem : ∀ q : Polynomial k, algebraMap _ (RatFunc k) q ∈ regularAt k a := fun q =>
      (mem_regularAt_iff k a _).2 ⟨q, 1, by simp, by simp⟩
    have hmul : x * ⟨_, hmem r⟩ = ⟨_, hmem p⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul, hx, div_mul_cancel₀ _ hr0])
    have := congrArg (evalAt k a) hmul
    rw [map_mul, evalAt_polynomial, evalAt_polynomial, hp0] at this
    exact mul_ne_zero h hr this
  have hp0 : algebraMap (Polynomial k) (RatFunc k) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2
      fun h0 => hp (by simp [h0])
  refine IsUnit.of_mul_eq_one ⟨_, (mem_regularAt_iff k a _).2 ⟨r, p, hp, rfl⟩⟩ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, hx, Subalgebra.coe_one]
  field_simp

/-- The functions with value `0` at `a` are the multiples of `v - a`, so the residue field is
`k`. -/
theorem evalAt_eq_zero_iff (a : k) (x : regularAt k a) :
    evalAt k a x = 0 ↔ ∃ y : regularAt k a,
      (x : RatFunc k) = (RatFunc.X - RatFunc.C a) * (y : RatFunc k) := by
  constructor
  · intro h
    obtain ⟨p, r, hr, hx⟩ := (mem_regularAt_iff k a _).1 x.2
    have hr0 : algebraMap (Polynomial k) (RatFunc k) r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2
        fun h0 => hr (by simp [h0])
    have hmem : ∀ q : Polynomial k, algebraMap _ (RatFunc k) q ∈ regularAt k a := fun q =>
      (mem_regularAt_iff k a _).2 ⟨q, 1, by simp, by simp⟩
    have hmul : x * ⟨_, hmem r⟩ = ⟨_, hmem p⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul, hx, div_mul_cancel₀ _ hr0])
    have hp := congrArg (evalAt k a) hmul
    rw [map_mul, h, zero_mul, evalAt_polynomial] at hp
    obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hp.symm
    refine ⟨⟨_, (mem_regularAt_iff k a _).2 ⟨s, r, hr, rfl⟩⟩, ?_⟩
    rw [hx, map_mul, mul_div_assoc]
    simp
  · rintro ⟨y, hy⟩
    rw [show x = (⟨RatFunc.X, X_mem_regularAt k a⟩ - algebraMap k _ a) * y from
      Subtype.ext (by simpa [RatFunc.algebraMap_eq_C] using hy), map_mul, map_sub, evalAt_X]
    simp

open scoped TensorProduct in
/-- The entry's specialisation: for `a ≠ 0` a module over the Laurent polynomials tensored with
`k` along the substitution of `a` for `v` is the same as its extension to the ring regular at `a`
tensored with `k` along evaluation at `a`. -/
theorem nonempty_tensor_evalAt_equiv (a : kˣ) [Algebra (LaurentPolynomial k) (regularAt k (a : k))]
    [Algebra (regularAt k (a : k)) k] [Algebra (LaurentPolynomial k) k]
    (h₁ : ∀ L, (algebraMap (LaurentPolynomial k) (regularAt k (a : k)) L : RatFunc k) =
      laurentToRat k L)
    (h₂ : ∀ x, algebraMap (regularAt k (a : k)) k x = evalAt k (a : k) x)
    (h₃ : ∀ L, algebraMap (LaurentPolynomial k) k L = LaurentPolynomial.eval₂ (RingHom.id k) a L)
    (M : Type) [AddCommGroup M] [Module (LaurentPolynomial k) M] :
    Nonempty (k ⊗[regularAt k (a : k)] (regularAt k (a : k) ⊗[LaurentPolynomial k] M) ≃ₗ[k]
      k ⊗[LaurentPolynomial k] M) := by
  have : IsScalarTower (LaurentPolynomial k) (regularAt k (a : k)) k :=
    IsScalarTower.of_algebraMap_eq fun L => by
      obtain ⟨hm, he⟩ := evalAt_laurent k a L
      rw [h₂, h₃, ← he]
      exact congrArg (evalAt k (a : k)) (Subtype.ext (h₁ L).symm)
  exact ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange _ (regularAt k (a : k)) k k M⟩

end QuantumGroup.LusztigEvaluationSanity

end
