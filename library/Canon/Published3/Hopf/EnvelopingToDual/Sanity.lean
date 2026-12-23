/-
Tests for the distributions on an affine group and the map from the enveloping algebra to them.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Enveloping
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.Lie.TensorPower
import Canon.Published3.Hopf.EnvelopingToDual
import Canon.Published3.Hopf.InvariantDerivation
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the map from the enveloping algebra to the distributions

* A value at a point of the group is a distribution for the unit alone.  On an infinitesimal group
  every linear form is a distribution.
* The map is the inclusion on the Lie algebra, and products are computed with left-invariant
  derivations.
* On the multiplicative group the powers of the standard tangent vector have the values `n ^ m` at
  `T ^ n`, so in positive characteristic the map is not injective.
* In characteristic `p` a distribution on the additive group that is not zero at `X ^ p` is not in
  the image of the map.
-/

namespace Published3.EnvelopingToDualSanity

open Coalgebra TensorProduct HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- **The points**: the value at a point of the group is a distribution only for the unit, if there
are no nilpotent scalars. -/
theorem toConv_mem_distributionAlgebra_iff [IsReduced k] (g : H →ₐ[k] k) :
    (WithConv.toConv g.toLinearMap : Hopf.Dual k H) ∈ distributionAlgebra k H ↔
      g = Bialgebra.counitAlgHom k H := by
  refine ⟨fun ⟨n, h⟩ => AlgHom.ext fun a => ?_, fun h => ?_⟩
  · have h1 : a - algebraMap k H (counit a) ∈ RingHom.ker (Bialgebra.counitAlgHom k H) := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
      exact sub_self _
    have h2 : g (a - algebraMap k H (counit a)) ^ n = 0 :=
      (map_pow g _ n).symm.trans (h _ (Ideal.pow_mem_pow h1 n))
    have h3 := eq_zero_of_pow_eq_zero h2
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h3
  · rw [h]
    exact one_mem (distributionAlgebra k H)

/-- **Infinitesimal groups**: if a power of the ideal of the unit is zero, then all linear forms are
distributions. -/
theorem distributionAlgebra_eq_top {n : ℕ}
    (h : RingHom.ker (Bialgebra.counitAlgHom k H) ^ n = ⊥) : distributionAlgebra k H = ⊤ :=
  eq_top_iff.2 fun f _ => ⟨n, fun a ha => by
    rw [h, Ideal.mem_bot] at ha
    rw [ha, map_zero]⟩

/-- The map on the Lie algebra. -/
theorem envelopingToDual_ι (ξ : PointDerivation k H) (a : H) :
    (envelopingToDual k H (UniversalEnvelopingAlgebra.ι k ξ)).1 a =
      PointDerivation.toForm k H ξ a := by
  rw [envelopingToDual, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The unit goes to the value at the unit of the group. -/
theorem envelopingToDual_one (a : H) : (envelopingToDual k H 1).1 a = counit (R := k) a := by
  rw [map_one]
  rfl

/-- The map is the one that the library has for iterated derivatives at the unit. -/
theorem envelopingToDual_apply_eq (u : UniversalEnvelopingAlgebra k (PointDerivation k H)) (a : H) :
    (envelopingToDual k H u).1 a = (distribution k H u).ofConv a := by
  have h : (distributionAlgebra k H).val.comp (envelopingToDual k H) = distribution k H :=
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun ξ => by
      refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
      exact (envelopingToDual_ι ξ a).trans (congrArg (fun f => f.ofConv a) (distribution_ι ξ).symm))
  exact congrArg (fun f => f.ofConv a) (DFunLike.congr_fun h u)

/-- A product with a tangent vector on the right is computed with its left-invariant derivation. -/
theorem envelopingToDual_mul_ι (u : UniversalEnvelopingAlgebra k (PointDerivation k H))
    (ξ : PointDerivation k H) (a : H) :
    (envelopingToDual k H (u * UniversalEnvelopingAlgebra.ι k ξ)).1 a =
      (envelopingToDual k H u).1 (invariantDerivation k H ξ a) := by
  rw [map_mul, envelopingToDual, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact (apply_formTranslateLinear _ (WithConv.toConv (PointDerivation.toForm k H ξ)) a).symm

open LaurentPolynomial in
/-- **The multiplicative group**: at the character `T ^ n` the `m`-th power of the standard tangent
vector has the value `n ^ m`. -/
theorem exists_apply_T (k : Type*) [CommRing k] : ∃ ξ : PointDerivation k k[T;T⁻¹],
    ∀ (m : ℕ) (n : ℤ),
      (envelopingToDual k _ (UniversalEnvelopingAlgebra.ι k ξ ^ m)).1 (T n) = n ^ m := by
  let φ : k[T;T⁻¹] →ₗ[k] k :=
    Finsupp.linearCombination k (fun n : ℤ => (n : k)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hφ : ∀ n : ℤ, φ (T n) = n := fun n =>
    (Finsupp.linearCombination_single k (1 : k) n).trans (one_smul k _)
  have hC : ∀ (c : k) (n : ℤ), C c * T n = c • (T n : k[T;T⁻¹]) := fun c n =>
    (smul_eq_C_mul c _).symm
  have hmul : ∀ a b, φ (a * b) = counit a * φ b + φ a * counit b := by
    intro a b
    induction a using LaurentPolynomial.induction_on' with
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]; ring
    | C_mul_T n c =>
      induction b using LaurentPolynomial.induction_on' with
      | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add]; ring
      | C_mul_T m d =>
        rw [hC, hC, smul_mul_smul_comm, ← T_add, map_smul, map_smul, map_smul, map_smul, map_smul,
          hφ, hφ, hφ, counit_T, counit_T, Int.cast_add]
        simp only [smul_eq_mul]
        ring
  refine ⟨PointDerivation.mk φ hmul, fun m n => ?_⟩
  induction m with
  | zero => rw [pow_zero, envelopingToDual_one, counit_T, pow_zero]
  | succ m ih =>
    have h : invariantDerivation k k[T;T⁻¹] (PointDerivation.mk φ hmul) (T n) = (n : k) • T n := by
      change TensorProduct.rid k _ (LinearMap.lTensor _ _ (comul (T n))) = _
      rw [comul_T, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      exact congrArg (· • T n) (hφ n)
    rw [pow_succ, envelopingToDual_mul_ι, h, map_smul, ih, smul_eq_mul, pow_succ']

open LaurentPolynomial in
/-- **The map is not injective in characteristic `p`**: on the multiplicative group a tangent vector
that is not zero and its `p`-th power in the enveloping algebra go to the same form. -/
theorem exists_pow_char (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ ξ : PointDerivation k k[T;T⁻¹], ξ ≠ 0 ∧
      envelopingToDual k _ (UniversalEnvelopingAlgebra.ι k ξ ^ p) =
        envelopingToDual k _ (UniversalEnvelopingAlgebra.ι k ξ) := by
  obtain ⟨ξ, h⟩ := exists_apply_T k
  refine ⟨ξ, ?_, ?_⟩
  · rintro rfl
    have h1 := h 1 1
    rw [pow_one, envelopingToDual_ι, map_zero] at h1
    simp at h1
  · refine Subtype.ext (DFunLike.ext _ _ fun a => ?_)
    induction a using LaurentPolynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | C_mul_T n c =>
      have h1 := h 1 n
      rw [pow_one, pow_one] at h1
      rw [← smul_eq_C_mul, map_smul, map_smul, h, h1]
      exact congrArg (c • ·) (map_intCast (frobenius k p) n)

/-- In characteristic `p` the images of the enveloping algebra vanish at the `p`-th powers of
functions that are zero at the unit. -/
theorem envelopingToDual_pow_char (p : ℕ) [Fact p.Prime] [CharP H p]
    (u : UniversalEnvelopingAlgebra k (PointDerivation k H)) {a : H} (ha : counit (R := k) a = 0) :
    (envelopingToDual k H u).1 (a ^ p) = 0 := by
  let S : Subalgebra k (distributionAlgebra k H) :=
    { carrier := {f | ∃ c : k, ∀ g : distributionAlgebra k H, (g * f).1 (a ^ p) = c * g.1 (a ^ p)}
      mul_mem' := fun {f f'} ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c' * c, fun g => by
        rw [← mul_assoc, hc', hc, mul_assoc]⟩
      add_mem' := fun {f f'} ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', fun g => by
        rw [mul_add, add_mul, ← hc, ← hc']
        rfl⟩
      algebraMap_mem' := fun c => ⟨c, fun g => by
        rw [← Algebra.commutes, ← Algebra.smul_def]
        rfl⟩ }
  have h : envelopingToDual k H u ∈ S := by
    refine UniversalEnvelopingAlgebra.algHom_mem_of_forall_ι (envelopingToDual k H) S
      (fun ξ => ⟨0, fun g => ?_⟩) u
    have h1 : invariantDerivation k H ξ (a ^ p) = 0 := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul H, CharP.cast_eq_zero, zero_smul]
    have h2 := apply_formTranslateLinear g.1 (WithConv.toConv (PointDerivation.toForm k H ξ))
      (a ^ p)
    rw [zero_mul, envelopingToDual, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact h2.symm.trans ((congrArg g.1 h1).trans (map_zero g.1))
  obtain ⟨c, hc⟩ := h
  have h1 := hc 1
  rw [one_mul] at h1
  rw [h1]
  change c * counit (R := k) (a ^ p) = 0
  rw [Bialgebra.counit_pow, ha, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]

section AdditiveGroup

open Polynomial

attribute [local instance] HopfPoint.AdditiveGroup.hopfAlgebra

/-- The coefficient of `X ^ n` is a distribution on the additive group. -/
theorem lcoeff_mem_distributionAlgebra (k : Type) [CommRing k] (n : ℕ) :
    (WithConv.toConv (lcoeff k n) : Hopf.Dual k k[X]) ∈ distributionAlgebra k k[X] := by
  have h : RingHom.ker (Bialgebra.counitAlgHom k k[X]) = Ideal.span {X} := by
    have h1 : Bialgebra.counitAlgHom k k[X] = aeval 0 :=
      algHom_ext ((HopfPoint.AdditiveGroup.counit_X k).trans (aeval_X 0).symm)
    rw [h1]
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_aeval_zero]
  refine ⟨n + 1, fun a ha => ?_⟩
  rw [h, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  exact X_pow_dvd_iff.1 ha n n.lt_succ_self

/-- **The map is not surjective in characteristic `p`**: on the additive group the coefficient of
`X ^ p` is a distribution that does not come from the enveloping algebra. -/
theorem not_surjective_envelopingToDual (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ Function.Surjective (envelopingToDual k k[X]) := by
  intro h
  obtain ⟨u, hu⟩ := h ⟨_, lcoeff_mem_distributionAlgebra k p⟩
  have h1 := envelopingToDual_pow_char p u (HopfPoint.AdditiveGroup.counit_X k)
  rw [hu] at h1
  exact one_ne_zero ((coeff_X_pow_self p).symm.trans h1)

end AdditiveGroup

end Published3.EnvelopingToDualSanity
