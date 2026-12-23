import Canon.Skein.PoissonOrder.Basic
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

open LaurentPolynomial

namespace PoissonOrderBasicWidening.FlatDegeneration

/-- `ℚ[T^{±1}]` over itself, with `A_{+1} = ℚ[T^{±1}] / (T − 1)` and `t = q₁ = T − 1`: the data
of a `FlatDegeneration` with the printed `t = N(q^N − 1)` at `q = T`, `N = 1`. -/
theorem exists_flatDegeneration_laurent :
    ∃ F0 : FlatDegeneration ℚ[T;T⁻¹] ℚ[T;T⁻¹] (ℚ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])}),
      F0.t = 1 • (T 1 ^ 1 - 1) ∧ F0.q₁ = T 1 - 1 := by
  have hspan : ∀ t : ℚ[T;T⁻¹], (TwoSidedIdeal.span {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] t}).asIdeal =
      Ideal.span {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] t} := by
    intro t
    refine le_antisymm ?_ (Ideal.span_le.mpr fun x hx =>
      TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hx))
    rw [← Ideal.asIdeal_toTwoSided (Ideal.span {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] t})]
    exact TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr fun x hx => by
      rw [SetLike.mem_coe, ← TwoSidedIdeal.mem_asIdeal, Ideal.asIdeal_toTwoSided]
      exact Ideal.subset_span hx)
  have ht0 : (1 • (T 1 ^ 1 - 1) : ℚ[T;T⁻¹]) ≠ 0 := fun h => by
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) h
    rw [one_smul, pow_one, map_sub, map_one, eval₂_T, zpow_one, Units.val_mk0, map_zero] at this
    norm_num at this
  have hI : Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])} = (TwoSidedIdeal.span
      {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] (1 • (T 1 ^ 1 - 1))}).asIdeal := by
    rw [hspan, one_smul, pow_one, Algebra.algebraMap_self_apply]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (Ideal.Quotient.mkₐ ℚ (TwoSidedIdeal.span
      {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] (1 • (T 1 ^ 1 - 1))}).asIdeal).toLinearMap
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℚ _))
  refine ⟨{ t := 1 • (T 1 ^ 1 - 1)
            smul_injective := fun a b h => mul_left_cancel₀ ht0 h
            q₁ := T 1 - 1
            reduceOne := Ideal.Quotient.mk _
            reduceOne_surjective := Ideal.Quotient.mk_surjective
            ker_reduceOne := by rw [Algebra.algebraMap_self_apply]; exact Ideal.mk_ker
            toQuotient := (Ideal.quotEquivOfEq hI).toRingHom
            injective := (Ideal.quotEquivOfEq hI).injective
            commute := fun z y => Commute.all _ _
            lift := g.toAddMonoidHom
            mk_lift := fun y => LinearMap.congr_fun hg y
            commutator_mem_range := fun x y c h => ⟨0, ?_⟩ }, rfl, rfl⟩
  rw [mul_comm, sub_self, smul_eq_mul] at h
  rw [(mul_eq_zero.mp h.symm).resolve_left ht0, map_zero, map_zero]

/-- The instance: the data of `FlatDegenerationAt` over `R = A_q = ℚ[T^{±1}]`, `q = T`, `N = 1`,
`ζ = 1`. `A_q` is commutative, so it is degenerate: `D = 0` and `{·, ·}_N = 0`. -/
def laurentAt :
    FlatDegenerationAt ℚ[T;T⁻¹] ℚ[T;T⁻¹] (ℚ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])}) where
  toFlatDegeneration := exists_flatDegeneration_laurent.choose
  q := T 1
  isUnit_q := isUnit_T 1
  N := 1
  one_le_N := le_rfl
  t_eq := exists_flatDegeneration_laurent.choose_spec.1
  q₁_eq := exists_flatDegeneration_laurent.choose_spec.2
  ζ := 1
  ζ_pow := one_pow 1
  eq_zero_of_mem_span z a h ha := by
    refine exists_flatDegeneration_laurent.choose.injective ?_
    rw [map_zero, ← h, Ideal.Quotient.eq_zero_iff_mem,
      exists_flatDegeneration_laurent.choose_spec.1, one_smul, pow_one]
    exact ha

/-- The printed constants at the instance: `q = T`, `N = 1`, `t = 1 · (T − 1)`, `q₁ = T − 1`.
Catalogue: qt-con-poisson-order-from-a-flat-deformation-at-a-root-of-unity. -/
theorem laurentAt_constants :
    laurentAt.q = T 1 ∧ laurentAt.N = 1 ∧ laurentAt.t = 1 • (T 1 ^ 1 - 1) ∧
      laurentAt.q₁ = T 1 - 1 :=
  ⟨rfl, rfl, laurentAt.t_eq, laurentAt.q₁_eq⟩

/-- At the instance `D_x = 0`: `A_q` is commutative, so every commutator `[φ(x)^, ŷ]` is `0`.
Catalogue: qt-con-poisson-order-from-a-flat-deformation-at-a-root-of-unity. -/
theorem derivation_laurentAt (x : ℚ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])})
    (y : ℚ[T;T⁻¹] ⧸ (TwoSidedIdeal.span
      {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹] laurentAt.t}).asIdeal) :
    laurentAt.derivation x y = 0 := by
  simp only [FlatDegeneration.derivation]
  split_ifs with h
  · have h0 : h.choose = 0 := laurentAt.smul_injective (by
      change laurentAt.t • h.choose = laurentAt.t • 0
      rw [h.choose_spec, smul_zero]
      exact sub_eq_zero.mpr (mul_comm _ _))
    rw [h0, map_zero]
  · exact map_zero _

/-- At the instance `{x, y}_N = 0`.
Catalogue: qt-con-poisson-order-from-a-flat-deformation-at-a-root-of-unity. -/
theorem bracket_laurentAt (x y : ℚ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])}) :
    laurentAt.bracket x y = 0 := by
  rw [FlatDegeneration.bracket, derivation_laurentAt]
  exact laurentAt.injective ((Function.invFun_eq ⟨0, map_zero _⟩).trans (map_zero _).symm)

/-- The source's standing assumption fails here: `R = ℚ[T^{±1}]` is not `ℂ[q^{±1}]`, nor any
`ℂ`-algebra: there is no ring map `ℂ → ℚ[T^{±1}]` (evaluating at `T = 1` would send `i` to a
rational square root of `−1`).
Catalogue: qt-con-poisson-order-from-a-flat-deformation-at-a-root-of-unity. -/
theorem isEmpty_ringHom_complex_laurent : IsEmpty (ℂ →+* ℚ[T;T⁻¹]) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg ((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1).comp f) Complex.I_sq
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (((LaurentPolynomial.eval₂ (RingHom.id ℚ) 1).comp f) Complex.I)]

end PoissonOrderBasicWidening.FlatDegeneration
