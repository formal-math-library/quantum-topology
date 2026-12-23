import Canon.RepresentationTheory.Soergel.Demazure
import Mathlib.Data.ZMod.Basic

open Module Polynomial

namespace CTopTraceWidening

section General
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h]

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- On `𝔥^*` the Demazure operator is `ξ ↦ ⟨α_s^∨, ξ⟩`, over any commutative ring.

Catalogue: rt-def-c-top-trace-map-tr. -/
theorem demazureOperator_ι_apply (P : M.Realization k h) (s : B) (ξ : Dual k h) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ ξ) = algebraMap k 𝓡 (ξ (P.coroot s)) := by
  have h1 : ξ (P.coroot s) • (X : 𝓡[X]) = C (algebraMap k 𝓡 (ξ (P.coroot s))) * X := by
    rw [← smul_eq_C_mul, algebraMap_smul]
  show aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (SymmetricAlgebra.lift
    ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ SymmetricAlgebra.ι k (Dual k h) +
      (Dual.eval k h (P.coroot s)).smulRight X) (SymmetricAlgebra.ι k _ ξ))) = _
  have hX : divX (X : 𝓡[X]) = 1 := by simpa using divX_X_pow (R := 𝓡) (n := 1)
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, Dual.eval_apply, AlgHom.toLinearMap_apply,
    IsScalarTower.coe_toAlgHom', h1, divX_add, divX_C_mul, hX, mul_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, divX_C, zero_add,
    aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- `∂_s(1) = 0`.

Catalogue: rt-def-c-top-trace-map-tr. -/
theorem demazureOperator_one_apply (P : M.Realization k h) (s : B) :
    P.demazureOperator s 1 = 0 := by
  show aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (SymmetricAlgebra.lift
    ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ SymmetricAlgebra.ι k (Dual k h) +
      (Dual.eval k h (P.coroot s)).smulRight X) 1)) = 0
  rw [map_one, divX_one, map_zero]

/-- `Tr(f ⊗ g) = ∂_s(f) g` on the lift of `BS(s)`.

Catalogue: rt-def-c-top-trace-map-tr. -/
theorem bottSamelsonTrace_singleton_tprod_apply (P : M.Realization k h) (s : B)
    (f : Fin 2 → 𝓡) :
    P.bottSamelsonTrace [s] (PiTensorProduct.tprod k f) = P.demazureOperator s (f 0) * f 1 := by
  rw [CoxeterMatrix.Realization.bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 1 * P.demazureOperator s (f 0 * 1) = _
  rw [mul_one, mul_comm]

/-- `s · ξ = ξ - ⟨α_s^∨, ξ⟩ α_s` on `𝔥^*`, for Canon's `polyAction`.

Catalogue: rt-def-c-top-trace-map-tr. -/
theorem polyAction_simple_ι_apply (P : M.Realization k h) {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ ξ - ξ (P.coroot s) • SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

end General

/-- The rank-one realization of `A₁` over a commutative ring `k` on `𝔥 = k`: `α^∨ = 1`,
`α = 2 · id`, so `⟨α^∨, α⟩ = 2` and `s v = -v`.

Catalogue: rt-def-c-top-trace-map-tr. -/
def twoRealization (k : Type*) [CommRing k] : (CoxeterMatrix.A 1).Realization k k where
  coroot _ := 1
  root _ := (2 : k) • LinearMap.id
  root_coroot _ := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    ext
    simp only [Module.End.mul_apply, preReflection_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, Module.End.one_apply]
    ring
  twoColorQuantum_eq_zero s t hst := absurd (Subsingleton.elim s t) hst

local notation "𝓡₄" => SymmetricAlgebra (ZMod 4) (Dual (ZMod 4) (ZMod 4))

/-- `2 ≠ 0` in `R = S(𝔥^*)` over `ZMod 4` (`algebraMap` has a left inverse).

Catalogue: rt-def-c-top-trace-map-tr. -/
theorem algebraMap_two_ne_zero : algebraMap (ZMod 4) 𝓡₄ 2 ≠ 0 := fun h2 ↦
  absurd ((SymmetricAlgebra.algebraMap_leftInverse (R := ZMod 4)
    (M := Dual (ZMod 4) (ZMod 4))).injective (h2.trans (map_zero _).symm))
    (by decide : (2 : ZMod 4) ≠ 0)

/-- Over `ZMod 4`, some `y` in `bottSamelsonIdeal` has `Tr(y) = 2 ≠ 0`: `bottSamelsonTrace`
does not descend to `BS(s)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem bottSamelsonTrace_not_descend :
    ∃ y ∈ (twoRealization (ZMod 4)).bottSamelsonIdeal (CoxeterMatrix.A 1).toCoxeterSystem [0],
      (twoRealization (ZMod 4)).bottSamelsonTrace [0] y = algebraMap (ZMod 4) 𝓡₄ 2 ∧
      algebraMap (ZMod 4) 𝓡₄ 2 ≠ 0 := by
  set P := twoRealization (ZMod 4)
  set cs := (CoxeterMatrix.A 1).toCoxeterSystem
  set f : 𝓡₄ := SymmetricAlgebra.ι (ZMod 4) _ (P.root 0)
  have h4 : (2 : ZMod 4) • P.root 0 = 0 := by
    ext
    simp only [P, twoRealization, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      LinearMap.zero_apply]
    decide
  have hf : f ∈ P.invariantSubalgebra cs 0 := by
    rw [CoxeterMatrix.Realization.invariantSubalgebra, AlgHom.mem_equalizer, AlgHom.id_apply]
    rw [polyAction_simple_ι_apply, P.root_coroot, ← map_smul, h4, map_zero, sub_zero]
  have hD : P.demazureOperator 0 f = algebraMap (ZMod 4) 𝓡₄ 2 := by
    rw [demazureOperator_ι_apply, P.root_coroot]
  refine ⟨_, Ideal.subset_span ⟨⟨0, by simp⟩, f, hf, rfl⟩, ?_, algebraMap_two_ne_zero⟩
  rw [map_sub, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    bottSamelsonTrace_singleton_tprod_apply, bottSamelsonTrace_singleton_tprod_apply]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero,
    Fin.mk_zero, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.mulSingle_eq_of_ne, Fin.succ_zero_eq_one, zero_ne_one, mul_one,
    demazureOperator_one_apply, zero_mul, sub_zero, hD]

open Classical in
/-- The declaration at an instance that the source excludes: over `ZMod 4`, `Tr : BS(s) → R` is
the declared value `0`, as `bottSamelsonTrace` does not kill `bottSamelsonIdeal` (a degenerate
value, the one the docstring of the declaration names).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem bottSamelsonTraceQuot_zmod_four :
    (twoRealization (ZMod 4)).bottSamelsonTraceQuot (CoxeterMatrix.A 1).toCoxeterSystem [0] =
      0 := by
  obtain ⟨y, hy, hTr, h2⟩ := bottSamelsonTrace_not_descend
  have hnot : ¬ ∀ y ∈ (twoRealization (ZMod 4)).bottSamelsonIdeal
      (CoxeterMatrix.A 1).toCoxeterSystem [0],
      (twoRealization (ZMod 4)).bottSamelsonTrace [0] y = 0 :=
    fun H ↦ h2 (hTr.symm.trans (H y hy))
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (if ∀ y ∈ (twoRealization (ZMod 4)).bottSamelsonIdeal
      (CoxeterMatrix.A 1).toCoxeterSystem [0],
      (twoRealization (ZMod 4)).bottSamelsonTrace [0] y = 0 then
    ((twoRealization (ZMod 4)).bottSamelsonTrace [0]).toAddMonoidHom else 0) w = 0
  rw [if_neg hnot, AddMonoidHom.zero_apply]

/-- At the same instance both conditions under which the declaration's docstring says `Tr` descends
fail: `2` is not a unit in `ZMod 4` (it is in `ℝ`), and
the realization is not Demazure surjective (`α = 2 · id` misses `1`).
See more: Elias–Williamson, *Soergel calculus*, Assumption 3.7.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem zmod_four_not_hypotheses :
    ¬ IsUnit (2 : ZMod 4) ∧ ¬ (twoRealization (ZMod 4)).IsDemazureSurjective := by
  refine ⟨fun hu ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    revert b
    decide
  · obtain ⟨v, hv⟩ := (hP 0).1 1
    simp only [twoRealization, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hv
    revert hv
    revert v
    decide

local notation "𝓡₃" => SymmetricAlgebra (ZMod 3) (Dual (ZMod 3) (ZMod 3))
local notation "P₃" => twoRealization (ZMod 3)
local notation "cs₁" => CoxeterMatrix.toCoxeterSystem (CoxeterMatrix.A 1)

/-- `2` is invertible in `ZMod 3`, with `⅟2 = 2`.

Catalogue: rt-def-c-top-trace-map-tr. -/
local instance invertibleTwoModThree : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩

/-- Over `ZMod 3` (not `ℝ`), the lift of `c_top ∈ BS(s)` has `Tr(c_top) = 1`:
`c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s)` and `∂_s(α_s) = 2`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem bottSamelsonTrace_cTop_zmod_three :
    (P₃).bottSamelsonTrace [0] ((P₃).bottSamelsonCTop [0]) = 1 := by
  have hD : (P₃).demazureOperator 0 (SymmetricAlgebra.ι (ZMod 3) _ ((P₃).root 0)) = 2 := by
    rw [demazureOperator_ι_apply, (P₃).root_coroot, map_ofNat]
  rw [CoxeterMatrix.Realization.bottSamelsonCTop]
  change (P₃).bottSamelsonTrace [0] (∏ i : Fin 1, _) = 1
  rw [Fin.prod_univ_one, map_smul, map_add]
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [bottSamelsonTrace_singleton_tprod_apply, bottSamelsonTrace_singleton_tprod_apply]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero,
    Fin.getElem_fin, Fin.val_eq_zero, List.getElem_cons_zero, MonoidHom.mulSingle_apply,
    Pi.mulSingle_eq_same, hD, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.mulSingle_eq_of_ne, mul_one, Fin.succ_zero_eq_one, zero_ne_one, demazureOperator_one_apply,
    zero_mul, add_zero, Algebra.smul_def]
  rw [← map_ofNat (algebraMap (ZMod 3) 𝓡₃) 2, ← map_mul, invOf_mul_self, map_one]

open Classical in
/-- Over `ZMod 3` (not `ℝ`), in `BS(∅) = R`: the descended `Tr(c_top) = 1` (a degenerate case:
the expression is empty, `c_top = 1`, and `bottSamelsonIdeal` is `0`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem bottSamelsonTraceQuot_cTopQuot_nil_zmod_three :
    (P₃).bottSamelsonTraceQuot cs₁ [] ((P₃).bottSamelsonCTopQuot cs₁ []) = 1 := by
  have hbot : (P₃).bottSamelsonIdeal cs₁ [] = ⊥ := by
    rw [CoxeterMatrix.Realization.bottSamelsonIdeal, Ideal.span_eq_bot]
    rintro _ ⟨i, _, _, _⟩
    exact absurd i.2 (Nat.not_lt_zero _)
  have hker : ∀ y ∈ (P₃).bottSamelsonIdeal cs₁ [], (P₃).bottSamelsonTrace [] y = 0 := by
    intro y hy
    rw [hbot, Ideal.mem_bot] at hy
    rw [hy, map_zero]
  change (if ∀ y ∈ (P₃).bottSamelsonIdeal cs₁ [], (P₃).bottSamelsonTrace [] y = 0 then
    ((P₃).bottSamelsonTrace []).toAddMonoidHom else 0) ((P₃).bottSamelsonCTop []) = 1
  rw [if_pos hker]
  show (P₃).bottSamelsonTrace [] ((P₃).bottSamelsonCTop []) = 1
  rw [CoxeterMatrix.Realization.bottSamelsonCTop]
  change (P₃).bottSamelsonTrace [] (∏ i : Fin 0, _) = 1
  rw [Fin.prod_univ_zero, PiTensorProduct.one_def, CoxeterMatrix.Realization.bottSamelsonTrace,
    PiTensorProduct.lift.tprod]
  change (1 : 𝓡₃) * 1 = 1
  rw [mul_one]

/-- At the same instance the source's ground ring fails: `ZMod 3` has characteristic `3`, so it
is not of characteristic zero, as `ℝ` is.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
theorem zmod_three_not_charZero : ¬ CharZero (ZMod 3) := fun h ↦ by
  have := h
  exact absurd (Nat.cast_injective (R := ZMod 3)
    (by decide : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3))) (by decide)

end CTopTraceWidening
