import Canon.RepresentationTheory.Soergel.Demazure
import Canon.RepresentationTheory.Soergel.BottSamelson.Hodge
import Canon.RingTheory.NilHecke.Basic

open Module Polynomial
open scoped TensorProduct

private theorem divX_X' {A : Type*} [CommRing A] : divX (X : A[X]) = 1 := by
  simpa using divX_X_pow (R := A) (n := 1)

namespace CoxeterMatrix.Realization
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The deformation `Ψ_s : R → R[t]`, `ξ ↦ ξ + t ⟨α_s^∨, ξ⟩`. -/
noncomputable def deformation (s : B) : 𝓡 →ₐ[k] 𝓡[X] :=
  SymmetricAlgebra.lift ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ
    SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h (P.coroot s)).smulRight X)

/-- On `𝔥^*` the Demazure operator is `⟨α_s^∨, ·⟩`: `∂_s(ξ) = ⟨α_s^∨, ξ⟩`. -/
theorem demazureOperator_ι (s : B) (ξ : Dual k h) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ ξ) = algebraMap k 𝓡 (ξ (P.coroot s)) := by
  have h1 : ξ (P.coroot s) • (X : 𝓡[X]) = C (algebraMap k 𝓡 (ξ (P.coroot s))) * X := by
    rw [← smul_eq_C_mul, algebraMap_smul]
  show aeval (-SymmetricAlgebra.ι k _ (P.root s))
    (divX (P.deformation s (SymmetricAlgebra.ι k _ ξ))) = _
  rw [deformation, SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, Dual.eval_apply, AlgHom.toLinearMap_apply,
    IsScalarTower.coe_toAlgHom', h1, divX_add, divX_C_mul, divX_X', mul_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, divX_C, zero_add,
    aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- `∂_s(α_s) = 2` (as `⟨α_s^∨, α_s⟩ = 2`): the normalisation without the factor `½`. -/
theorem demazureOperator_root (s : B) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ (P.root s)) = 2 := by
  rw [demazureOperator_ι, P.root_coroot, map_ofNat]

/-- `∂_s(1) = 0`. -/
theorem demazureOperator_one (s : B) : P.demazureOperator s 1 = 0 := by
  show aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (P.deformation s 1)) = 0
  rw [map_one, divX_one, map_zero]

/-- Over a field: `α_s ∂_s(f) = f - s(f)` for every `f ∈ R`, `s` acting by the realization. -/
theorem root_mul_demazureOperator {k h W : Type*} [Field k] [AddCommGroup h] [Module k h]
    [Module.Free k h] [Module.Finite k h] [Group W] (P : M.Realization k h)
    (cs : CoxeterSystem M W) (s : B) (f : SymmetricAlgebra k (Dual k h)) :
    SymmetricAlgebra.ι k _ (P.root s) * P.demazureOperator s f =
      f - (P.representation cs).polynomialAction (cs.simple s) f := by
  have hξ (ξ : Dual k h) : Dual.transpose (R := k) (preReflection (P.coroot s) (P.root s)) ξ =
      ξ - ξ (P.coroot s) • P.root s := by
    ext v
    simp only [Dual.transpose_apply, LinearMap.comp_apply, preReflection_apply, map_sub, map_smul,
      smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, mul_comm]
  have hev : ((aeval (-SymmetricAlgebra.ι k _ (P.root s))).restrictScalars k).comp
      (P.deformation s) = (P.representation cs).polynomialAction (cs.simple s) := by
    apply SymmetricAlgebra.algHom_ext
    ext ξ
    simp only [deformation, LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp,
      AlgHom.coe_restrictScalars', coe_aeval_eq_eval, Function.comp_apply,
      SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, AlgHom.coe_toLinearMap,
      IsScalarTower.coe_toAlgHom', algebraMap_eq, LinearMap.coe_smulRight, Dual.eval_apply,
      Algebra.smul_def, algebraMap_apply, eval_add, eval_C, eval_mul, eval_X, mul_neg,
      Representation.polynomialAction, Representation.dual_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      CoxeterSystem.inv_simple, representation_simple, SymmetricAlgebra.lift_comp_ι, hξ,
      sub_eq_add_neg, map_add, map_neg, map_smul]
  have h0 : ((aeval (0 : SymmetricAlgebra k (Dual k h))).restrictScalars k).comp
      (P.deformation s) = AlgHom.id k _ := by
    apply SymmetricAlgebra.algHom_ext
    ext ξ
    simp only [deformation, LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp,
      AlgHom.coe_restrictScalars', coe_aeval_eq_eval, Function.comp_apply,
      SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, AlgHom.coe_toLinearMap,
      IsScalarTower.coe_toAlgHom', algebraMap_eq, LinearMap.coe_smulRight, Dual.eval_apply,
      Algebra.smul_def, algebraMap_apply, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
      AlgHom.coe_id, id_eq]
  have hc : (P.deformation s f).coeff 0 = f := by
    rw [coeff_zero_eq_aeval_zero]; exact AlgHom.congr_fun h0 f
  have key := congr_arg (aeval (-SymmetricAlgebra.ι k _ (P.root s)))
    (X_mul_divX_add (P.deformation s f))
  rw [map_add, map_mul, aeval_X, aeval_C, hc, Algebra.algebraMap_self, RingHom.id_apply] at key
  have h1 := AlgHom.congr_fun hev f
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
  show _ * aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (P.deformation s f)) = _
  linear_combination -key - h1

/-- If `2` is invertible in `k`, every realization satisfies Demazure surjectivity
(`⟨α_s^∨, α_s⟩ = 2`). -/
theorem isDemazureSurjective_of_invertible_two [Invertible (2 : k)] : P.IsDemazureSurjective :=
  fun s ↦ ⟨fun c ↦ ⟨(⅟2 * c) • P.coroot s, by
      rw [map_smul, P.root_coroot, smul_eq_mul, mul_comm (⅟2) c, mul_assoc, invOf_mul_self,
        mul_one]⟩,
    fun c ↦ ⟨(⅟2 * c) • P.root s, by
      rw [Dual.eval_apply, LinearMap.smul_apply, P.root_coroot, smul_eq_mul, mul_comm (⅟2) c,
        mul_assoc, invOf_mul_self, mul_one]⟩⟩

/-- `Tr` on `BS(s)`: `Tr(f ⊗ g) = ∂_s(f) g`. -/
theorem bottSamelsonTrace_singleton_tprod (s : B) (f : Fin 2 → 𝓡) :
    P.bottSamelsonTrace [s] (PiTensorProduct.tprod k f) = P.demazureOperator s (f 0) * f 1 := by
  rw [bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 1 * P.demazureOperator s (f 0 * 1) = _
  rw [mul_one, mul_comm]

/-- `Tr` on `BS(st)`: `Tr(f₀ ⊗ f₁ ⊗ f₂) = ∂_t(∂_s(f₀) f₁) f₂`. -/
theorem bottSamelsonTrace_pair_tprod (s t : B) (f : Fin 3 → 𝓡) :
    P.bottSamelsonTrace [s, t] (PiTensorProduct.tprod k f) =
      P.demazureOperator t (P.demazureOperator s (f 0) * f 1) * f 2 := by
  rw [bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 2 * P.demazureOperator t (f 1 * P.demazureOperator s (f 0 * 1)) = _
  rw [mul_one, mul_comm (f 1), mul_comm (f 2)]

/-- `Tr(c_top) = 1` on `BS(s)`: `c_top` has coefficient `1` in itself. -/
theorem bottSamelsonTrace_singleton_cTop [Invertible (2 : k)] (s : B) :
    P.bottSamelsonTrace [s] (P.bottSamelsonCTop [s]) = 1 := by
  rw [bottSamelsonCTop]
  change P.bottSamelsonTrace [s] (∏ i : Fin 1, _) = 1
  rw [Fin.prod_univ_one, map_smul, map_add]
  simp only [PiTensorProduct.singleAlgHom_apply]
  rw [bottSamelsonTrace_singleton_tprod, bottSamelsonTrace_singleton_tprod]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero,
    Fin.getElem_fin, Fin.val_eq_zero, List.getElem_cons_zero, MonoidHom.mulSingle_apply,
    Pi.mulSingle_eq_same, demazureOperator_root, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.mulSingle_eq_of_ne, mul_one, Fin.succ_zero_eq_one, zero_ne_one, demazureOperator_one,
    zero_mul, add_zero, Algebra.smul_def]
  rw [← map_ofNat (algebraMap k 𝓡) 2, ← map_mul, invOf_mul_self, map_one]

/-- `Tr(1 ⊗ 1) = 0` on `BS(s)`: `1 ⊗ 1 = c_∅` has no `c_top` component. -/
theorem bottSamelsonTrace_singleton_one (s : B) : P.bottSamelsonTrace [s] 1 = 0 := by
  rw [PiTensorProduct.one_def, bottSamelsonTrace_singleton_tprod, Pi.one_apply,
    demazureOperator_one, zero_mul]

/-- `Tr(α_s ⊗ 1) = 2` on `BS(s)` (`α_s ⊗ 1 = 2 c_s - (1 ⊗ 1) α_s` in the right `R`-basis). -/
theorem bottSamelsonTrace_singleton_root_tmul (s : B) :
    P.bottSamelsonTrace [s] (PiTensorProduct.tprod k ![SymmetricAlgebra.ι k _ (P.root s), 1]) =
      2 := by
  rw [bottSamelsonTrace_singleton_tprod]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    demazureOperator_root, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]

/-- The rank-one realization of `A₁` over `ℤ` on `𝔥 = ℤ`: `α^∨ = a`, `α = b · id`, `ab = 2`. -/
def rankOneRealization (a b : ℤ) (hab : a * b = 2) : (CoxeterMatrix.A 1).Realization ℤ ℤ where
  coroot _ := a
  root _ := b • LinearMap.id
  root_coroot _ := by rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm, hab]
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    ext
    simp only [Module.End.mul_apply, preReflection_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, Module.End.one_apply]
    linear_combination (a * b) * hab
  twoColorQuantum_eq_zero s t hst := absurd (Subsingleton.elim s t) hst

/-- Non-instance: `α = 2 · id`, `α^∨ = 1` over `ℤ`; `α` is not surjective. -/
theorem not_isDemazureSurjective_root : ¬ (rankOneRealization 1 2 rfl).IsDemazureSurjective := by
  intro hP
  obtain ⟨v, hv⟩ := (hP 0).1 1
  simp only [rankOneRealization, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hv
  omega

/-- Non-instance: `α = id`, `α^∨ = 2` over `ℤ`; `⟨α^∨, ·⟩` is not surjective. -/
theorem not_isDemazureSurjective_coroot : ¬ (rankOneRealization 2 1 rfl).IsDemazureSurjective := by
  intro hP
  obtain ⟨ξ, hξ⟩ := (hP 0).2 1
  simp only [rankOneRealization, Dual.eval_apply] at hξ
  have : ξ 2 = 2 * ξ 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  omega

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- `s · ξ = ξ - ⟨α_s^∨, ξ⟩ α_s` on `𝔥^*`, for `polyAction`. -/
theorem polyAction_simple_ι (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ ξ - ξ (P.coroot s) • SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- `α_s ∂_s(f) = f - s(f)` for every `f ∈ R`, over any commutative ring, `s` acting by
`polyAction`. -/
theorem root_mul_demazureOperator_eq_sub_polyAction (s : B) (f : 𝓡) :
    SymmetricAlgebra.ι k _ (P.root s) * P.demazureOperator s f =
      f - P.polyAction cs (cs.simple s) f := by
  let Ψ : 𝓡 →ₐ[k] 𝓡[X] := SymmetricAlgebra.lift ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ
    SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h (P.coroot s)).smulRight X)
  have hev : ((aeval (-SymmetricAlgebra.ι k _ (P.root s))).restrictScalars k).comp Ψ =
      P.polyAction cs (cs.simple s) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    show aeval (-SymmetricAlgebra.ι k _ (P.root s)) (Ψ (SymmetricAlgebra.ι k _ ξ)) =
      P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ)
    simp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, Dual.eval_apply, IsScalarTower.coe_toAlgHom', map_add,
      aeval_X, AlgHom.map_smul_of_tower, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, aeval_C,
      polyAction_simple_ι, smul_neg, sub_eq_add_neg]
  have h0 : ((aeval (0 : 𝓡)).restrictScalars k).comp Ψ = AlgHom.id k _ := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    show aeval 0 (Ψ (SymmetricAlgebra.ι k _ ξ)) = SymmetricAlgebra.ι k _ ξ
    simp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, Dual.eval_apply, IsScalarTower.coe_toAlgHom', map_add,
      aeval_X, AlgHom.map_smul_of_tower, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, aeval_C,
      smul_zero, add_zero]
  have hc : (Ψ f).coeff 0 = f := by
    rw [coeff_zero_eq_aeval_zero]; exact AlgHom.congr_fun h0 f
  have key := congr_arg (aeval (-SymmetricAlgebra.ι k _ (P.root s))) (X_mul_divX_add (Ψ f))
  rw [map_add, map_mul, aeval_X, aeval_C, hc, Algebra.algebraMap_self, RingHom.id_apply] at key
  have h1 := AlgHom.congr_fun hev f
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
  show _ * aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (Ψ f)) = _
  linear_combination -key - h1

/-- If `α_s : 𝔥 → k` is surjective, `α_s` is a non-zero-divisor in `R` (the deformation
`ξ ↦ ξ + t ξ(v)`, `α_s(v) = 1`, sends it to the monic `t + α_s`). -/
theorem root_mul_eq_zero_of_surjective (s : B) (hs : Function.Surjective (P.root s)) {g : 𝓡}
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = 0) : g = 0 := by
  obtain ⟨v, hv⟩ := hs 1
  let τ : 𝓡 →ₐ[k] 𝓡[X] := SymmetricAlgebra.lift ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ
    SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h v).smulRight X)
  have h0 : ((aeval (0 : 𝓡)).restrictScalars k).comp τ = AlgHom.id k _ := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    show aeval 0 (τ (SymmetricAlgebra.ι k _ ξ)) = SymmetricAlgebra.ι k _ ξ
    simp only [τ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, Dual.eval_apply, IsScalarTower.coe_toAlgHom', map_add,
      aeval_X, AlgHom.map_smul_of_tower, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, aeval_C,
      smul_zero, add_zero]
  have hα : τ (SymmetricAlgebra.ι k _ (P.root s)) = X + C (SymmetricAlgebra.ι k _ (P.root s)) := by
    simp only [τ, SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', LinearMap.smulRight_apply,
      Dual.eval_apply, hv, one_smul, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, add_comm]
  have hτ : τ g = 0 := by
    have := congr_arg τ hg
    rwa [map_mul, hα, map_zero, (monic_X_add_C _).mul_right_eq_zero_iff] at this
  have := AlgHom.congr_fun h0 g
  rwa [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← coeff_zero_eq_aeval_zero, hτ,
    coeff_zero, AlgHom.id_apply, eq_comm] at this

/-- `s · α_s = -α_s`. -/
theorem demazure_polyAction_simple_root (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  rw [polyAction_simple_ι, P.root_coroot, two_smul]; abel

/-- `s · (s · f) = f`. -/
theorem polyAction_simple_polyAction_simple (s : B) (f : 𝓡) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) f) = f := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (SymmetricAlgebra.algHom_ext (G := AlgHom.id k 𝓡)
    (LinearMap.ext fun ξ ↦ ?_)) f
  show P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ)) =
    SymmetricAlgebra.ι k _ ξ
  rw [polyAction_simple_ι, map_sub, map_smul, demazure_polyAction_simple_root, polyAction_simple_ι, smul_neg,
    sub_neg_eq_add, sub_add_cancel]

/-- `∂_s` is `R^s`-linear when `α_s : 𝔥 → k` is surjective. -/
theorem demazureOperator_mul_of_mem (s : B) (hs : Function.Surjective (P.root s)) {f : 𝓡}
    (hf : f ∈ P.invariantSubalgebra cs s) (g : 𝓡) :
    P.demazureOperator s (f * g) = f * P.demazureOperator s g := by
  have hf' : P.polyAction cs (cs.simple s) f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  rw [← sub_eq_zero]
  refine P.root_mul_eq_zero_of_surjective s hs ?_
  rw [mul_sub, P.root_mul_demazureOperator_eq_sub_polyAction cs, ← mul_assoc, mul_comm _ f,
    mul_assoc,
    P.root_mul_demazureOperator_eq_sub_polyAction cs, map_mul, hf']
  ring

/-- `∂_s(f) ∈ R^s` for every `f`, under Demazure surjectivity. -/
theorem demazureOperator_mem_invariantSubalgebra (hP : P.IsDemazureSurjective) (s : B) (f : 𝓡) :
    P.demazureOperator s f ∈ P.invariantSubalgebra cs s := by
  rw [invariantSubalgebra, AlgHom.mem_equalizer, AlgHom.id_apply, ← sub_eq_zero]
  refine P.root_mul_eq_zero_of_surjective s (hP s).1 ?_
  have h := congr_arg (P.polyAction cs (cs.simple s))
    (P.root_mul_demazureOperator_eq_sub_polyAction cs s f)
  rw [map_mul, map_sub, polyAction_simple_polyAction_simple, demazure_polyAction_simple_root] at h
  rw [mul_sub, P.root_mul_demazureOperator_eq_sub_polyAction cs]
  linear_combination -h

/-- Moving a factor `F` past a neighbour it commutes with in a list product. -/
theorem list_prod_set_succ_of_commute {N : Type*} [Monoid N] (F : N) :
    ∀ (l : List N) (n : ℕ) (hn : n + 1 < l.length), l[n] * F = F * l[n] →
      (l.set (n + 1) (F * l[n + 1])).prod = (l.set n (F * l[n])).prod
  | a :: b :: t, 0, _, hc => by
    simp only [List.set_cons_succ, List.set_cons_zero, List.prod_cons, List.getElem_cons_zero,
      List.getElem_cons_succ] at hc ⊢
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc]
  | a :: l, n + 1, hn, hc => by
    simp only [List.set_cons_succ, List.prod_cons, List.getElem_cons_succ] at hc ⊢
    rw [list_prod_set_succ_of_commute F l n (by simpa using hn) hc]

/-- The descent: `bottSamelsonTrace` kills `bottSamelsonIdeal` under Demazure surjectivity, as
`∂_s` is `R^s`-linear. -/
theorem bottSamelsonTrace_eq_zero_of_mem (hP : P.IsDemazureSurjective) (x : List B)
    {y : ⨂[k] _ : Fin (x.length + 1), 𝓡} (hy : y ∈ P.bottSamelsonIdeal cs x) :
    P.bottSamelsonTrace x y = 0 := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (x.length + 1) → 𝓡 →ₗ[k] Module.End k 𝓡, φ = fun q ↦ Fin.cases
      (motive := fun _ ↦ 𝓡 →ₗ[k] Module.End k 𝓡) (LinearMap.mul k 𝓡)
      (fun i ↦ (LinearMap.mul k 𝓡).compl₂ (P.demazureOperator x[i])) q := ⟨_, rfl⟩
  have htr (d : Fin (x.length + 1) → 𝓡) : P.bottSamelsonTrace x (PiTensorProduct.tprod k d) =
      (List.ofFn fun q : Fin (x.length + 1) ↦ φ q.rev (d q.rev)).prod 1 := by
    rw [hφdef, bottSamelsonTrace, PiTensorProduct.lift.tprod]
    rfl
  have hφ (q : Fin (x.length + 1)) (c f : 𝓡) :
      φ q (c * f) = LinearMap.mul k 𝓡 f * φ q c := by
    refine LinearMap.ext fun z ↦ ?_
    subst hφdef
    cases q using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, LinearMap.compl₂_apply, LinearMap.mul_apply',
        Module.End.mul_apply] <;> ring
  have hcomm (i : Fin x.length) (c : 𝓡) {f : 𝓡} (hf : f ∈ P.invariantSubalgebra cs x[i]) :
      φ i.succ c * LinearMap.mul k 𝓡 f = LinearMap.mul k 𝓡 f * φ i.succ c := by
    refine LinearMap.ext fun z ↦ ?_
    subst hφdef
    simp only [Fin.cases_succ, LinearMap.compl₂_apply, LinearMap.mul_apply',
      Module.End.mul_apply, P.demazureOperator_mul_of_mem cs _ (hP _).1 hf]
    ring
  have hlist (c : Fin (x.length + 1) → 𝓡) (j : Fin (x.length + 1)) (f : 𝓡) :
      (List.ofFn fun q : Fin (x.length + 1) ↦
          φ q.rev ((c * Pi.mulSingle j f : Fin (x.length + 1) → 𝓡) q.rev)) =
        (List.ofFn fun q : Fin (x.length + 1) ↦ φ q.rev (c q.rev)).set j.rev
          (LinearMap.mul k 𝓡 f * φ j (c j)) := by
    refine List.ext_getElem (by simp) fun q h₁ h₂ ↦ ?_
    have hq1 : q < x.length + 1 := by simpa using h₁
    simp only [List.getElem_ofFn, List.getElem_set, Pi.mul_apply]
    split_ifs with hq
    · have : (⟨q, by simpa using h₁⟩ : Fin (x.length + 1)).rev = j := by
        ext; simp only [Fin.val_rev] at hq ⊢; omega
      rw [this, Pi.mulSingle_eq_same, hφ]
    · have : (⟨q, by simpa using h₁⟩ : Fin (x.length + 1)).rev ≠ j := by
        intro h; apply hq; have := congr_arg Fin.val h; simp only [Fin.val_rev] at this ⊢
        omega
      rw [Pi.mulSingle_eq_of_ne this, mul_one]
  have hgen (i : Fin x.length) {f : 𝓡} (hf : f ∈ P.invariantSubalgebra cs x[i])
      (c : Fin (x.length + 1) → 𝓡) :
      P.bottSamelsonTrace x (PiTensorProduct.tprod k (c * Pi.mulSingle i.castSucc f)) =
        P.bottSamelsonTrace x (PiTensorProduct.tprod k (c * Pi.mulSingle i.succ f)) := by
    rw [htr, htr, hlist, hlist]
    have hrev : (i.castSucc.rev : ℕ) = (i.succ.rev : ℕ) + 1 := by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have hlen : (i.succ.rev : ℕ) + 1 <
        (List.ofFn fun q : Fin (x.length + 1) ↦ φ q.rev (c q.rev)).length := by
      rw [List.length_ofFn, ← hrev]; exact i.castSucc.rev.isLt
    have key := list_prod_set_succ_of_commute (LinearMap.mul k 𝓡 f)
      (List.ofFn fun q : Fin (x.length + 1) ↦ φ q.rev (c q.rev)) i.succ.rev hlen
      (by simpa only [List.getElem_ofFn, Fin.eta, Fin.rev_rev] using hcomm i (c i.succ) hf)
    simp only [List.getElem_ofFn, Fin.eta, Fin.rev_rev, ← hrev] at key
    rw [key]
  let J : Ideal (⨂[k] _ : Fin (x.length + 1), 𝓡) :=
    { carrier := {y | ∀ a, P.bottSamelsonTrace x (a * y) = 0}
      add_mem' := fun {a b} ha hb c ↦ by rw [mul_add, map_add, ha c, hb c, add_zero]
      zero_mem' := fun a ↦ by rw [mul_zero, map_zero]
      smul_mem' := fun c y hy a ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hy _ }
  suffices hJ : P.bottSamelsonIdeal cs x ≤ J by simpa using hJ hy 1
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, f, hf, rfl⟩ a
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r c =>
    show P.bottSamelsonTrace x ((r • PiTensorProduct.tprod k c) * _) = 0
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, mul_sub, map_sub,
      ← one_smul k (PiTensorProduct.tprod k
        (Pi.mulSingle i.castSucc f : Fin (x.length + 1) → 𝓡)),
      ← one_smul k (PiTensorProduct.tprod k (Pi.mulSingle i.succ f : Fin (x.length + 1) → 𝓡)),
      PiTensorProduct.smul_tprod_mul_smul_tprod, PiTensorProduct.smul_tprod_mul_smul_tprod,
      map_smul,
      map_smul, hgen i hf c, sub_self]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]

/-- Agreement with Canon's `Realization.demazure` (`BottSamelson.Hodge`, a chosen solution of
`α_s g = f - s f`): under Demazure surjectivity the two operators coincide. -/
theorem demazure_eq_demazureOperator (hP : P.IsDemazureSurjective) (s : B) (f : 𝓡) :
    P.demazure cs s f = P.demazureOperator s f := by
  have hspec : SymmetricAlgebra.ι k _ (P.root s) * P.demazure cs s f =
      f - P.polyAction cs (cs.simple s) f :=
    Classical.epsilon_spec (p := fun g ↦ SymmetricAlgebra.ι k _ (P.root s) * g =
      f - P.polyAction cs (cs.simple s) f)
      ⟨_, P.root_mul_demazureOperator_eq_sub_polyAction cs s f⟩
  rw [← sub_eq_zero]
  refine P.root_mul_eq_zero_of_surjective s (hP s).1 ?_
  rw [mul_sub, hspec, P.root_mul_demazureOperator_eq_sub_polyAction cs, sub_self]

open Classical in
/-- `Tr` on `BS(x)` is the descent of `bottSamelsonTrace`: `Tr(y mod I) = Tr(y)`, under Demazure
surjectivity. -/
theorem bottSamelsonTraceQuot_mk (hP : P.IsDemazureSurjective) (x : List B)
    (y : ⨂[k] _ : Fin (x.length + 1), 𝓡) :
    P.bottSamelsonTraceQuot cs x (Ideal.Quotient.mk _ y) = P.bottSamelsonTrace x y := by
  change (if ∀ y ∈ P.bottSamelsonIdeal cs x, P.bottSamelsonTrace x y = 0 then
    (P.bottSamelsonTrace x).toAddMonoidHom else 0) y = _
  rw [if_pos fun y hy ↦ P.bottSamelsonTrace_eq_zero_of_mem cs hP x hy]
  rfl

/-- `c_top = 1` for the empty expression (`BS(∅) = R`). -/
theorem bottSamelsonCTop_nil [Invertible (2 : k)] : P.bottSamelsonCTop ([] : List B) = 1 := by
  rw [bottSamelsonCTop]
  change ∏ i : Fin 0, _ = _
  rw [Fin.prod_univ_zero]

/-- `Tr` is the identity on `BS(∅) = R`: `Tr(f) = f`. -/
theorem bottSamelsonTrace_nil_tprod (f : Fin 1 → 𝓡) :
    P.bottSamelsonTrace ([] : List B) (PiTensorProduct.tprod k f) = f 0 := by
  rw [bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 0 * 1 = _
  rw [mul_one]

/-- `Tr(c_top) = 1` in `BS(∅) = R` (`2` invertible). -/
theorem bottSamelsonTraceQuot_cTopQuot_nil [Invertible (2 : k)] :
    P.bottSamelsonTraceQuot cs [] (P.bottSamelsonCTopQuot cs []) = 1 := by
  rw [bottSamelsonCTopQuot, P.bottSamelsonTraceQuot_mk cs P.isDemazureSurjective_of_invertible_two,
    bottSamelsonCTop_nil, PiTensorProduct.one_def, bottSamelsonTrace_nil_tprod, Pi.one_apply]

/-- `Tr(c_top) = 1` in `BS(s)` (`2` invertible). -/
theorem bottSamelsonTraceQuot_cTopQuot_singleton [Invertible (2 : k)] (s : B) :
    P.bottSamelsonTraceQuot cs [s] (P.bottSamelsonCTopQuot cs [s]) = 1 := by
  rw [bottSamelsonCTopQuot, P.bottSamelsonTraceQuot_mk cs P.isDemazureSurjective_of_invertible_two,
    bottSamelsonTrace_singleton_cTop]

end CoxeterMatrix.Realization

namespace MvPolynomial
variable {k : Type*} [CommRing k] {n : ℕ}

/-- The deformation `Ψ_i : x_j ↦ x_j + t (δ_{j,i} - δ_{j,i+1})`. -/
noncomputable def adjacentDeformation (k : Type*) [CommRing k] (n : ℕ) (i : Fin n) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] (MvPolynomial (Fin (n + 1)) k)[X] :=
  aeval fun j ↦ Polynomial.C (X j : MvPolynomial (Fin (n + 1)) k) +
    (if j = i.castSucc then Polynomial.X else 0) - (if j = i.succ then Polynomial.X else 0)

/-- `∂_i(x_i) = 1`. -/
theorem adjacentDemazure_X_castSucc (i : Fin n) : adjacentDemazure k n i (X i.castSucc) = 1 := by
  show Polynomial.aeval _ (divX (adjacentDeformation k n i (X i.castSucc))) = 1
  rw [adjacentDeformation, aeval_X, if_pos rfl, if_neg (Fin.castSucc_lt_succ (i := i)).ne,
    sub_zero, divX_add, divX_C, divX_X', zero_add, map_one]

/-- `(x_i - x_{i+1}) ∂_i(f) = f - s_i(f)` for every `f`, over any commutative ring. -/
theorem sub_mul_adjacentDemazure (i : Fin n) (f : MvPolynomial (Fin (n + 1)) k) :
    (X i.castSucc - X i.succ) * adjacentDemazure k n i f =
      f - rename (Equiv.swap i.castSucc i.succ) f := by
  have hne := (Fin.castSucc_lt_succ (i := i)).ne
  have h0 : ((Polynomial.aeval (0 : MvPolynomial (Fin (n + 1)) k)).restrictScalars k).comp
      (adjacentDeformation k n i) = AlgHom.id k _ := by
    ext j
    simp only [adjacentDeformation, AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X,
      map_add, map_sub, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      apply_ite (Polynomial.aeval _), Polynomial.aeval_X, map_zero, ite_self, add_zero, sub_zero,
      AlgHom.id_apply]
  have h1 : ((Polynomial.aeval (-(X i.castSucc - X i.succ) : MvPolynomial (Fin (n + 1)) k)
      ).restrictScalars k).comp (adjacentDeformation k n i) =
        rename (Equiv.swap i.castSucc i.succ) := by
    ext j
    simp only [adjacentDeformation, AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X,
      map_add, map_sub, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      apply_ite (Polynomial.aeval _), Polynomial.aeval_X, map_zero, rename_X]
    rcases eq_or_ne j i.castSucc with rfl | hj1
    · rw [if_pos rfl, if_neg hne, Equiv.swap_apply_left]; ring_nf
    rcases eq_or_ne j i.succ with rfl | hj2
    · rw [if_neg hne.symm, if_pos rfl, Equiv.swap_apply_right]; ring_nf
    · rw [if_neg hj1, if_neg hj2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]; ring_nf
  have hc : (adjacentDeformation k n i f).coeff 0 = f := by
    rw [coeff_zero_eq_aeval_zero]; exact AlgHom.congr_fun h0 f
  have key := congr_arg
    (Polynomial.aeval (-(X i.castSucc - X i.succ) : MvPolynomial (Fin (n + 1)) k))
    (X_mul_divX_add (adjacentDeformation k n i f))
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hc, Algebra.algebraMap_self,
    RingHom.id_apply] at key
  have h1f := AlgHom.congr_fun h1 f
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1f
  show _ * Polynomial.aeval _ (divX (adjacentDeformation k n i f)) = _
  linear_combination -key - h1f

/-- `∂_i(f) = 0` for `s_i`-invariant `f`, over a domain. -/
theorem adjacentDemazure_eq_zero_of_mem [IsDomain k] (i : Fin n) {f : MvPolynomial (Fin (n + 1)) k}
    (hf : f ∈ adjacentInvariants k n {i}) : adjacentDemazure k n i f = 0 := by
  have hf' : rename (Equiv.swap i.castSucc i.succ) f = f :=
    hf (Equiv.swap i.castSucc i.succ) ⟨i, Set.mem_singleton i, rfl⟩
  have := sub_mul_adjacentDemazure i f
  rw [hf', sub_self] at this
  exact (mul_eq_zero.mp this).resolve_left
    (sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne))

/-- `P_i(x_i) = 0`. -/
theorem adjacentProjection_X_castSucc (i : Fin n) :
    adjacentProjection k n i (X i.castSucc) = 0 := by
  simp only [adjacentProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, adjacentDemazure_X_castSucc, mul_one, sub_self]

/-- `P_i(f)` is `s_i`-invariant, over a domain. -/
theorem rename_adjacentProjection [IsDomain k] (i : Fin n) (f : MvPolynomial (Fin (n + 1)) k) :
    rename (Equiv.swap i.castSucc i.succ) (adjacentProjection k n i f) =
      adjacentProjection k n i f := by
  have h := sub_mul_adjacentDemazure i f
  have hs := congr_arg (rename (Equiv.swap i.castSucc i.succ)) h
  have hss :
      rename (Equiv.swap i.castSucc i.succ) (rename (Equiv.swap i.castSucc i.succ) f) = f := by
    have hid : (⇑(Equiv.swap i.castSucc i.succ) ∘ ⇑(Equiv.swap i.castSucc i.succ)) = id :=
      funext fun j ↦ Equiv.swap_apply_self _ _ j
    rw [rename_rename, hid, rename_id_apply]
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hss] at hs
  have h2 : (X i.castSucc - X i.succ) * (rename (Equiv.swap i.castSucc i.succ)
      (adjacentDemazure k n i f) - adjacentDemazure k n i f) = 0 := by
    linear_combination -hs - h
  have hD := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
    (sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne)))
  simp only [adjacentProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, map_sub, map_mul, rename_X, Equiv.swap_apply_left, hD]
  linear_combination h

/-- `P_i(f) = f` for `s_i`-invariant `f`, over a domain. -/
theorem adjacentProjection_eq_self_of_mem [IsDomain k] (i : Fin n)
    {f : MvPolynomial (Fin (n + 1)) k} (hf : f ∈ adjacentInvariants k n {i}) :
    adjacentProjection k n i f = f := by
  simp only [adjacentProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, adjacentDemazure_eq_zero_of_mem i hf, mul_zero, sub_zero]

/-- Agreement with Canon's `MvPolynomial.demazure` (`NilHecke.Basic`, Rouquier's denominator
`X_{i+1} - X_i`): over a domain, `∂_i = -MvPolynomial.demazure k i`. -/
theorem adjacentDemazure_eq_neg_demazure [IsDomain k] (i : Fin n) :
    adjacentDemazure k n i = -MvPolynomial.demazure k i := by
  refine LinearMap.ext fun f ↦ ?_
  have hd : (X i.succ - X i.castSucc : MvPolynomial (Fin (n + 1)) k) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
  have hspec : (X i.succ - X i.castSucc) * MvPolynomial.demazure k i f =
      f - rename (Equiv.Perm.coxeterGen n i) f :=
    Classical.epsilon_spec (p := fun Q ↦ (X i.succ - X i.castSucc) * Q =
      f - rename (Equiv.Perm.coxeterGen n i) f)
      ⟨-adjacentDemazure k n i f, by
        rw [Equiv.Perm.coxeterGen, ← sub_mul_adjacentDemazure]; ring⟩
  rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero]
  refine mul_left_cancel₀ hd ?_
  rw [mul_add, hspec, mul_zero, Equiv.Perm.coxeterGen, ← sub_mul_adjacentDemazure]
  ring

end MvPolynomial

