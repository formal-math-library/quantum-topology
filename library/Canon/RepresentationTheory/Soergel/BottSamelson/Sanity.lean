import Canon.RepresentationTheory.Soergel.BottSamelson

universe w

namespace CoxeterMatrix.Realization

open Module Polynomial CategoryTheory MonoidalCategory
open scoped TensorProduct
open CoxeterSystem (braidWord alternatingWord)

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

private theorem polyAction_simple_ι (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ ξ - ξ (P.coroot s) • SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

private theorem root_mul_demazureOperator_eq_sub_polyAction (s : B) (f : 𝓡) :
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

private theorem root_mul_eq_zero_of_surjective (s : B) (hs : Function.Surjective (P.root s))
    {g : 𝓡} (hg : SymmetricAlgebra.ι k _ (P.root s) * g = 0) : g = 0 := by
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

private theorem demazureOperator_mul_of_mem (s : B) (hs : Function.Surjective (P.root s)) {f : 𝓡}
    (hf : f ∈ P.invariantSubalgebra cs s) (g : 𝓡) :
    P.demazureOperator s (f * g) = f * P.demazureOperator s g := by
  have hf' : P.polyAction cs (cs.simple s) f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  rw [← sub_eq_zero]
  refine root_mul_eq_zero_of_surjective P s hs ?_
  rw [mul_sub, root_mul_demazureOperator_eq_sub_polyAction P cs, ← mul_assoc, mul_comm _ f,
    mul_assoc, root_mul_demazureOperator_eq_sub_polyAction P cs, map_mul, hf']
  ring

include cs in
/-- `∂_s(α_s) = 2` when `α_s` is surjective. -/
private theorem demazureOperator_root (s : B) (hs : Function.Surjective (P.root s)) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ (P.root s)) = 2 := by
  rw [← sub_eq_zero]
  refine root_mul_eq_zero_of_surjective P s hs ?_
  rw [mul_sub, root_mul_demazureOperator_eq_sub_polyAction P cs, polyAction_simple_ι P cs,
    P.root_coroot, two_smul]
  ring

include cs in
/-- `∂_s(1) = 0` when `α_s` is surjective. -/
private theorem demazureOperator_one (s : B) (hs : Function.Surjective (P.root s)) :
    P.demazureOperator s 1 = 0 := by
  refine root_mul_eq_zero_of_surjective P s hs ?_
  rw [root_mul_demazureOperator_eq_sub_polyAction P cs, map_one, sub_self]

private theorem list_prod_set_succ_of_commute {N : Type*} [Monoid N] (F : N) :
    ∀ (l : List N) (n : ℕ) (hn : n + 1 < l.length), l[n] * F = F * l[n] →
      (l.set (n + 1) (F * l[n + 1])).prod = (l.set n (F * l[n])).prod
  | a :: b :: t, 0, _, hc => by
    simp only [List.set_cons_succ, List.set_cons_zero, List.prod_cons, List.getElem_cons_zero,
      List.getElem_cons_succ] at hc ⊢
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc]
  | a :: l, n + 1, hn, hc => by
    simp only [List.set_cons_succ, List.prod_cons, List.getElem_cons_succ] at hc ⊢
    rw [list_prod_set_succ_of_commute F l n (by simpa using hn) hc]

private theorem bottSamelsonTrace_eq_zero_of_mem (hP : P.IsDemazureSurjective) (x : List B)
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
      Module.End.mul_apply, demazureOperator_mul_of_mem P cs _ (hP _).1 hf]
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

open Classical in
private theorem bottSamelsonTraceQuot_mk (hP : P.IsDemazureSurjective) (x : List B)
    (y : ⨂[k] _ : Fin (x.length + 1), 𝓡) :
    P.bottSamelsonTraceQuot cs x (Ideal.Quotient.mk _ y) = P.bottSamelsonTrace x y := by
  change (if ∀ y ∈ P.bottSamelsonIdeal cs x, P.bottSamelsonTrace x y = 0 then
    (P.bottSamelsonTrace x).toAddMonoidHom else 0) y = _
  rw [if_pos fun y hy ↦ bottSamelsonTrace_eq_zero_of_mem P cs hP x hy]
  rfl

open Classical in
/-- `Tr` descends to `BS(∅)` unconditionally (its ideal is `0`). -/
private theorem bottSamelsonTraceQuot_mk_nil (y : ⨂[k] _ : Fin (([] : List B).length + 1), 𝓡) :
    P.bottSamelsonTraceQuot cs [] (Ideal.Quotient.mk _ y) = P.bottSamelsonTrace [] y := by
  have hI : ∀ z ∈ P.bottSamelsonIdeal cs ([] : List B), P.bottSamelsonTrace [] z = 0 := by
    intro z hz
    have h0 : P.bottSamelsonIdeal cs ([] : List B) = ⊥ :=
      Ideal.span_eq_bot.mpr fun _ ⟨i, _⟩ ↦ i.elim0
    rw [h0, Ideal.mem_bot] at hz
    rw [hz, map_zero]
  change (if ∀ y ∈ P.bottSamelsonIdeal cs [], P.bottSamelsonTrace [] y = 0 then
    (P.bottSamelsonTrace []).toAddMonoidHom else 0) y = _
  rw [if_pos hI]
  rfl

private theorem bottSamelsonTrace_singleton_tprod (s : B) (f : Fin 2 → 𝓡) :
    P.bottSamelsonTrace [s] (PiTensorProduct.tprod k f) = P.demazureOperator s (f 0) * f 1 := by
  rw [bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 1 * P.demazureOperator s (f 0 * 1) = _
  rw [mul_one, mul_comm]

private theorem bottSamelsonTrace_nil_tprod (f : Fin 1 → 𝓡) :
    P.bottSamelsonTrace ([] : List B) (PiTensorProduct.tprod k f) = f 0 := by
  rw [bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change f 0 * 1 = _
  rw [mul_one]

omit [Module.Free k h] [Module.Finite k h] in
private theorem one_mem_range_pow_zero :
    (1 : 𝓡) ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ 0 := by
  rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩

/-- `1 ⊗ 1 ∈ B_s = R ⊗_{R^s} R(1)` has degree `-1`. -/
theorem one_mem_bottSamelsonGrading_singleton (s : B) :
    (1 : P.BottSamelson cs [s]) ∈ P.bottSamelsonGrading cs [s] (-1) := by
  refine AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ one_mem_range_pow_zero, by simp, ?_⟩
  exact (map_one (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s]))).symm

/-- `α_s ⊗ 1 ∈ B_s` has degree `2 - 1 = 1` (`𝔥^*` in degree `2`). -/
theorem root_tmul_mem_bottSamelsonGrading_singleton (s : B) :
    Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])
        (PiTensorProduct.tprod k ![SymmetricAlgebra.ι k _ (P.root s), 1]) ∈
      P.bottSamelsonGrading cs [s] 1 := by
  have h0 : SymmetricAlgebra.ι k _ (P.root s) ∈
      LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  refine AddSubgroup.subset_closure ⟨_, ![1, 0], ?_,
    (by simp [Fin.sum_univ_two] : (2 : ℤ) * ∑ j : Fin 2, ((![1, 0] : Fin 2 → ℕ) j : ℤ) -
      ((1 : ℕ) : ℤ) = 1), rfl⟩
  show ∀ j : Fin 2, _
  exact Fin.forall_fin_two.mpr ⟨h0, one_mem_range_pow_zero⟩

/-- Exclusion: `B_s = R ⊗_{R^s} R(1)` has nothing in degree `0` (every homogeneous generator has
odd degree `2 Σ nⱼ - 1`). -/
theorem bottSamelsonGrading_singleton_zero (s : B) : P.bottSamelsonGrading cs [s] 0 = ⊥ := by
  rw [bottSamelsonGrading, AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨f, n, -, hn, -⟩
  simp only [List.length_singleton, Nat.cast_one] at hn
  omega

/-- Degenerate case: `BS(∅) = R` is unshifted, `1` has degree `0`. -/
theorem one_mem_bottSamelsonGrading_nil :
    (1 : P.BottSamelson cs []) ∈ P.bottSamelsonGrading cs [] 0 := by
  refine AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ one_mem_range_pow_zero, by simp, ?_⟩
  exact (map_one (Ideal.Quotient.mk (P.bottSamelsonIdeal cs []))).symm

/-- Exclusion: `BS(∅) = R` has nothing in degree `1` (every homogeneous generator has even degree
`2 Σ nⱼ`). -/
theorem bottSamelsonGrading_nil_one : P.bottSamelsonGrading cs [] 1 = ⊥ := by
  rw [bottSamelsonGrading, AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨f, n, -, hn, -⟩
  simp only [List.length_nil, Nat.cast_zero, sub_zero] at hn
  omega

/-- For `m(s,r) = 3`, `X_sr = B_s B_r B_s`. -/
theorem braidBottSamelson_of_eq_three (s r : B) (hsr : M r s = 3) :
    P.braidBottSamelson cs s r = P.BottSamelson cs [s, r, s] := by
  show P.BottSamelson cs (alternatingWord r s (M r s)).reverse = _
  rw [hsr]
  rfl

/-- For `m(s,r) = 2`, `X_sr = B_s B_r` (starting with `s`). -/
theorem braidBottSamelson_of_eq_two (s r : B) (hsr : M r s = 2) :
    P.braidBottSamelson cs s r = P.BottSamelson cs [s, r] := by
  show P.BottSamelson cs (alternatingWord r s (M r s)).reverse = _
  rw [hsr]
  rfl

/-- Degenerate case: `m(s,s) = 1`, so `X_ss = B_s`. -/
theorem braidBottSamelson_self (s : B) : P.braidBottSamelson cs s s = P.BottSamelson cs [s] := by
  show P.BottSamelson cs (alternatingWord s s (M s s)).reverse = _
  rw [M.diagonal s]
  rfl

/-- The object `BS(x)(n)` of `SC²` with one summand. -/
def singleSum (x : List B) (n : ℤ) : P.BottSamelsonSum cs := ⟨Unit, fun _ ↦ x, fun _ ↦ n⟩

/-- The empty direct sum, the zero object of `SC²`. -/
def emptySum : P.BottSamelsonSum cs := ⟨Empty, Empty.elim, Empty.elim⟩

/-- Shift convention `B(n)ᵢ = B_{i+n}`: `1 ⊗ 1 ∈ B_s(n)` has degree `-1 - n`. -/
theorem one_mem_grading_singleSum (s : B) (n : ℤ) :
    (1 : (singleSum P cs [s] n).Carrier) ∈ (singleSum P cs [s] n).grading (-1 - n) := by
  rw [BottSamelsonSum.grading, AddSubgroup.mem_pi]
  intro a _
  rw [show (singleSum P cs [s] n).shift a = n from rfl, sub_add_cancel]
  exact one_mem_bottSamelsonGrading_singleton P cs s

/-- Degenerate case: the empty direct sum has exactly one morphism to every object. -/
theorem subsingleton_hom_emptySum (Y : P.BottSamelsonSum cs) :
    Subsingleton (emptySum P cs ⟶ Y) :=
  ⟨fun f g ↦ Subtype.ext (LinearMap.ext fun m ↦ by
    have hm : m = 0 := funext fun a ↦ Empty.elim a
    rw [hm, map_zero, map_zero])⟩

private theorem preReflection_mul_self_A1 {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁` (`W = {1, s}`), so
`R = Sym(𝔥^*) ≅ ℚ[α_s]`. -/
def bsRealA1 : @CoxeterMatrix.Realization _ (CoxeterMatrix.A 1) ℚ ℚ _ _ _
    (@Module.Free.self ℚ (@CommSemiring.toSemiring ℚ (@CommRing.toCommSemiring ℚ Rat.commRing))) _
    where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self_A1 (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The object `B_s(1) ⊕ B_s(-1)` of `SC²` for `A₁` over `ℚ` (realization `bsRealA1`, Coxeter
system `(CoxeterMatrix.A 1).toCoxeterSystem`): two summands indexed by `Bool`, each the
Bott–Samelson bimodule `B_s` of the one-letter expression `s`, shifted by `1` (`true`) and `-1`
(`false`); it is the decomposition `B_s B_s ≅ B_s(1) ⊕ B_s(-1)` in `SC²` (Elias–Khovanov,
*Diagrammatics for Soergel categories*, §2.3, (2.6), p. 10). -/
def bsShiftSumA1 : bsRealA1.BottSamelsonSum (CoxeterMatrix.A 1).toCoxeterSystem where
  ι := Bool
  word _ := [0]
  shift b := if b then 1 else -1

/-- `B_s(1) ⊕ B_s(-1)` has two summands, both `B_s`, with shifts `1` and `-1`. -/
theorem bsShiftSumA1_spec : Fintype.card bsShiftSumA1.ι = 2 ∧ (∀ b, bsShiftSumA1.word b = [0]) ∧
    bsShiftSumA1.shift true = 1 ∧ bsShiftSumA1.shift false = -1 :=
  ⟨rfl, fun _ ↦ rfl, rfl, rfl⟩

/-- Degenerate case: on `BS(∅) = R` the intersection form is multiplication, `⟨f, g⟩ = fg`. -/
theorem intersectionForm_nil (f g : Fin 1 → 𝓡) :
    P.intersectionForm cs [] (Ideal.Quotient.mk _ (PiTensorProduct.tprod k f))
      (Ideal.Quotient.mk _ (PiTensorProduct.tprod k g)) = f 0 * g 0 := by
  show P.bottSamelsonTraceQuot cs []
    (Ideal.Quotient.mk _ (PiTensorProduct.tprod k f * PiTensorProduct.tprod k g)) = _
  rw [PiTensorProduct.tprod_mul_tprod, bottSamelsonTraceQuot_mk_nil, bottSamelsonTrace_nil_tprod,
    Pi.mul_apply]

/-- Exclusion (morphisms of `SC²` preserve the grading): the identity `R → R(1)` is
`R ⊗ R`-linear but not a morphism `BS(∅)(0) ⟶ BS(∅)(1)`, since it sends `1 ∈ R₀` to
`1 ∉ R(1)₀ = R₁ = 0`. -/
theorem id_notMem_homAddSubgroup [Nontrivial k] :
    LinearMap.id ∉
      BottSamelsonSum.homAddSubgroup (singleSum P cs [] 0) (singleSum P cs [] 1) := by
  intro hid
  have h1 : (1 : (singleSum P cs [] 0).Carrier) ∈ (singleSum P cs [] 0).grading 0 := by
    rw [BottSamelsonSum.grading, AddSubgroup.mem_pi]
    intro a _
    exact one_mem_bottSamelsonGrading_nil P cs
  have h2 := hid 0 1 h1
  change (1 : (singleSum P cs [] 1).Carrier) ∈ _ at h2
  rw [BottSamelsonSum.grading, AddSubgroup.mem_pi] at h2
  have h3 := h2 () (Set.mem_univ _)
  change (1 : P.BottSamelson cs []) ∈ P.bottSamelsonGrading cs [] 1 at h3
  rw [bottSamelsonGrading_nil_one, AddSubgroup.mem_bot] at h3
  have h4 := intersectionForm_nil P cs 1 1
  simp only [Pi.one_apply, mul_one] at h4
  have h5 : (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [])
      (PiTensorProduct.tprod k (1 : Fin 1 → 𝓡)) : P.BottSamelson cs []) = 0 := by
    rw [← PiTensorProduct.one_def, map_one]; exact h3
  rw [h5] at h4
  erw [map_zero] at h4
  exact zero_ne_one h4

/-- On `BS(s)`, `⟨1 ⊗ 1, α_s ⊗ 1⟩ = ∂_s(α_s) = 2` (Demazure surjectivity). -/
theorem intersectionForm_singleton_one_root (hP : P.IsDemazureSurjective) (s : B) :
    P.intersectionForm cs [s] 1 (Ideal.Quotient.mk _
      (PiTensorProduct.tprod k ![SymmetricAlgebra.ι k _ (P.root s), 1])) = 2 := by
  show P.bottSamelsonTraceQuot cs [s] (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])
    (1 * PiTensorProduct.tprod k ![SymmetricAlgebra.ι k _ (P.root s), 1])) = 2
  rw [one_mul, bottSamelsonTraceQuot_mk P cs hP, bottSamelsonTrace_singleton_tprod]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one]
  exact demazureOperator_root P cs s (hP s).1

/-- On `BS(s)`, `⟨1 ⊗ 1, 1 ⊗ 1⟩ = ∂_s(1) = 0` (Demazure surjectivity). -/
theorem intersectionForm_singleton_one_one (hP : P.IsDemazureSurjective) (s : B) :
    P.intersectionForm cs [s] 1 1 = 0 := by
  show P.bottSamelsonTraceQuot cs [s] (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s]) (1 * 1)) = 0
  rw [one_mul, bottSamelsonTraceQuot_mk P cs hP, PiTensorProduct.one_def,
    bottSamelsonTrace_singleton_tprod, Pi.one_apply, demazureOperator_one P cs s (hP s).1, zero_mul]

/-- The `R̄ = k`-valued form, `⟨1 ⊗ 1, α_s ⊗ 1⟩‾ = 2` (Demazure surjectivity). -/
theorem intersectionFormBar_singleton_one_root (hP : P.IsDemazureSurjective) (s : B) :
    P.intersectionFormBar cs [s] 1 (Ideal.Quotient.mk _
      (PiTensorProduct.tprod k ![SymmetricAlgebra.ι k _ (P.root s), 1])) = 2 := by
  show SymmetricAlgebra.algebraMapInv (P.intersectionForm cs [s] 1 _) = 2
  rw [intersectionForm_singleton_one_root P cs hP s, map_ofNat]

/-- Agreement: one summand, `⟨b, b'⟩_λ = λ ⟨b, b'⟩`. -/
theorem rescaledIntersectionForm_unique (x : List B) (c : k) (b b' : Unit → P.BottSamelson cs x) :
    P.rescaledIntersectionForm cs (fun _ ↦ x) (fun _ ↦ c) b b' =
      c • P.intersectionForm cs x (b ()) (b' ()) := by
  simp [rescaledIntersectionForm]

/-- One summand indexed by `Fin 1`. -/
private theorem rescaledIntersectionForm_fin_one (x : Fin 1 → List B) (c : Fin 1 → k)
    (b b' : ∀ a, P.BottSamelson cs (x a)) :
    P.rescaledIntersectionForm cs x c b b' = c 0 • P.intersectionForm cs (x 0) (b 0) (b' 0) := by
  simp [rescaledIntersectionForm]

/-- Two summands: `⟨b, b'⟩_λ = λ₀ ⟨b₀, b'₀⟩ + λ₁ ⟨b₁, b'₁⟩`. -/
theorem rescaledIntersectionForm_two (x : Fin 2 → List B) (c : Fin 2 → k)
    (b b' : ∀ a, P.BottSamelson cs (x a)) :
    P.rescaledIntersectionForm cs x c b b' =
      c 0 • P.intersectionForm cs (x 0) (b 0) (b' 0) +
        c 1 • P.intersectionForm cs (x 1) (b 1) (b' 1) := by
  simp [rescaledIntersectionForm, Fin.sum_univ_two]

/-- For `x = s`, the factor is `ρ(α_s^∨)`. -/
theorem rescalingFactor_singleton (ρ : Dual k h) (s : B) :
    P.rescalingFactor cs ρ [s] ⟨0, by simp⟩ = ρ (P.coroot s) := by
  show ρ (P.representation cs (cs.wordProd []) (P.coroot s)) = _
  rw [CoxeterSystem.wordProd_nil, map_one, Module.End.one_apply]

/-- For `x = s t u` at the third letter, `(t s ρ)(α_u^∨) = ρ(s t α_u^∨)`. -/
theorem rescalingFactor_three (ρ : Dual k h) (s t u : B) :
    P.rescalingFactor cs ρ [s, t, u] ⟨2, by simp⟩ =
      ρ (P.representation cs (cs.simple s) (P.representation cs (cs.simple t) (P.coroot u))) := by
  show ρ (P.representation cs (cs.wordProd [s, t]) (P.coroot u)) = _
  rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
    mul_one, map_mul, Module.End.mul_apply]

/-- For `x = s`, `⟨-,-⟩' = ρ(α_s^∨) ⟨-,-⟩_{BS(∅)}`. -/
theorem rescaledFormSum_singleton (ρ : Dual k h) (s : B)
    (b b' : ∀ i : Fin 1, P.BottSamelson cs ([s].eraseIdx i)) :
    P.rescaledFormSum cs ρ [s] b b' = ρ (P.coroot s) • P.intersectionForm cs [] (b 0) (b' 0) := by
  rw [rescaledFormSum]
  refine (rescaledIntersectionForm_fin_one P cs _ _ b b').trans ?_
  rw [← rescalingFactor_singleton P cs ρ s]
  rfl

private theorem length_le_of_bruhatLE {u v : W} (huv : cs.BruhatLE u v) :
    cs.length u ≤ cs.length v := by
  unfold CoxeterSystem.BruhatLE at huv
  induction huv with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

/-- `1 ≤ y` for every `y`: along a reduced word each letter is a simple reflection and raises the
length by one. -/
private theorem one_bruhatLE (y : W) : cs.BruhatLE 1 y := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  induction ω using List.reverseRecOn with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    refine (ih hω').tail ⟨cs.simple i, cs.isReflection_simple i,
      by rw [cs.wordProd_append, cs.wordProd_singleton], ?_⟩
    rw [hω'.eq, hω.eq, List.length_append, List.length_singleton]
    omega

namespace BottSamelsonSanity

/-- `W ∖ W = ∅` is a Bruhat ideal. -/
theorem isBruhatIdeal_compl_univ : cs.IsBruhatIdeal (Set.univ : Set W)ᶜ := by
  intro _ _ _ hx
  simp only [Set.compl_univ, Set.mem_empty_iff_false] at hx

/-- `W ∖ ∅ = W` is a Bruhat ideal. -/
theorem isBruhatIdeal_compl_empty : cs.IsBruhatIdeal (∅ : Set W)ᶜ := by
  intro _ _ _ _
  simp only [Set.compl_empty, Set.mem_univ]

/-- `W` is a Bruhat ideal. -/
theorem isBruhatIdeal_univ : cs.IsBruhatIdeal (Set.univ : Set W) := by
  intro _ _ _ _
  exact Set.mem_univ _

end BottSamelsonSanity

namespace DiagrammaticHeckeModel

variable {P cs} (D : P.DiagrammaticHeckeModel.{_, w} cs)

/-- Degenerate case `J = W`: `LL_∅ = 0`, so `D → D^W` is faithful. -/
theorem cellQuotient_univ_faithful {X Y : D.C} {f g : X ⟶ Y}
    (hfg : (Quotient.functor _ : D.C ⥤
      D.CellQuotient Set.univ
        (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_compl_univ cs)).map f =
      (Quotient.functor _).map g) : f = g := by
  have hI (X Y : D.C) : D.cellularIdeal (Set.univ : Set W)ᶜ
      (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_compl_univ cs) X Y = ⊥ := by
    rw [cellularIdeal, Submodule.span_eq_bot]
    rintro _ ⟨y, -, hy, -⟩
    exact absurd (Set.mem_univ _) hy
  rw [Quotient.functor_map_eq_iff] at hfg
  have h' : f - g ∈ D.cellularIdeal (Set.univ : Set W)ᶜ
      (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_compl_univ cs) X Y := hfg
  rwa [hI, Submodule.mem_bot, sub_eq_zero] at h'

/-- Degenerate case `J = ∅`: every morphism factors through `B_∅ = 𝟙` modulo `LL_W`, so
`id_𝟙 = 0` in `D^∅`. -/
theorem cellQuotient_empty_id_unit :
    (Quotient.functor _ : D.C ⥤ D.CellQuotient ∅
      (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_compl_empty cs)).map
      (𝟙 (𝟙_ D.C)) = (Quotient.functor _).map 0 := by
  rw [Quotient.functor_map_eq_iff]
  show 𝟙 _ - 0 ∈ D.cellularIdeal (∅ : Set W)ᶜ _ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨[], by simp [CoxeterSystem.IsReduced], by simp, 𝟙 _, 𝟙 _,
    (Category.id_comp _).symm⟩

/-- Characterisation: for a coideal `J`, a morphism factoring through `B_y`, `y` reduced and
`y ∉ J`, vanishes in `D^J`. -/
theorem cellQuotient_factor_eq_zero (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) {X Y : D.C}
    (y : List B) (hy : cs.IsReduced y)
    (hyJ : cs.wordProd y ∉ J) (a : X ⟶ (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C))
    (b : (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C) ⟶ Y) :
    (Quotient.functor _ : D.C ⥤ D.CellQuotient J hJ).map (a ≫ b) =
      (Quotient.functor _).map 0 := by
  rw [Quotient.functor_map_eq_iff]
  show a ≫ b - 0 ∈ D.cellularIdeal Jᶜ hJ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨y, hy, hyJ, a, b, rfl⟩

/-- In `D^{≥s}` (`s` simple) `id_𝟙 = 0`: `1 ≱ s`, so `B_∅ = 𝟙` is killed. -/
theorem quotientGE_simple_id_unit (s : B) :
    (Quotient.functor _ : D.C ⥤ D.QuotientGE (cs.simple s)).map (𝟙 (𝟙_ D.C)) =
      (Quotient.functor _).map 0 := by
  have hnot : ¬ cs.BruhatLE (cs.simple s) 1 := fun hle ↦ by
    have := length_le_of_bruhatLE cs hle
    rw [cs.length_simple, cs.length_one] at this
    omega
  rw [Quotient.functor_map_eq_iff]
  show 𝟙 _ - 0 ∈ D.cellularIdeal _ _ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨[], by simp [CoxeterSystem.IsReduced], by simpa using hnot, 𝟙 _,
    𝟙 _, (Category.id_comp _).symm⟩

/-- Characterisation: in `D^{≥w}` a morphism factoring through `B_y`, `y` reduced and `y ≱ w`,
vanishes. -/
theorem quotientGE_factor_eq_zero (x : W) {X Y : D.C} (y : List B) (hy : cs.IsReduced y)
    (hxy : ¬ cs.BruhatLE x (cs.wordProd y)) (a : X ⟶ (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C))
    (b : (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C) ⟶ Y) :
    (Quotient.functor _ : D.C ⥤ D.QuotientGE x).map (a ≫ b) = (Quotient.functor _).map 0 := by
  rw [Quotient.functor_map_eq_iff]
  show a ≫ b - 0 ∈ D.cellularIdeal _ _ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨y, hy, hxy, a, b, rfl⟩

/-- Degenerate case `w = 1`: every `y` satisfies `1 ≤ y`, so `LL_∅ = 0`, `D^{≥1} = D` and
`D → D^{≥1}` is faithful. -/
theorem quotientGE_one_faithful {X Y : D.C} {f g : X ⟶ Y}
    (hfg : (Quotient.functor _ : D.C ⥤ D.QuotientGE 1).map f = (Quotient.functor _).map g) :
    f = g := by
  have hI (X Y : D.C) :
      D.cellularIdeal {y | cs.BruhatLE 1 y}ᶜ (isBruhatIdeal_compl_ge cs 1) X Y = ⊥ := by
    rw [cellularIdeal, Submodule.span_eq_bot]
    rintro _ ⟨y, -, hy, -⟩
    exact absurd (one_bruhatLE cs _) hy
  rw [Quotient.functor_map_eq_iff] at hfg
  have h' : f - g ∈ D.cellularIdeal {y | cs.BruhatLE 1 y}ᶜ (isBruhatIdeal_compl_ge cs 1) X Y :=
    hfg
  rwa [hI, Submodule.mem_bot, sub_eq_zero] at h'

/-- Degenerate case `I = W`: `id_𝟙` factors through `B_∅` (`1 ∈ W`), so lies in `LL_W`. -/
theorem id_unit_mem_cellularIdeal_univ :
    𝟙 (𝟙_ D.C) ∈
      D.cellularIdeal Set.univ (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_univ cs)
        _ _ :=
  Submodule.subset_span ⟨[], by simp [CoxeterSystem.IsReduced], Set.mem_univ _, 𝟙 _, 𝟙 _,
    (Category.id_comp _).symm⟩

/-- Degenerate case `J = ∅` of the relation: `id_𝟙 ~ 0` in `D^∅`. -/
theorem cellRel_empty_id_unit :
    D.cellRel ∅ (CoxeterMatrix.Realization.BottSamelsonSanity.isBruhatIdeal_compl_empty cs)
      (𝟙 (𝟙_ D.C)) 0 := by
  change 𝟙 _ - 0 ∈ D.cellularIdeal (∅ : Set W)ᶜ _ _ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨[], by simp [CoxeterSystem.IsReduced],
    by simp only [CoxeterSystem.wordProd_nil, Set.compl_empty, Set.mem_univ], 𝟙 _, 𝟙 _,
    (Category.id_comp _).symm⟩

/-- `D^J` is Mathlib's quotient category by the relation `cellRel`. -/
theorem cellQuotient_eq_quotient (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) :
    D.CellQuotient J hJ = CategoryTheory.Quotient (D.cellRel J hJ) := rfl

/-- `LL_I` is the `k`-span (Mathlib's `Submodule.span`) of the morphisms factoring through some
`B_y`, `y` reduced with `y ∈ I`. -/
theorem cellularIdeal_eq_span (I : Set W) (hI : cs.IsBruhatIdeal I) (X Y : D.C) :
    D.cellularIdeal I hI X Y = Submodule.span k {φ | ∃ y : List B, cs.IsReduced y ∧
      cs.wordProd y ∈ I ∧ ∃ (a : X ⟶ (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C)) (b : _ ⟶ Y),
        φ = a ≫ b} := rfl

/-- The coideal clause: `{y | s ≤ y}` (`s` simple) is a coideal, while `W ∖ {s}` is none
(`W ∖ (W ∖ {s}) = {s}` and `1 ≤ s`, `1 ∉ {s}`), so `D^{W ∖ {s}}` is not formed. -/
theorem coideal_ge_simple_not_compl_simple (s : B) :
    cs.IsBruhatIdeal {y | cs.BruhatLE (cs.simple s) y}ᶜ ∧
      ¬ cs.IsBruhatIdeal ({cs.simple s}ᶜ : Set W)ᶜ := by
  refine ⟨isBruhatIdeal_compl_ge cs _, ?_⟩
  rw [compl_compl]
  intro hI
  have h1 : (1 : W) = cs.simple s :=
    hI (Relation.ReflTransGen.single ⟨cs.simple s, cs.isReflection_simple s, by simp,
      by simp [cs.length_simple]⟩) rfl
  simpa [cs.length_simple] using congrArg cs.length h1

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization
