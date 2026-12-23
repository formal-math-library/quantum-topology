import Canon.RepresentationTheory.Soergel.HodgeTheory.Lefschetz
import Mathlib.Algebra.DualNumber
import Canon.RepresentationTheory.Soergel.Demazure.Sanity
import Canon.RepresentationTheory.Soergel.HodgeTheory.BottSamelson.Sanity

open Module CategoryTheory
open scoped TensorProduct

namespace CoxeterMatrix.Realization

private theorem preReflection_mul_self_A1R {x : ℝ} {f : Dual ℝ ℝ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℝ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁` over `ℝ`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℝ ℝ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self_A1R (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- On `A₁` with `α_s^∨ = 1`, `ρ = id` (`ρ(α_s^∨) = 1 > 0`) is strictly dominant.
Catalogue: rt-def-fixed-degree-two-element-rho. -/
theorem isStrictlyDominant_realA1_id : realA1.IsStrictlyDominant (LinearMap.id : Dual ℝ ℝ) :=
  fun _ ↦ show (0 : ℝ) < 1 from one_pos

/-- Non-instance: `ρ = 0` is not strictly dominant (it vanishes on `α_s^∨`).
Catalogue: rt-def-fixed-degree-two-element-rho. -/
theorem not_isStrictlyDominant_realA1_zero : ¬ realA1.IsStrictlyDominant (0 : Dual ℝ ℝ) :=
  fun hρ ↦ lt_irrefl (0 : ℝ) (hρ 0)

/-- Non-instance: `ρ = -id` (`ρ(α_s^∨) = -1`, antidominant) is not strictly dominant.
Catalogue: rt-def-fixed-degree-two-element-rho. -/
theorem not_isStrictlyDominant_realA1_neg :
    ¬ realA1.IsStrictlyDominant (-LinearMap.id : Dual ℝ ℝ) :=
  fun hρ ↦ by
    have h := hρ 0
    change (0 : ℝ) < -1 at h
    norm_num at h

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- `ρ · -` on `X̄` is the left action of `ρ ⊗ 1 ∈ R ⊗ R` (not the right action `1 ⊗ ρ`).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem lefschetzOperator_mk (X : P.BottSamelsonSum cs) (ρ : Dual k h) (b : X.Carrier) :
    X.lefschetzOperator ρ (X.rightPositive.mkQ b) = X.rightPositive.mkQ (fun a ↦
      (SymmetricAlgebra.ι k (Dual k h) ρ ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h))) • b a) := by
  change Submodule.Quotient.mk ((fun a ↦ P.bottSamelsonSingle cs (X.word a) 0
    (SymmetricAlgebra.ι k (Dual k h) ρ)) * b) = Submodule.Quotient.mk _
  refine congrArg Submodule.Quotient.mk (funext fun a ↦ ?_)
  change P.bottSamelsonSingle cs (X.word a) 0 (SymmetricAlgebra.ι k (Dual k h) ρ) * b a =
    @HMul.hMul (P.BottSamelson cs (X.word a)) (P.BottSamelson cs (X.word a))
      (P.BottSamelson cs (X.word a)) _ (Ideal.Quotient.mk _ (Algebra.TensorProduct.productMap _ _
        (SymmetricAlgebra.ι k (Dual k h) ρ ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h))))) (b a)
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  rfl

/-- `barMul` is additive and `k`-linear in the multiplier.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barMul_add_smul (X : P.BottSamelsonSum cs) (c c' : X.Carrier) (r : k) :
    X.barMul (c + r • c') = X.barMul c + r • X.barMul c' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun b ↦ ?_)
  change X.rightPositive.mkQ ((c + r • c') * b) =
    X.rightPositive.mkQ (c * b) + r • X.rightPositive.mkQ (c' * b)
  rw [add_mul, smul_mul_assoc, map_add, map_smul]

/-- `barMul 0 = 0`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barMul_zero (X : P.BottSamelsonSum cs) : X.barMul 0 = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun b ↦ ?_)
  change X.rightPositive.mkQ (0 * b) = 0
  rw [zero_mul, map_zero]

/-- `L_ζ` on `B̄S(x̲s)` is the descent of multiplication by
`ρ ⊗ 1 ⊗ ⋯ ⊗ 1 + ζ (1 ⊗ ⋯ ⊗ ρ ⊗ 1)` on `BS(x̲s)`.
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_mk (ρ : Dual k h) (ζ : k) (x : List B) (s : B)
    (b : (P.bottSamelsonObj cs (x ++ [s])).Carrier) :
    P.deformedLefschetzOperator cs ρ ζ x s ((P.bottSamelsonObj cs (x ++ [s])).rightPositive.mkQ b) =
      (P.bottSamelsonObj cs (x ++ [s])).rightPositive.mkQ (P.deformedLefschetzMul cs ρ ζ x s b) :=
  rfl

/-- `L_ζ = ρ · - + ζ (ρ in the factor ℓ(x̲))` on `B̄S(x̲s)`.
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_eq (ρ : Dual k h) (ζ : k) (x : List B) (s : B) :
    P.deformedLefschetzOperator cs ρ ζ x s =
      (P.bottSamelsonObj cs (x ++ [s])).lefschetzOperator ρ + ζ • (P.bottSamelsonObj cs
        (x ++ [s])).barMul fun _ ↦ P.bottSamelsonSingle cs (x ++ [s])
          ⟨x.length, by simp only [List.length_append, List.length_singleton]; omega⟩
          (SymmetricAlgebra.ι k (Dual k h) ρ) :=
  barMul_add_smul _ _ _ _ _ _

/-- `L_0 = ρ · -`: the deformation starts at the Lefschetz operator of `BS(x̲s)`.
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_zero (ρ : Dual k h) (x : List B) (s : B) :
    P.deformedLefschetzOperator cs ρ 0 x s =
      (P.bottSamelsonObj cs (x ++ [s])).lefschetzOperator ρ := by
  rw [deformedLefschetzOperator_eq, zero_smul, add_zero]

/-- Degenerate case `x̲ = ∅`: on `R B_s = B_s`, `id_R ⊗ (ζρ · -)` is left multiplication by `ζρ`,
so `L_ζ = (1 + ζ) ρ · -` (`ζρ` acts on the left of `B_s`, not on its right).
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_nil (ρ : Dual k h) (ζ : k) (s : B) :
    P.deformedLefschetzOperator cs ρ ζ [] s =
      (1 + ζ) • (P.bottSamelsonObj cs ([] ++ [s])).lefschetzOperator ρ := by
  rw [deformedLefschetzOperator_eq, add_smul, one_smul]
  rfl

/-- `1 ⊗ ⋯ ⊗ 0 ⊗ ⋯ ⊗ 1 = 0`. -/
theorem bottSamelsonSingle_zero (w : List B) (i : Fin (w.length + 1)) :
    P.bottSamelsonSingle cs w i 0 = 0 := by
  rw [bottSamelsonSingle, map_zero, map_zero]
  rfl

/-- `ρ · - = 0` for `ρ = 0`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem lefschetzOperator_zero_left (X : P.BottSamelsonSum cs) : X.lefschetzOperator 0 = 0 := by
  have h0 : (fun a ↦ P.bottSamelsonSingle cs (X.word a) 0
      (SymmetricAlgebra.ι k (Dual k h) 0) : X.Carrier) = 0 :=
    funext fun a ↦ by rw [LinearMap.map_zero, bottSamelsonSingle_zero]; rfl
  rw [BottSamelsonSum.lefschetzOperator, h0]
  exact barMul_zero P cs X

/-- `L_ζ = 0` for `ρ = 0`.
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_zero_left (ζ : k) (x : List B) (s : B) :
    P.deformedLefschetzOperator cs 0 ζ x s = 0 := by
  have h0 : P.deformedLefschetzElement cs 0 ζ x s = 0 := by
    rw [deformedLefschetzElement, LinearMap.map_zero, bottSamelsonSingle_zero,
      bottSamelsonSingle_zero, smul_zero, add_zero]
  rw [deformedLefschetzOperator, h0]
  exact barMul_zero P cs _

/-- On `RB_s` the deformation `ζ = -1` kills `L_ζ = (1 + ζ) ρ`.
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_nil_neg_one (ρ : Dual k h) (s : B) :
    P.deformedLefschetzOperator cs ρ (-1) [] s = 0 := by
  rw [deformedLefschetzOperator_nil, add_neg_cancel, zero_smul]

/-- `b ↦ b ⊗ 1` keeps each tensor factor: `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` (factor `j`) goes to the same
element of `BS(x̲s)` (factor `j`).
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem bottSamelsonAppend_single (x : List B) (s : B) (j : Fin (x.length + 1))
    (f : SymmetricAlgebra k (Dual k h)) :
    P.bottSamelsonAppend cs x s (P.bottSamelsonSingle cs x j f) =
      P.bottSamelsonSingle cs (x ++ [s])
        ⟨j, by simp only [List.length_append, List.length_singleton]; omega⟩ f := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod k _) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single j (fun i _ hi ↦ by
      erw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi,
        map_one]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  erw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  rfl

/-- Degenerate case: the zero projector gives the zero summand `B_xB_s = 0`.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem tensorSimpleSummand_zero (x : List B) (s : B) :
    P.tensorSimpleSummand cs x s 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact funext fun _ ↦ map_zero _

/-- `1 ⊗ 1 ∈ B_xB_s` for the identity projector.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem one_mem_tensorSimpleSummand_id (x : List B) (s : B) :
    (1 : (P.bottSamelsonObj cs (x ++ [s])).Carrier) ∈ P.tensorSimpleSummand cs x s (𝟙 _) :=
  Submodule.subset_span ⟨1, ⟨1, rfl⟩, funext fun _ ↦ map_one _⟩

/-- `1 = 1 ⊗ ⋯ ⊗ 1 ∈ BS(x̲)` has degree `-ℓ(x̲)`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem one_mem_bottSamelsonGrading (x : List B) :
    (1 : P.BottSamelson cs x) ∈ P.bottSamelsonGrading cs x (-x.length) := by
  refine AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ ?_, ?_, ?_⟩
  · rw [Pi.zero_apply, pow_zero, Pi.one_apply]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  · simp only [Pi.zero_apply, CharP.cast_eq_zero, Finset.sum_const_zero, mul_zero, zero_sub]
  · rw [← PiTensorProduct.one_def, map_one]
    rfl

/-- `1 ∈ BS(x̲)`, as an element of `bottSamelsonObj x̲`, has degree `-ℓ(x̲)`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem one_mem_grading_bottSamelsonObj (x : List B) :
    (1 : (P.bottSamelsonObj cs x).Carrier) ∈ (P.bottSamelsonObj cs x).grading (-x.length) :=
  fun _ _ ↦ by
    change (1 : P.BottSamelson cs x) ∈ P.bottSamelsonGrading cs x (-x.length + 0)
    rw [add_zero]
    exact P.one_mem_bottSamelsonGrading cs x

/-- At `i = 0` the Lefschetz form is the induced intersection form itself (`ρ^0 = id`).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem lefschetzFormSummand_zero (X : P.BottSamelsonSum cs) (ρ : Dual k h) (c : X.ι → k)
    (N : Set X.Carrier) (p q : X.barGrading N (-((0 : ℕ) : ℤ))) :
    X.lefschetzFormSummand ρ c N 0 p q = X.barIntersectionForm c p q := by
  rw [BottSamelsonSum.lefschetzFormSummand, LinearMap.BilinForm.lefschetzForm,
    LinearMap.BilinForm.restrict, LinearMap.domRestrict₁₂_apply, LinearMap.compl₂_apply,
    pow_zero, Module.End.one_apply]

/-- When `Σₐ λₐ Tr_R(bₐ b'ₐ)` factors through `X̄`, the induced form takes its values:
`⟨p̄, q̄⟩ = Σₐ λₐ Tr_R(pₐ qₐ)`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barIntersectionForm_mk (X : P.BottSamelsonSum cs) (c : X.ι → k)
    (hφ : ∃ F : LinearMap.BilinForm k X.Bar, ∀ p q, F (X.rightPositive.mkQ p)
      (X.rightPositive.mkQ q) = SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs
        X.word c p q)) (p q : X.Carrier) :
    X.barIntersectionForm c (X.rightPositive.mkQ p) (X.rightPositive.mkQ q) =
      SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs X.word c p q) := by
  rw [BottSamelsonSum.barIntersectionForm, dif_pos hφ]
  exact hφ.choose_spec p q

/-- `ρ` is self-adjoint for the descended form: `⟨ρ p, q⟩ = ⟨p, ρ q⟩`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barIntersectionForm_lefschetzOperator (X : P.BottSamelsonSum cs) (c : X.ι → k)
    (hφ : ∃ F : LinearMap.BilinForm k X.Bar, ∀ p q, F (X.rightPositive.mkQ p)
      (X.rightPositive.mkQ q) = SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs
        X.word c p q)) (ρ : Dual k h) (p q : X.Bar) :
    X.barIntersectionForm c (X.lefschetzOperator ρ p) q =
      X.barIntersectionForm c p (X.lefschetzOperator ρ q) := by
  obtain ⟨p, rfl⟩ := X.rightPositive.mkQ_surjective p
  obtain ⟨q, rfl⟩ := X.rightPositive.mkQ_surjective q
  change X.barIntersectionForm c (X.rightPositive.mkQ (_ * p)) (X.rightPositive.mkQ q) =
    X.barIntersectionForm c (X.rightPositive.mkQ p) (X.rightPositive.mkQ (_ * q))
  rw [barIntersectionForm_mk P cs X c hφ, barIntersectionForm_mk P cs X c hφ]
  congr 1
  simp only [rescaledIntersectionForm, intersectionForm, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.smul_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, mul_left_comm (p a)]

/-- The constant term `BS(∅) = R → k` (`BS(∅)` has no relations).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
noncomputable def constantTermNil : P.BottSamelson cs [] →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k _ k).compLinearMap fun _ ↦
      (SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply, AlgHom.toLinearMap_apply,
      map_one, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one])
    (fun a b ↦ by simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply,
      AlgHom.toLinearMap_apply, map_mul, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_mul_distrib]))
    fun a ha ↦ by
      obtain rfl : a = 0 := (Submodule.mem_bot _).1 ((Ideal.span_le.2 (by
        rintro _ ⟨i, -⟩
        exact i.elim0) : P.bottSamelsonIdeal cs [] ≤ ⊥) ha)
      exact map_zero _

theorem constantTermNil_single (i : Fin ([].length + 1)) (f : SymmetricAlgebra k (Dual k h)) :
    P.constantTermNil cs (P.bottSamelsonSingle cs [] i f) = SymmetricAlgebra.algebraMapInv f := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod k _) = _
  erw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single i (fun j _ hj ↦ by
      erw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj,
        map_one]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  erw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

theorem algebraMapInv_bottSamelsonTraceQuot_nil (b : P.BottSamelson cs []) :
    SymmetricAlgebra.algebraMapInv (P.bottSamelsonTraceQuot cs [] b) = P.constantTermNil cs b := by
  classical
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hI : ∀ y ∈ P.bottSamelsonIdeal cs [], P.bottSamelsonTrace [] y = 0 := fun y hy ↦ by
    obtain rfl : y = 0 := (Submodule.mem_bot _).1 ((Ideal.span_le.2 (by
      rintro _ ⟨i, -⟩
      exact i.elim0) : P.bottSamelsonIdeal cs [] ≤ ⊥) hy)
    exact map_zero _
  change SymmetricAlgebra.algebraMapInv ((if ∀ y ∈ P.bottSamelsonIdeal cs [],
    P.bottSamelsonTrace [] y = 0 then (P.bottSamelsonTrace []).toAddMonoidHom else 0) y) = _
  rw [if_pos hI]
  change (SymmetricAlgebra.algebraMapInv.toLinearMap ∘ₗ P.bottSamelsonTrace []) y =
    PiTensorProduct.lift _ y
  congr 1
  refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
  simp only [List.length_nil, Nat.reduceAdd, bottSamelsonTrace, Fin.revPerm, Fin.getElem_fin,
    LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
    Function.comp_apply, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.domDomCongr_apply, Function.Involutive.coe_toPerm,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, Fin.isValue, Fin.rev_zero, Fin.last_zero,
    Fin.cases_zero, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    LinearMap.applyₗ_apply_apply, LinearMap.mul_apply_apply, AlgHom.toLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton]

/-- On one summand the rescaled form is `⟨p, q⟩_λ = λ Tr(p q)`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem rescaledIntersectionForm_bottSamelsonObj (x : List B)
    (c : (P.bottSamelsonObj cs x).ι → k) (p q : (P.bottSamelsonObj cs x).Carrier) :
    P.rescaledIntersectionForm cs (P.bottSamelsonObj cs x).word c p q =
      c () • P.bottSamelsonTraceQuot cs x (p () * q ()) := by
  have : Unique (P.bottSamelsonObj cs x).ι := inferInstanceAs (Unique Unit)
  simp only [rescaledIntersectionForm, intersectionForm, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.smul_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply]
  exact Fintype.sum_unique _

/-- The descent hypothesis of `barIntersectionForm` holds for `BS(∅) = R`:
`Tr_R(p q) = p(0) q(0)` factors through `R̄ = R / R₊ = k`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barIntersectionForm_descends_nil (c : (P.bottSamelsonObj cs []).ι → k) :
    ∃ F : LinearMap.BilinForm k (P.bottSamelsonObj cs []).Bar, ∀ p q,
      F ((P.bottSamelsonObj cs []).rightPositive.mkQ p)
        ((P.bottSamelsonObj cs []).rightPositive.mkQ q) =
      SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs
        (P.bottSamelsonObj cs []).word c p q) := by
  let ε₀ : (P.bottSamelsonObj cs []).Carrier →ₗ[k] k :=
    { toFun := fun b ↦ P.constantTermNil cs (b ())
      map_add' := fun b b' ↦ map_add (P.constantTermNil cs) (b ()) (b' ())
      map_smul' := fun r b ↦ map_smul (P.constantTermNil cs) r (b ()) }
  let ε : (P.bottSamelsonObj cs []).Bar →ₗ[k] k :=
    (P.bottSamelsonObj cs []).rightPositive.liftQ ε₀ fun b hb ↦ by
        have hb' := (Submodule.mem_pi.1 hb) () trivial
        refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker (P.constantTermNil cs).toRingHom) hb'
        rintro _ ⟨ξ, rfl⟩
        exact (P.constantTermNil_single cs _ _).trans (SymmetricAlgebra.algebraMapInv_ι ξ)
  refine ⟨c () • (LinearMap.mul k k).compl₁₂ ε ε, fun p q ↦ ?_⟩
  rw [rescaledIntersectionForm_bottSamelsonObj, map_smul]
  exact congrArg (c () • ·) ((P.algebraMapInv_bottSamelsonTraceQuot_nil cs (p () * q ())).trans
    (map_mul _ _ _)).symm

/-- Test (computed value): on `B̄S(∅) = k` the descended form is `⟨1̄, 1̄⟩_λ = λ`.
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem barIntersectionForm_nil_one (c : (P.bottSamelsonObj cs []).ι → k) :
    (P.bottSamelsonObj cs []).barIntersectionForm c ((P.bottSamelsonObj cs []).rightPositive.mkQ 1)
      ((P.bottSamelsonObj cs []).rightPositive.mkQ 1) = c () := by
  rw [barIntersectionForm_mk P cs _ c (P.barIntersectionForm_descends_nil cs c),
    rescaledIntersectionForm_bottSamelsonObj]
  change SymmetricAlgebra.algebraMapInv (c () • P.bottSamelsonTraceQuot cs [] (1 * 1)) = c ()
  rw [map_smul, algebraMapInv_bottSamelsonTraceQuot_nil, mul_one, map_one, smul_eq_mul, mul_one]

omit [Module.Free k h] [Module.Finite k h] in
/-- On `R^{⊗1}` a pure tensor is its only factor, placed in the factor `0`. -/
theorem tprod_nil_eq_single (f : Fin (([] : List B).length + 1) → SymmetricAlgebra k (Dual k h)) :
    PiTensorProduct.tprod k f =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ SymmetricAlgebra k (Dual k h)) 0
        (f 0) := by
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  congr 1
  funext j
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  rw [Pi.mulSingle_eq_same]

/-- `f - f(0) ∈ R₊` in `BS(∅) = R`: `f ∈ R` and its constant term differ by an element of the ideal
generated by `𝔥^*`. -/
theorem bottSamelsonSingle_nil_sub_mem (f : SymmetricAlgebra k (Dual k h)) :
    P.bottSamelsonSingle cs [] 0 f - algebraMap k _ (SymmetricAlgebra.algebraMapInv f) ∈
      Ideal.span (Set.range fun ξ : Dual k h ↦
        P.bottSamelsonSingle cs [] (Fin.last _) (SymmetricAlgebra.ι k (Dual k h) ξ)) := by
  let g : SymmetricAlgebra k (Dual k h) →ₐ[k] P.BottSamelson cs [] :=
    (Ideal.Quotient.mkₐ k _).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ _) 0)
  change g f - _ ∈ _
  induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | ι ξ =>
    rw [SymmetricAlgebra.algebraMapInv_ι, map_zero, sub_zero]
    exact Ideal.subset_span ⟨ξ, rfl⟩
  | mul a b ha hb =>
    have e : g (a * b) - algebraMap k _ (SymmetricAlgebra.algebraMapInv (a * b)) =
        (g a - algebraMap k _ (SymmetricAlgebra.algebraMapInv a)) * g b +
          algebraMap k _ (SymmetricAlgebra.algebraMapInv a) *
            (g b - algebraMap k _ (SymmetricAlgebra.algebraMapInv b)) := by
      rw [map_mul, map_mul, map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  | add a b ha hb =>
    have e : g (a + b) - algebraMap k _ (SymmetricAlgebra.algebraMapInv (a + b)) =
        (g a - algebraMap k _ (SymmetricAlgebra.algebraMapInv a)) +
          (g b - algebraMap k _ (SymmetricAlgebra.algebraMapInv b)) := by
      rw [map_add, map_add, map_add]; ring
    rw [e]
    exact add_mem ha hb

/-- Every `b ∈ BS(∅)` differs from its constant term by an element of `R₊ = 𝔥^* R`. -/
theorem bottSamelson_nil_sub_mem (b : P.BottSamelson cs []) :
    b - algebraMap k _ (P.constantTermNil cs b) ∈ Ideal.span (Set.range fun ξ : Dual k h ↦
      P.bottSamelsonSingle cs [] (Fin.last _) (SymmetricAlgebra.ι k (Dual k h) ξ)) := by
  let Φ : P.BottSamelson cs [] →ₗ[k] P.BottSamelson cs [] :=
    LinearMap.id - Algebra.linearMap k _ ∘ₗ (P.constantTermNil cs).toLinearMap
  let ψ : (⨂[k] _ : Fin (([] : List B).length + 1), SymmetricAlgebra k (Dual k h)) →ₗ[k]
      P.BottSamelson cs [] := Φ ∘ₗ (Ideal.Quotient.mkₐ k (P.bottSamelsonIdeal cs [])).toLinearMap
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (P.bottSamelsonIdeal cs []) b
  change ψ y ∈ _
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul]
    refine Submodule.smul_of_tower_mem _ r ?_
    have e : ψ (PiTensorProduct.tprod k f) = Φ (P.bottSamelsonSingle cs [] 0 (f 0)) := by
      change Φ (Ideal.Quotient.mkₐ k _ (PiTensorProduct.tprod k f)) = _
      rw [tprod_nil_eq_single]
      rfl
    rw [e]
    change P.bottSamelsonSingle cs [] 0 (f 0) - algebraMap k _
      (P.constantTermNil cs (P.bottSamelsonSingle cs [] 0 (f 0))) ∈ _
    rw [P.constantTermNil_single cs]
    exact P.bottSamelsonSingle_nil_sub_mem cs (f 0)
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- `B̄S(∅) = k · 1̄`: the class of `b` is its constant term times `1̄`. -/
theorem mkQ_nil_eq_smul (b : (P.bottSamelsonObj cs []).Carrier) :
    (P.bottSamelsonObj cs []).rightPositive.mkQ b =
      P.constantTermNil cs (b ()) • (P.bottSamelsonObj cs []).rightPositive.mkQ 1 := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_pi.2 fun a _ ↦ ?_
  cases a
  have := P.bottSamelson_nil_sub_mem cs (b ())
  rw [Algebra.algebraMap_eq_smul_one] at this
  exact this

/-- The constant term vanishes on `BS(∅)_i = R_i`, `i ≠ 0`. -/
theorem constantTermNil_eq_zero_of_mem_grading {i : ℤ} (hi : i ≠ 0) {b : P.BottSamelson cs []}
    (hb : b ∈ P.bottSamelsonGrading cs [] i) : P.constantTermNil cs b = 0 := by
  induction hb using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨f, n, hf, hn, rfl⟩ := hb
    have hn0 : n 0 ≠ 0 := fun h0 ↦ hi (by
      rw [← hn]
      change 2 * ∑ j : Fin 1, (n j : ℤ) - ((0 : ℕ) : ℤ) = 0
      rw [Fin.sum_univ_one, h0, Nat.cast_zero, mul_zero, sub_zero])
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hf0 := hf 0
    rw [hm, pow_succ'] at hf0
    rw [tprod_nil_eq_single]
    change P.constantTermNil cs (P.bottSamelsonSingle cs [] 0 (f 0)) = 0
    rw [P.constantTermNil_single cs]
    refine Submodule.mul_induction_on hf0 (fun a ha c _ ↦ ?_) (fun a c ha hc ↦ ?_)
    · obtain ⟨ξ, rfl⟩ := ha
      rw [map_mul, SymmetricAlgebra.algebraMapInv_ι, zero_mul]
    · rw [map_add, ha, hc, add_zero]
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | neg _ _ h => rw [map_neg, h, neg_zero]

/-- `B̄^i = 0` for `i ≠ 0` for every summand `B = N ⊂ BS(∅)`: `R_i ⊂ R₊` for `i > 0`, `R_i = 0` for
`i < 0`.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem barGrading_nil_eq_bot (N : Set (P.bottSamelsonObj cs []).Carrier) {i : ℤ} (hi : i ≠ 0) :
    (P.bottSamelsonObj cs []).barGrading N i = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨b, ⟨-, hb⟩, rfl⟩
  have hb' := (AddSubgroup.mem_pi _).1 hb () trivial
  rw [P.mkQ_nil_eq_smul cs b, P.constantTermNil_eq_zero_of_mem_grading cs (i := i + 0)
    (by rwa [add_zero]) hb', zero_smul]

/-- Every operator is hard Lefschetz on a summand of `B̄S(∅)`, which lives in degree `0`.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem isHardLefschetz_nil (L : Module.End k (P.bottSamelsonObj cs []).Bar)
    (N : Set (P.bottSamelsonObj cs []).Carrier) :
    L.IsHardLefschetz ((P.bottSamelsonObj cs []).barGrading N) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, Module.End.one_eq_id, LinearMap.id_coe, Nat.cast_zero, neg_zero]
    exact Set.bijOn_id _
  · rw [P.barGrading_nil_eq_bot cs N (i := -(i : ℤ)) (by omega),
      P.barGrading_nil_eq_bot cs N (i := (i : ℤ)) (by omega), Submodule.bot_coe]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, fun y hy ↦ ⟨0, rfl, ?_⟩⟩
    · rw [Set.mem_singleton_iff.1 hx, map_zero]; rfl
    · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
    · rw [Set.mem_singleton_iff.1 hy, map_zero]

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `Tr` is right `R`-linear on `R^{⊗(m+1)}`: `Tr(y (1 ⊗ ⋯ ⊗ 1 ⊗ f)) = Tr(y) f`. -/
theorem bottSamelsonTrace_mul_single_last (x : List B) (y : ⨂[k] _ : Fin (x.length + 1), 𝓡)
    (f : 𝓡) :
    P.bottSamelsonTrace x (y * PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡)
      (Fin.last _) f) = P.bottSamelsonTrace x y * f := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (x.length + 1) → 𝓡 →ₗ[k] Module.End k 𝓡, φ = fun q ↦ Fin.cases
      (motive := fun _ ↦ 𝓡 →ₗ[k] Module.End k 𝓡) (LinearMap.mul k 𝓡)
      (fun i ↦ (LinearMap.mul k 𝓡).compl₂ (P.demazureOperator x[i])) q := ⟨_, rfl⟩
  have htr (d : Fin (x.length + 1) → 𝓡) : P.bottSamelsonTrace x (PiTensorProduct.tprod k d) =
      (List.ofFn fun q : Fin (x.length + 1) ↦ φ q.rev (d q.rev)).prod 1 := by
    rw [hφdef, bottSamelsonTrace, PiTensorProduct.lift.tprod]
    rfl
  have hφ (q : Fin (x.length + 1)) (c g : 𝓡) :
      φ q (c * g) = LinearMap.mul k 𝓡 g * φ q c := by
    refine LinearMap.ext fun z ↦ ?_
    subst hφdef
    cases q using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, LinearMap.compl₂_apply, LinearMap.mul_apply',
        Module.End.mul_apply] <;> ring
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r d =>
    rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      ← one_smul k (PiTensorProduct.tprod k
        (Pi.mulSingle (Fin.last x.length) f : Fin (x.length + 1) → 𝓡)),
      PiTensorProduct.smul_tprod_mul_smul_tprod, mul_one, map_smul, map_smul, htr, htr,
      List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.rev_zero, Pi.mul_apply,
      Pi.mulSingle_eq_same, hφ]
    have hrest : (List.ofFn fun q : Fin x.length ↦ φ q.succ.rev
        ((d * Pi.mulSingle (Fin.last x.length) f : Fin (x.length + 1) → 𝓡) q.succ.rev)) =
        List.ofFn fun q : Fin x.length ↦ φ q.succ.rev (d q.succ.rev) := by
      refine congrArg List.ofFn (funext fun q ↦ ?_)
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne, mul_one]
      rw [Fin.rev_succ]
      exact (Fin.castSucc_lt_last _).ne
    rw [hrest, mul_assoc, Module.End.mul_apply, LinearMap.mul_apply', smul_mul_assoc, mul_comm f]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]

/-- `Tr : BS(x̲) → R` is right `R`-linear under Demazure surjectivity. -/
theorem bottSamelsonTraceQuot_mul_single_last (hP : P.IsDemazureSurjective) (x : List B)
    (b : P.BottSamelson cs x) (f : 𝓡) :
    P.bottSamelsonTraceQuot cs x (b * P.bottSamelsonSingle cs x (Fin.last _) f) =
      P.bottSamelsonTraceQuot cs x b * f := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change P.bottSamelsonTraceQuot cs x (Ideal.Quotient.mk _ (y * PiTensorProduct.singleAlgHom
    (R := k) (A := fun _ ↦ 𝓡) (Fin.last _) f)) = _
  rw [P.bottSamelsonTraceQuot_mk cs hP,
    P.bottSamelsonTraceQuot_mk cs hP, bottSamelsonTrace_mul_single_last]

/-- `Tr : BS(x̲) → R` is `k`-linear under Demazure surjectivity. -/
theorem bottSamelsonTraceQuot_smul (hP : P.IsDemazureSurjective) (x : List B) (r : k)
    (b : P.BottSamelson cs x) :
    P.bottSamelsonTraceQuot cs x (r • b) = r • P.bottSamelsonTraceQuot cs x b := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change P.bottSamelsonTraceQuot cs x (Ideal.Quotient.mk _ (r • y)) = _
  rw [P.bottSamelsonTraceQuot_mk cs hP, P.bottSamelsonTraceQuot_mk cs hP, map_smul]

/-- `Tr_R(a q) = Tr(a q)(0) = 0` for `a ∈ BS(x̲) R₊` (right `R`-linearity of `Tr`). -/
theorem algebraMapInv_bottSamelsonTraceQuot_mul_eq_zero (hP : P.IsDemazureSurjective)
    (x : List B) {a : P.BottSamelson cs x}
    (ha : a ∈ Ideal.span (Set.range fun ξ : Dual k h ↦
      P.bottSamelsonSingle cs x (Fin.last _) (SymmetricAlgebra.ι k (Dual k h) ξ)))
    (q : P.BottSamelson cs x) :
    SymmetricAlgebra.algebraMapInv (P.bottSamelsonTraceQuot cs x (a * q)) = 0 := by
  induction ha using Submodule.span_induction generalizing q with
  | mem a ha =>
    obtain ⟨ξ, rfl⟩ := ha
    rw [mul_comm, P.bottSamelsonTraceQuot_mul_single_last cs hP, map_mul,
      SymmetricAlgebra.algebraMapInv_ι, mul_zero]
  | zero => rw [zero_mul, map_zero, map_zero]
  | add a b _ _ ha hb => rw [add_mul, map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, mul_assoc, mul_left_comm, ha]

/-- Under Demazure surjectivity the descent hypothesis of `barIntersectionForm` holds for
every `BS(x̲)`: `Tr_R(p q)` factors through `B̄S(x̲) = BS(x̲) / BS(x̲) R₊` (`Tr` descends to
`BS(x̲)` and is right `R`-linear).
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em,
rt-not-hodge-riemann-relations-hr-bxbs, rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
theorem barIntersectionForm_descends (hP : P.IsDemazureSurjective) (x : List B)
    (c : (P.bottSamelsonObj cs x).ι → k) :
    ∃ F : LinearMap.BilinForm k (P.bottSamelsonObj cs x).Bar, ∀ p q,
      F ((P.bottSamelsonObj cs x).rightPositive.mkQ p)
        ((P.bottSamelsonObj cs x).rightPositive.mkQ q) =
      SymmetricAlgebra.algebraMapInv (P.rescaledIntersectionForm cs
        (P.bottSamelsonObj cs x).word c p q) := by
  let X := P.bottSamelsonObj cs x
  let u : X.ι := ()
  let β₀ : P.BottSamelson cs x →ₗ[k] P.BottSamelson cs x →ₗ[k] k := LinearMap.mk₂ k
    (fun a b ↦ SymmetricAlgebra.algebraMapInv (P.bottSamelsonTraceQuot cs x (a * b)))
    (fun a a' b ↦ by rw [add_mul, map_add, map_add])
    (fun r a b ↦ by rw [smul_mul_assoc, P.bottSamelsonTraceQuot_smul cs hP, map_smul])
    (fun a b b' ↦ by rw [mul_add, map_add, map_add])
    (fun r a b ↦ by rw [mul_smul_comm, P.bottSamelsonTraceQuot_smul cs hP, map_smul])
  let β : X.Carrier →ₗ[k] X.Carrier →ₗ[k] k :=
    c u • β₀.compl₁₂ (LinearMap.proj u) (LinearMap.proj u)
  have hβ : ∀ p ∈ X.rightPositive, ∀ q, β p q = 0 := fun p hp q ↦ by
    have hp' := (Submodule.mem_pi.1 hp) u trivial
    have h0 := P.algebraMapInv_bottSamelsonTraceQuot_mul_eq_zero cs hP x hp' (q u)
    exact (congrArg (c u • ·) h0).trans (smul_zero _)
  have hsymm : ∀ p q, β p q = β q p := fun p q ↦ by
    change c u • SymmetricAlgebra.algebraMapInv (P.bottSamelsonTraceQuot cs x (p u * q u)) =
      c u • SymmetricAlgebra.algebraMapInv (P.bottSamelsonTraceQuot cs x (q u * p u))
    rw [mul_comm]
  let G := X.rightPositive.liftQ β.flip fun q hq ↦ LinearMap.ext fun p ↦ by
    rw [LinearMap.flip_apply, hsymm]
    exact hβ q hq p
  refine ⟨X.rightPositive.liftQ G.flip fun p hp ↦ LinearMap.ext fun v ↦ ?_, fun p q ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := X.rightPositive.mkQ_surjective v
    exact hβ p hp q
  · rw [rescaledIntersectionForm_bottSamelsonObj, map_smul]
    rfl

/-- The zero summand has `B̄^i = 0` in every degree.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem barGrading_zero (X : P.BottSamelsonSum cs) (i : ℤ) : X.barGrading {0} i = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨b, ⟨hb, -⟩, rfl⟩
  rw [Set.mem_singleton_iff.1 hb, map_zero]

/-- Degenerate case: any operator satisfies hard Lefschetz on the zero summand.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem isHardLefschetz_barGrading_zero (X : P.BottSamelsonSum cs) (L : Module.End k X.Bar) :
    L.IsHardLefschetz (X.barGrading {0}) := by
  intro i
  simp only [barGrading_zero, Submodule.bot_coe]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, fun y hy ↦ ⟨0, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 hx, map_zero]; rfl
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · rw [Set.mem_singleton_iff.1 hy, map_zero]

/-- Non-instance: `L = 0` is not hard Lefschetz once `v ≠ 0` lies in degree `-1` (`L^1 v = 0`).
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem not_isHardLefschetz_zero {H : Type*} [AddCommGroup H] [Module k H]
    (𝒢 : ℤ → Submodule k H) {v : H} (hv : v ∈ 𝒢 (-1)) (hv0 : v ≠ 0) :
    ¬ (0 : Module.End k H).IsHardLefschetz 𝒢 := fun H ↦
  hv0 ((H 1).injOn hv (zero_mem (𝒢 (-((1 : ℕ) : ℤ)))) (by rw [pow_one]; rfl))

/-- Degenerate case: the signed definiteness holds, for every `n`, on a graded space that is zero in
every degree (all primitive subspaces vanish).
Catalogue: rt-not-hodge-riemann-relations-hr-bxbs. -/
theorem isSignedHodgeRiemann_of_bot {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Bf : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H) (n : ℤ)
    (h𝒢 : ∀ i, 𝒢 i = ⊥) : Bf.IsSignedHodgeRiemann 𝒢 L n := by
  intro i
  have h0 : ∀ y : 𝒢 (-(i : ℤ)), y = 0 := fun y ↦
    Subtype.ext ((Submodule.mem_bot ℝ).1 ((h𝒢 _).le y.2))
  exact ⟨fun _ x hx ↦ absurd (Subtype.ext (h0 x.1)) hx,
    fun _ ↦ eq_bot_iff.2 fun y _ ↦ (Submodule.mem_bot ℝ).2 (h0 y)⟩

/-- Non-instance: for `L = 0` and `v ≠ 0` in degree `-1`, `v ∈ P^{-1} = ker L²` and
`⟨v, L v⟩ = 0`, so the relations fail for every `n` (not definite, or `P^{-1} ≠ 0`).
Catalogue: rt-not-hodge-riemann-relations-hr-bxbs. -/
theorem not_isSignedHodgeRiemann_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Bf : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H) (n : ℤ) {v : H} (hv : v ∈ 𝒢 (-1))
    (hv0 : v ≠ 0) : ¬ Bf.IsSignedHodgeRiemann 𝒢 0 n := fun hH ↦ by
  let w : (0 : Module.End ℝ H).primitiveSubspace 𝒢 1 :=
    ⟨⟨v, hv⟩, by
      rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply]
      rfl⟩
  have hw : w ≠ 0 := fun hw ↦ hv0 (congrArg (fun z ↦ (z.1 : H)) hw)
  rcases Int.even_or_odd (n - (1 : ℕ)) with he | ho
  · have := (hH 1).1 he w hw
    have hz : (LinearMap.BilinMap.toQuadraticMap ((Bf.lefschetzForm 𝒢 0 1).restrict
        ((0 : Module.End ℝ H).primitiveSubspace 𝒢 1))) w = 0 := by
      rw [LinearMap.BilinMap.toQuadraticMap_apply]
      change Bf v (((0 : Module.End ℝ H) ^ 1) v) = 0
      rw [pow_one, LinearMap.zero_apply, map_zero]
    rw [smul_apply, hz, smul_zero] at this
    exact lt_irrefl _ this
  · exact hw (Subtype.ext ((Submodule.eq_bot_iff _).1 ((hH 1).2 ho) w.1 w.2))

/-- Non-instance, degree `-i` form (`i > 0`): for `L = 0` and `v ≠ 0` in degree `-i`,
`v ∈ P^{-i} = ker L^{i+1}` and `⟨v, L^i v⟩ = 0`, so the relations fail for every `n`.
Catalogue: rt-not-hr-bar-hr-all-reduced-expressions,
rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
theorem not_isSignedHodgeRiemann_zero_of_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Bf : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H) (n : ℤ) {i : ℕ} (hi : i ≠ 0) {v : H}
    (hv : v ∈ 𝒢 (-(i : ℤ))) (hv0 : v ≠ 0) : ¬ Bf.IsSignedHodgeRiemann 𝒢 0 n := fun hH ↦ by
  let w : (0 : Module.End ℝ H).primitiveSubspace 𝒢 i :=
    ⟨⟨v, hv⟩, by
      rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply,
        zero_pow (Nat.succ_ne_zero i), LinearMap.zero_apply]⟩
  have hw : w ≠ 0 := fun hw ↦ hv0 (congrArg (fun z ↦ (z.1 : H)) hw)
  rcases Int.even_or_odd (n - i) with he | ho
  · have := (hH i).1 he w hw
    have hz : (LinearMap.BilinMap.toQuadraticMap ((Bf.lefschetzForm 𝒢 0 i).restrict
        ((0 : Module.End ℝ H).primitiveSubspace 𝒢 i))) w = 0 := by
      rw [LinearMap.BilinMap.toQuadraticMap_apply]
      change Bf v (((0 : Module.End ℝ H) ^ i) v) = 0
      rw [zero_pow hi, LinearMap.zero_apply, map_zero]
    rw [smul_apply, hz, smul_zero] at this
    exact lt_irrefl _ this
  · exact hw (Subtype.ext ((Submodule.eq_bot_iff _).1 ((hH i).2 ho) w.1 w.2))

/-- The graded line: `ℝ` in degree `0`, zero elsewhere. -/
def lineGrading : ℤ → Submodule ℝ ℝ := fun n ↦ if n = 0 then ⊤ else ⊥

/-- The form `⟨x, y⟩ = xy` on `ℝ`. -/
def lineForm : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ

private theorem one_mem_lineGrading : (1 : ℝ) ∈ lineGrading (-((0 : ℕ) : ℤ)) := by
  simp only [lineGrading, CharP.cast_eq_zero, neg_zero, ↓reduceIte, Submodule.mem_top]

private theorem mem_primitive_line :
    (⟨1, one_mem_lineGrading⟩ : lineGrading (-((0 : ℕ) : ℤ))) ∈
      (0 : Module.End ℝ ℝ).primitiveSubspace lineGrading 0 := by
  simp only [Module.End.primitiveSubspace, zero_add, pow_one, LinearMap.mem_ker,
    LinearMap.domRestrict_apply, LinearMap.zero_apply]

/-- `ℝ` in degree `0` with `⟨x, y⟩ = xy`, `L = 0` is `(-1)^{(0-i)/2}`-definite for `n = 0`
(positive definite on `P^0 = ℝ`).
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
theorem isSignedHodgeRiemann_line_zero :
    lineForm.IsSignedHodgeRiemann lineGrading 0 0 := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun _ x hx ↦ ?_, fun h ↦ absurd h (by norm_num)⟩
    have hx' : ((x : lineGrading (-((0 : ℕ) : ℤ))) : ℝ) ≠ 0 := fun h ↦ hx (Subtype.ext
      (Subtype.ext h))
    simpa only [Int.cast_ofNat_Int, Int.neg_zero, CharP.cast_eq_zero, sub_self,
      EuclideanDomain.zero_div, Int.natAbs_zero, pow_zero, LinearMap.BilinForm.restrict,
      LinearMap.BilinForm.lefschetzForm, lineForm, one_smul,
      LinearMap.BilinMap.toQuadraticMap_apply,
      LinearMap.domRestrict₁₂_apply, LinearMap.compl₂_apply, End.one_apply,
      LinearMap.mul_apply_apply, mul_self_pos, ne_eq, ZeroMemClass.coe_eq_zero] using hx'
  · have hb : lineGrading (-(i : ℤ)) = ⊥ := if_neg (by omega)
    have h0 : ∀ y : lineGrading (-(i : ℤ)), y = 0 := fun y ↦
      Subtype.ext ((Submodule.mem_bot ℝ).1 (hb.le y.2))
    exact ⟨fun _ x hx ↦ absurd (Subtype.ext (h0 x.1)) hx,
      fun _ ↦ eq_bot_iff.2 fun y _ ↦ (Submodule.mem_bot ℝ).2 (h0 y)⟩

/-- Non-instance (sign): for `n = 2` the sign on `P^0` is `(-1)^1`, and `-x²` is not positive.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
theorem not_isSignedHodgeRiemann_line_two :
    ¬ lineForm.IsSignedHodgeRiemann lineGrading 0 2 := by
  intro H
  have hne : (⟨⟨1, one_mem_lineGrading⟩, mem_primitive_line⟩ :
      (0 : Module.End ℝ ℝ).primitiveSubspace lineGrading 0) ≠ 0 := fun h ↦ by
    have := congrArg (fun z ↦ (z.1 : ℝ)) h
    simp only [Submodule.coe_zero, one_ne_zero] at this
  have := (H 0).1 ⟨1, by norm_num⟩ _ hne
  norm_num only [LinearMap.BilinForm.lefschetzForm, LinearMap.BilinForm.restrict, lineForm,
    smul_apply, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.domRestrict₁₂_apply,
    LinearMap.compl₂_apply, pow_zero, Module.End.one_apply, LinearMap.mul_apply', smul_eq_mul,
    mul_one] at this

/-- Non-instance (parity): for `n = 1`, `P^0 = ℝ` would have to vanish.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
theorem not_isSignedHodgeRiemann_line_one :
    ¬ lineForm.IsSignedHodgeRiemann lineGrading 0 1 := by
  intro H
  have hm := mem_primitive_line
  rw [(H 0).2 ⟨0, by norm_num⟩, Submodule.mem_bot] at hm
  have := congrArg Subtype.val hm
  simp only [ZeroMemClass.coe_zero, one_ne_zero] at this

namespace A1

open scoped DualNumber

/-- The Coxeter system of `A₁`. -/
abbrev csA := (CoxeterMatrix.A 1).toCoxeterSystem

/-- `R = Sym(𝔥^*)`, `𝔥 = ℝ`. -/
abbrev RA : Type := SymmetricAlgebra ℝ (Dual ℝ ℝ)

/-- `s` acts on `𝔥^*` by `-1`. -/
theorem polyAction_ι (s : Fin 1) (ξ : Dual ℝ ℝ) :
    realA1.polyAction csA (csA.simple s) (SymmetricAlgebra.ι ℝ _ ξ) =
      -SymmetricAlgebra.ι ℝ _ ξ := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.dualMap_apply, preReflection_apply, realA1, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, smul_eq_mul, mul_one, LinearMap.neg_apply, map_sub]
  rw [two_smul, map_add]
  ring

/-- `R → ℝ[ε]`, `t ↦ ε`. -/
noncomputable def jet : RA →ₐ[ℝ] ℝ[ε] :=
  SymmetricAlgebra.lift
    { toFun := fun ξ ↦ ξ 1 • DualNumber.eps
      map_add' := fun _ _ ↦ by rw [LinearMap.add_apply, add_smul]
      map_smul' := fun _ _ ↦ by rw [LinearMap.smul_apply, smul_eq_mul, mul_smul]; rfl }

theorem jet_ι (ξ : Dual ℝ ℝ) : jet (SymmetricAlgebra.ι ℝ _ ξ) = ξ 1 • DualNumber.eps :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- `R → ℝ ⊂ ℝ[ε]`, `f ↦ f(0)`. -/
noncomputable def ev0 : RA →ₐ[ℝ] ℝ[ε] := (Algebra.ofId ℝ ℝ[ε]).comp SymmetricAlgebra.algebraMapInv

theorem ev0_ι (ξ : Dual ℝ ℝ) : ev0 (SymmetricAlgebra.ι ℝ _ ξ) = 0 := by
  rw [ev0, AlgHom.comp_apply, SymmetricAlgebra.algebraMapInv_ι, map_zero]

/-- `ε ↦ -ε`. -/
noncomputable def conj : ℝ[ε] →ₐ[ℝ] ℝ[ε] :=
  DualNumber.lift ⟨(Algebra.ofId ℝ _, -DualNumber.eps), by
    rw [neg_mul_neg, DualNumber.eps_mul_eps], fun _ ↦ Commute.all _ _⟩

theorem jet_polyAction (s : Fin 1) :
    jet.comp (realA1.polyAction csA (csA.simple s)) = conj.comp jet := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
  change jet (realA1.polyAction csA (csA.simple s) (SymmetricAlgebra.ι ℝ _ ξ)) =
    conj (jet (SymmetricAlgebra.ι ℝ _ ξ))
  rw [polyAction_ι, map_neg, jet_ι, conj, map_smul, DualNumber.lift_apply_eps, smul_neg]

/-- An `s`-invariant `f` has `jet f = f(0)`. -/
theorem jet_of_invariant (s : Fin 1) (f : RA) (hf : f ∈ realA1.invariantSubalgebra csA s) :
    jet f = ev0 f := by
  have hf' : realA1.polyAction csA (csA.simple s) f = f := (AlgHom.mem_equalizer _ _ _).1 hf
  have h : conj (jet f) = jet f := by
    rw [← AlgHom.comp_apply, ← jet_polyAction s, AlgHom.comp_apply, hf']
  have hfst : ∀ g : RA, (jet g).fst = SymmetricAlgebra.algebraMapInv g := fun g ↦ by
    change (TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp jet g = _
    congr 1
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    change (TrivSqZeroExt.fstHom ℝ ℝ ℝ) (jet (SymmetricAlgebra.ι ℝ _ ξ)) =
      SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι ℝ _ ξ)
    rw [jet_ι, SymmetricAlgebra.algebraMapInv_ι, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero]
  have hsnd : (conj (jet f)).snd = -(jet f).snd := by
    rw [conj, DualNumber.lift_apply_apply]
    simp only [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_eq_mul,
      TrivSqZeroExt.snd_neg, DualNumber.snd_eps, DualNumber.fst_eps, mul_zero, zero_add, mul_neg,
      mul_one, op_smul_eq_smul]
    ring
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [hfst, ev0, AlgHom.comp_apply, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.fst_inl]
  · rw [ev0, AlgHom.comp_apply, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.snd_inl]
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [hsnd] at h2
    linarith

variable (x : List (Fin 1)) (j₀ : Fin (x.length + 1))

/-- The factors of `BS(x̲) → ℝ[ε]`: `jet` in the factor `j₀`, `f ↦ f(0)` in the others. -/
noncomputable def slot (j : Fin (x.length + 1)) : RA →ₐ[ℝ] ℝ[ε] := if j = j₀ then jet else ev0

theorem slot_of_eq {j : Fin (x.length + 1)} (h : j = j₀) : slot x j₀ j = jet := if_pos h

theorem slot_of_ne {j : Fin (x.length + 1)} (h : j ≠ j₀) : slot x j₀ j = ev0 := if_neg h

/-- `⨂ R → ℝ[ε]`, `f₀ ⊗ ⋯ ⊗ fₘ ↦ ∏ slot j fⱼ`. -/
noncomputable def piSlot : (⨂[ℝ] _ : Fin (x.length + 1), RA) →ₐ[ℝ] ℝ[ε] :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra ℝ _ _).compLinearMap
      fun j ↦ (slot x j₀ j).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply, AlgHom.toLinearMap_apply,
      map_one, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one])
    (fun a b ↦ by simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply,
      AlgHom.toLinearMap_apply, map_mul, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_mul_distrib])

theorem piSlot_single (j : Fin (x.length + 1)) (f : RA) :
    piSlot x j₀ (PiTensorProduct.singleAlgHom (R := ℝ) (A := fun _ ↦ RA) j f) = slot x j₀ j f := by
  rw [PiTensorProduct.singleAlgHom_apply]
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℝ _) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single j (fun i _ hi ↦ by
      rw [AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi,
        map_one]) (fun hj ↦ absurd (Finset.mem_univ j) hj), AlgHom.toLinearMap_apply,
    MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

/-- `BS(x̲) → ℝ[ε]`: it kills `f ⊗ 1 - 1 ⊗ f`, `f` even. -/
noncomputable def phi : realA1.BottSamelson csA x →ₐ[ℝ] ℝ[ε] :=
  Ideal.Quotient.liftₐ _ (piSlot x j₀) fun a ha ↦ by
    refine (Ideal.span_le.2 ?_ : realA1.bottSamelsonIdeal csA x ≤
      RingHom.ker (piSlot x j₀).toRingHom) ha
    rintro _ ⟨i, f, hf, rfl⟩
    have hs (j : Fin (x.length + 1)) : slot x j₀ j f = ev0 f := by
      unfold slot
      split_ifs
      exacts [jet_of_invariant _ f hf, rfl]
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      piSlot_single, piSlot_single, hs, hs, sub_self]

theorem phi_single (j : Fin (x.length + 1)) (f : RA) :
    phi x j₀ (realA1.bottSamelsonSingle csA x j f) = slot x j₀ j f :=
  piSlot_single x j₀ j f

/-- `B̄S(x̲) → ℝ[ε]` for `j₀` not the last factor (which carries `R₊`). -/
noncomputable def phiBar (hj₀ : j₀ ≠ Fin.last _) :
    (realA1.bottSamelsonObj csA x).Bar →ₗ[ℝ] ℝ[ε] :=
  (realA1.bottSamelsonObj csA x).rightPositive.liftQ
    { toFun := fun b ↦ phi x j₀ (b ())
      map_add' := fun b b' ↦ map_add (phi x j₀) (b ()) (b' ())
      map_smul' := fun r b ↦ map_smul (phi x j₀) r (b ()) }
    fun b hb ↦ by
      have hb' := (Submodule.mem_pi.1 hb) () trivial
      refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker (phi x j₀).toRingHom) hb'
      rintro _ ⟨ξ, rfl⟩
      change phi x j₀ (realA1.bottSamelsonSingle csA x (Fin.last _) _) = 0
      rw [phi_single, slot_of_ne x j₀ hj₀.symm, ev0_ι]

theorem phiBar_mk (hj₀ : j₀ ≠ Fin.last _) (b : (realA1.bottSamelsonObj csA x).Carrier) :
    phiBar x j₀ hj₀ ((realA1.bottSamelsonObj csA x).rightPositive.mkQ b) = phi x j₀ (b ()) :=
  rfl

/-- `1̄ ≠ 0` in `B̄S(x̲)` for `x̲ ≠ ∅`. -/
theorem mkQ_one_ne_zero (hj₀ : j₀ ≠ Fin.last _) :
    (realA1.bottSamelsonObj csA x).rightPositive.mkQ 1 ≠ 0 := fun h0 ↦ by
  have := congrArg (phiBar x j₀ hj₀) h0
  rw [phiBar_mk, map_zero] at this
  change phi x j₀ 1 = 0 at this
  rw [map_one] at this
  exact one_ne_zero this

end A1

open A1

/-- `B̄S(s) = BS(s) / BS(s) R₊ ≠ 0` on `A₁` (`X R₊ ≠ X`, `1̄ ≠ 0`).
Catalogue: rt-def-lefschetz-form-summand-bott-samelson-bimodule. -/
theorem rightPositive_ne_top_realA1 : (realA1.bottSamelsonObj csA [0]).rightPositive ≠ ⊤ :=
  fun h ↦ mkQ_one_ne_zero [0] 0 (by decide)
    ((Submodule.Quotient.mk_eq_zero _).2 (h ▸ Submodule.mem_top))

/-- `L_ζ ≠ (1 + ζ) ρ` on `B̄S(s)B_s` for `ζ ≠ 0`, `ρ ≠ 0`: `ζρ` sits in the factor `ℓ(s) = 1`
shared by `BS(s)` and `B_s`, not in the factor `0` (in `ℝ[ε]` through factor `1`:
`L_ζ 1̄ ↦ ζ ρ(1) ε`, `(1 + ζ) ρ 1̄ ↦ 0`).
Catalogue: rt-con-family-lefschetz-operators-l-bbs, rt-con-deformed-lefschetz-operator-l-zeta. -/
theorem deformedLefschetzOperator_ne_smul (ρ : Dual ℝ ℝ) (hρ : ρ 1 ≠ 0) {ζ : ℝ} (hζ : ζ ≠ 0) :
    realA1.deformedLefschetzOperator csA ρ ζ [0] 0 ≠
      (1 + ζ) • (realA1.bottSamelsonObj csA ([0] ++ [0])).lefschetzOperator ρ := fun h ↦ by
  have hL : phiBar ([0] ++ [0]) 1 (by decide) (realA1.deformedLefschetzOperator csA ρ ζ [0] 0
      ((realA1.bottSamelsonObj csA ([0] ++ [0])).rightPositive.mkQ 1)) =
      ζ • (ρ 1 • DualNumber.eps) := by
    rw [deformedLefschetzOperator_mk, phiBar_mk]
    change phi ([0] ++ [0]) 1 (realA1.deformedLefschetzElement csA ρ ζ [0] 0 * 1) = _
    rw [mul_one, deformedLefschetzElement, map_add, map_smul, phi_single, phi_single,
      slot_of_ne _ _ (by decide), slot_of_eq _ _ (by decide), ev0_ι, jet_ι, zero_add]
  have hR : phiBar ([0] ++ [0]) 1 (by decide)
      ((realA1.bottSamelsonObj csA ([0] ++ [0])).lefschetzOperator ρ
        ((realA1.bottSamelsonObj csA ([0] ++ [0])).rightPositive.mkQ 1)) = 0 := by
    change phi ([0] ++ [0]) 1 (realA1.bottSamelsonSingle csA ([0] ++ [0]) 0
      (SymmetricAlgebra.ι ℝ _ ρ) * 1) = _
    rw [mul_one, phi_single, slot_of_ne _ _ (by decide), ev0_ι]
  have h1 := congrArg (fun L ↦ phiBar ([0] ++ [0]) 1 (by decide)
    (L ((realA1.bottSamelsonObj csA ([0] ++ [0])).rightPositive.mkQ 1))) h
  simp only [LinearMap.smul_apply, map_smul] at h1
  rw [hL, hR, smul_zero] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one,
    TrivSqZeroExt.snd_zero, mul_eq_zero] at h2
  exact h2.elim hζ hρ

/-- `b ↦ b ⊗ 1` puts the last factor of `BS(s)` in the factor `1` of `BS(ss)`, the one shared with
`B_s` (through `ℝ[ε]` at factor `1`: `1 ⊗ t ↦ ε`, `t ⊗ 1 ⊗ 1 ↦ 0`).
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem bottSamelsonAppend_single_ne :
    realA1.bottSamelsonAppend csA [0] 0
        (realA1.bottSamelsonSingle csA [0] 1 (SymmetricAlgebra.ι ℝ _ LinearMap.id)) ≠
      realA1.bottSamelsonSingle csA ([0] ++ [0]) 0 (SymmetricAlgebra.ι ℝ _ LinearMap.id) :=
  fun h ↦ by
  have h1 := congrArg (phi ([0] ++ [0]) 1) h
  rw [bottSamelsonAppend_single, phi_single, phi_single, slot_of_eq _ _ (by decide),
    slot_of_ne _ _ (by decide), ev0_ι, jet_ι] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one,
    TrivSqZeroExt.snd_zero, LinearMap.id_coe, id_eq, one_ne_zero] at h2

/-- The descent hypothesis of `barIntersectionForm` holds for `BS(s)` on `A₁` over `ℝ`.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em,
rt-not-hodge-riemann-relations-hr-bxbs, rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
theorem barIntersectionForm_descends_realA1 (c : (realA1.bottSamelsonObj csA [0]).ι → ℝ) :
    ∃ F : LinearMap.BilinForm ℝ (realA1.bottSamelsonObj csA [0]).Bar, ∀ p q,
      F ((realA1.bottSamelsonObj csA [0]).rightPositive.mkQ p)
        ((realA1.bottSamelsonObj csA [0]).rightPositive.mkQ q) =
      SymmetricAlgebra.algebraMapInv (realA1.rescaledIntersectionForm csA
        (realA1.bottSamelsonObj csA [0]).word c p q) :=
  realA1.barIntersectionForm_descends csA realA1.isDemazureSurjective_of_invertible_two [0] c

/-- Test (computed value): on `B̄S(s)`, `A₁` over `ℝ`, `ρ = t`:
`⟨1̄, ρ 1̄⟩ = Tr_R(t ⊗ 1) = ∂_s(t) = ⟨α_s^∨, t⟩ = 1` (a form vanishing off `BS(∅)` gives `0`).
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em,
rt-not-hodge-riemann-relations-hr-bxbs, rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
theorem barIntersectionForm_lefschetzOperator_realA1 :
    (realA1.bottSamelsonObj csA [0]).barIntersectionForm 1
      ((realA1.bottSamelsonObj csA [0]).rightPositive.mkQ 1)
      ((realA1.bottSamelsonObj csA [0]).lefschetzOperator (LinearMap.id : Dual ℝ ℝ)
        ((realA1.bottSamelsonObj csA [0]).rightPositive.mkQ 1)) = 1 := by
  have hP := realA1.isDemazureSurjective_of_invertible_two
  change _ = (1 : ℝ)
  erw [barIntersectionForm_mk realA1 csA _ 1 (barIntersectionForm_descends_realA1 1)]
  rw [rescaledIntersectionForm_bottSamelsonObj]
  change SymmetricAlgebra.algebraMapInv ((1 : ℝ) • _) = _
  rw [one_smul]
  change SymmetricAlgebra.algebraMapInv (realA1.bottSamelsonTraceQuot csA [0]
    (1 * (realA1.bottSamelsonSingle csA [0] 0 (SymmetricAlgebra.ι ℝ _ LinearMap.id) * 1))) = 1
  rw [one_mul, mul_one, bottSamelsonSingle, realA1.bottSamelsonTraceQuot_mk csA hP,
    PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  erw [bottSamelsonTrace_singleton_tprod]
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), mul_one, demazureOperator_ι,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

section Real

variable {h : Type*} [AddCommGroup h] [Module ℝ h] [Module.Free ℝ h] [Module.Finite ℝ h]
  (P : M.Realization ℝ h) (ρ : Dual ℝ h)

/-- Vacuous case: `hL(x)` quantifies over all models of `B_x`, so it holds when there is none.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem isHardLefschetzAt_of_no_projector (x : W)
    (hx : ∀ (y : List B) (e : P.bottSamelsonObj cs y ⟶ P.bottSamelsonObj cs y),
      P.IsIndecomposableProjector cs y e → cs.wordProd y ≠ x) : P.IsHardLefschetzAt cs ρ x :=
  fun y e he hy ↦ absurd hy (hx y e he)

/-- Degenerate case: the zero projector of `BS(x̲)` (the zero summand) satisfies `HR̄`.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
theorem isHodgeRiemannBar_zero (y : List B) : P.IsHodgeRiemannBar cs ρ y 0 := by
  have hr : Set.range (0 : P.bottSamelsonObj cs y ⟶ P.bottSamelsonObj cs y).1 = {0} :=
    Set.ext fun b ↦ ⟨fun ⟨_, hb⟩ ↦ hb.symm, fun hb ↦ ⟨0, hb.symm⟩⟩
  unfold IsHodgeRiemannBar
  rw [hr]
  exact isSignedHodgeRiemann_of_bot _ _ _ _ (barGrading_zero _ _ _)

/-- Agreement: `HR̄` for `e' ∈ End(BS(x̲s))` with `im e' = B_xB_s = im(e ⊗ id)` is `HR(x,s)` (at
`ζ = 0`): both ask the `(-1)^{(ℓ(x)+1-i)/2}` sign, `ℓ(x̲s) = ℓ(x̲) + 1`, for `ρ · - = L_0`.
Catalogue: rt-not-hodge-riemann-relations-hr-bxbs. -/
theorem isHodgeRiemannBar_iff_isHodgeRiemannTensor (y : List B) (s : B)
    (e : P.bottSamelsonObj cs y ⟶ P.bottSamelsonObj cs y)
    (e' : P.bottSamelsonObj cs (y ++ [s]) ⟶ P.bottSamelsonObj cs (y ++ [s]))
    (he : Set.range e'.1 = P.tensorSimpleSummand cs y s e) :
    P.IsHodgeRiemannBar cs ρ (y ++ [s]) e' ↔ P.IsHodgeRiemannTensor cs ρ y s 0 e := by
  unfold IsHodgeRiemannBar IsHodgeRiemannTensor
  rw [he, deformedLefschetzOperator_zero, List.length_append, List.length_singleton, Nat.cast_add,
    Nat.cast_one]

/-- `hL(1)` holds for every realization and every `ρ`: `∅` is the only reduced expression
of `1`, and every summand of `B̄S(∅)` lives in degree `0`.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem isHardLefschetzAt_one : P.IsHardLefschetzAt cs ρ 1 := fun y e he hy ↦ by
  have hlen : y.length = 0 := by rw [← he.reduced.eq, hy, cs.length_one]
  obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hlen
  exact P.isHardLefschetz_nil cs _ _

/-- The descended form of `BS(∅)` is positive definite: `⟨c 1̄, c 1̄⟩ = c²`. -/
theorem barIntersectionForm_nil_self_pos (v : (P.bottSamelsonObj cs []).Bar) (hv : v ≠ 0) :
    0 < (P.bottSamelsonObj cs []).barIntersectionForm 1 v v := by
  obtain ⟨b, rfl⟩ := (P.bottSamelsonObj cs []).rightPositive.mkQ_surjective v
  have hc : P.constantTermNil cs (b ()) ≠ 0 := fun hc ↦ hv (by
    rw [P.mkQ_nil_eq_smul cs, hc, zero_smul])
  rw [P.mkQ_nil_eq_smul cs]
  generalize P.constantTermNil cs (b ()) = c at hc
  rw [LinearMap.map_smul₂, map_smul, barIntersectionForm_nil_one, smul_eq_mul, smul_eq_mul]
  change 0 < c * (c * (1 : ℝ))
  rw [mul_one]
  exact mul_self_pos.2 hc

/-- `HR̄(1)` for `B_1 = R = BS(∅)` (identity projector), every realization and every `ρ`:
`B̄^0 = ℝ 1̄`, `⟨1̄, 1̄⟩ = 1 > 0` with sign `(-1)^0`, and `B̄^{-i} = 0` for `i > 0`.
Catalogue: rt-not-abbreviation-hr-bar-hodge-riemann-relations-bott-samelson-em. -/
theorem isHodgeRiemannBar_nil_id : P.IsHodgeRiemannBar cs ρ [] (𝟙 _) := by
  unfold IsHodgeRiemannBar LinearMap.BilinForm.IsSignedHodgeRiemann
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ ?_⟩
    · simp only [List.length_nil, Nat.cast_zero, sub_zero, EuclideanDomain.zero_div,
        Int.natAbs_zero, pow_zero, one_smul, LinearMap.BilinMap.toQuadraticMap_apply,
        LinearMap.BilinForm.restrict, LinearMap.BilinForm.lefschetzForm,
        LinearMap.domRestrict₁₂_apply, LinearMap.compl₂_apply, Module.End.one_apply]
      exact P.barIntersectionForm_nil_self_pos cs _ fun h0 ↦ hx (Subtype.ext (Subtype.ext h0))
    · exact absurd ho (Int.not_odd_iff_even.2 (by
        rw [List.length_nil, Nat.cast_zero, sub_zero]; exact Even.zero))
  · have h0 : ∀ y : (P.bottSamelsonObj cs []).barGrading
        (Set.range (𝟙 (P.bottSamelsonObj cs []) : _ ⟶ _).1) (-(i : ℤ)), y = 0 := fun y ↦
      Subtype.ext ((Submodule.mem_bot ℝ).1
        ((P.barGrading_nil_eq_bot cs _ (by omega)).le y.2))
    exact ⟨fun _ x hx ↦ absurd (Subtype.ext (h0 x.1)) hx,
      fun _ ↦ eq_bot_iff.2 fun y _ ↦ (Submodule.mem_bot ℝ).2 (h0 y)⟩

/-- `hL(x,s)` (`ζ = 0`) is hard Lefschetz for `ρ · -` itself.
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem isHardLefschetzTensor_zero_iff (y : List B) (s : B)
    (e : P.bottSamelsonObj cs y ⟶ P.bottSamelsonObj cs y) :
    P.IsHardLefschetzTensor cs ρ y s 0 e ↔ ((P.bottSamelsonObj cs (y ++ [s])).lefschetzOperator
      ρ).IsHardLefschetz ((P.bottSamelsonObj cs (y ++ [s])).barGrading
        (P.tensorSimpleSummand cs y s e)) := by
  unfold IsHardLefschetzTensor
  rw [deformedLefschetzOperator_zero]

/-- Degenerate case: `hL(x,s)_ζ` holds for the zero projector, for every `ζ`.
Catalogue: rt-not-zeta-deformed-hard-lefschetz-hl-zeta. -/
theorem isHardLefschetzTensor_zero_proj (y : List B) (s : B) (ζ : ℝ) :
    P.IsHardLefschetzTensor cs ρ y s ζ 0 := by
  unfold IsHardLefschetzTensor
  rw [tensorSimpleSummand_zero, Submodule.bot_coe]
  exact isHardLefschetz_barGrading_zero _ _ _ _

/-- Degenerate case: `HR(x,s)_ζ` holds for the zero projector, for every `ζ`.
Catalogue: rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
theorem isHodgeRiemannTensor_zero_proj (y : List B) (s : B) (ζ : ℝ) :
    P.IsHodgeRiemannTensor cs ρ y s ζ 0 := by
  unfold IsHodgeRiemannTensor
  rw [tensorSimpleSummand_zero, Submodule.bot_coe]
  exact isSignedHodgeRiemann_of_bot _ _ _ _ (barGrading_zero _ _ _)

/-- `HR̄(1,s)_ζ` is `HR(∅,s)_ζ` for the projectors onto `B_1` in `BS(∅)`: `∅` is the only reduced
expression of `1`.
Catalogue: rt-not-hr-bar-hr-all-reduced-expressions,
rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
theorem isHodgeRiemannTensorBar_one_iff (s : B) (ζ : ℝ) :
    P.IsHodgeRiemannTensorBar cs ρ s ζ 1 ↔
      ∀ e : P.bottSamelsonObj cs [] ⟶ P.bottSamelsonObj cs [],
        P.IsIndecomposableProjector cs [] e → P.IsHodgeRiemannTensor cs ρ [] s ζ e := by
  refine ⟨fun H e he ↦ H [] e he cs.wordProd_nil, fun H y e he hy ↦ ?_⟩
  have hlen : y.length = 0 := by rw [← he.reduced.eq, hy, cs.length_one]
  obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hlen
  exact H e he

/-- Vacuous case: `HR̄(x,s)_ζ` holds when `B_x` has no model `im e ⊂⊕ BS(x̲)`.
Catalogue: rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
theorem isHodgeRiemannTensorBar_of_no_projector (s : B) (ζ : ℝ) (x : W)
    (hx : ∀ (y : List B) (e : P.bottSamelsonObj cs y ⟶ P.bottSamelsonObj cs y),
      P.IsIndecomposableProjector cs y e → cs.wordProd y ≠ x) :
    P.IsHodgeRiemannTensorBar cs ρ s ζ x :=
  fun y e he hy ↦ absurd hy (hx y e he)

end Real

/-- `1̄` spans `B̄S(s)^{-1}` inside `(B̄_1 B_s)^{-1} = B̄S(∅ s)^{-1}`, and `1̄ ≠ 0`. -/
private theorem mkQ_one_mem_tensor (s : Fin 1) :
    (realA1.bottSamelsonObj csA ([] ++ [s])).rightPositive.mkQ 1 ∈
      (realA1.bottSamelsonObj csA ([] ++ [s])).barGrading
        (realA1.tensorSimpleSummand csA [] s (𝟙 _)) (-1) :=
  Submodule.subset_span ⟨1, ⟨one_mem_tensorSimpleSummand_id _ _ _ _,
    one_mem_grading_bottSamelsonObj realA1 csA ([] ++ [s])⟩, rfl⟩

private theorem mkQ_one_ne_zero_tensor (s : Fin 1) :
    (realA1.bottSamelsonObj csA ([] ++ [s])).rightPositive.mkQ 1 ≠ 0 := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  exact mkQ_one_ne_zero [0] 0 (by decide)

/-- Non-instance: `hL` fails at `ρ = 0` for the model `B_s = BS(s)` (identity projector):
`B̄_s^{-1} ∋ 1̄ ≠ 0` and `ρ 1̄ = 0`.
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem not_isHardLefschetzAt_zero
    (he : realA1.IsIndecomposableProjector csA [0] (𝟙 _)) :
    ¬ realA1.IsHardLefschetzAt csA 0 (csA.simple 0) := fun H ↦ by
  have hL := H [0] (𝟙 _) he (csA.wordProd_singleton 0)
  rw [lefschetzOperator_zero_left] at hL
  refine not_isHardLefschetz_zero _ ?_ (mkQ_one_ne_zero [0] 0 (by decide)) hL
  exact Submodule.subset_span ⟨1, ⟨⟨1, rfl⟩, one_mem_grading_bottSamelsonObj realA1 csA [0]⟩, rfl⟩

/-- `α_s = 2 · id ≠ 0` in `R` on `A₁` over `ℝ` (evaluate at `1`: `2 ≠ 0`). -/
theorem root_ne_zero_realA1 : SymmetricAlgebra.ι ℝ (Dual ℝ ℝ) (realA1.root 0) ≠ 0 := fun H ↦ by
  have := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℝ ℝ 1)) H
  simp only [realA1, nsmul_eq_mul, Nat.cast_ofNat, Fin.isValue, SymmetricAlgebra.lift_ι_apply,
    Dual.eval_apply, End.mul_apply, LinearMap.id_coe, id_eq, End.ofNat_apply, mul_one, map_zero,
    OfNat.ofNat_ne_zero] at this

/-- The identity of `BS(s)` is a projector onto `B_s` on `A₁` over `ℝ` (`B_s = BS(s)`
indecomposable, `R = Sym(𝔥^*)` a domain, `α_s ≠ 0`).
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem isIndecomposableProjector_id_realA1 : realA1.IsIndecomposableProjector csA [0] (𝟙 _) :=
  BottSamelsonSanity.isIndecomposableProjector_simple realA1 csA 0 LinearMap.id rfl
    root_ne_zero_realA1 fun _ _ ↦ Subsingleton.elim _ _

/-- Non-instance: `hL(s)` fails at `ρ = 0` on `A₁` over `ℝ`, unconditionally (the model
`B_s = BS(s)`, identity projector: `B̄_s^{-1} ∋ 1̄ ≠ 0` and `ρ 1̄ = 0`).
Catalogue: rt-not-abbreviation-hl-hard-lefschetz-bx. -/
theorem not_isHardLefschetzAt_simple : ¬ realA1.IsHardLefschetzAt csA 0 (csA.simple 0) :=
  not_isHardLefschetzAt_zero isIndecomposableProjector_id_realA1

/-- Non-instance: `hL(1,s)_ζ` fails at `ρ = 0`, for every `ζ` (`L_ζ = 0`, `(B̄_1B_s)^{-1} ≠ 0`).
Catalogue: rt-not-hard-lefschetz-condition-hl-bxbs. -/
theorem not_isHardLefschetzTensor_zero_left (s : Fin 1) (ζ : ℝ) :
    ¬ realA1.IsHardLefschetzTensor csA 0 [] s ζ (𝟙 _) := by
  unfold IsHardLefschetzTensor
  rw [deformedLefschetzOperator_zero_left]
  exact not_isHardLefschetz_zero _ (mkQ_one_mem_tensor s) (mkQ_one_ne_zero_tensor s)

/-- `ζ` matters: `hL(1,s)_ζ` fails at `ζ = -1` for every `ρ` (`L_{-1} = (1 - 1) ρ = 0` on `RB_s`),
while `hL(1,s)_0` for `ρ = t` is Theorem 1.3 for `B_s`.
Catalogue: rt-not-zeta-deformed-hard-lefschetz-hl-zeta. -/
theorem not_isHardLefschetzTensor_neg_one (ρ : Dual ℝ ℝ) (s : Fin 1) :
    ¬ realA1.IsHardLefschetzTensor csA ρ [] s (-1) (𝟙 _) := by
  unfold IsHardLefschetzTensor
  rw [deformedLefschetzOperator_nil_neg_one]
  exact not_isHardLefschetz_zero _ (mkQ_one_mem_tensor s) (mkQ_one_ne_zero_tensor s)

/-- Non-instance: `HR(1,s)_ζ` fails at `ρ = 0`, for every `ζ` (`⟨1̄, L_ζ 1̄⟩ = 0` on
`P^{-1} ∋ 1̄ ≠ 0`).
Catalogue: rt-not-hodge-riemann-relations-hr-bxbs. -/
theorem not_isHodgeRiemannTensor_zero_left (s : Fin 1) (ζ : ℝ) :
    ¬ realA1.IsHodgeRiemannTensor csA 0 [] s ζ (𝟙 _) := by
  unfold IsHodgeRiemannTensor
  rw [deformedLefschetzOperator_zero_left]
  exact not_isSignedHodgeRiemann_zero _ _ _ (mkQ_one_mem_tensor s) (mkQ_one_ne_zero_tensor s)

/-- `ζ` matters: `HR(1,s)_ζ` fails at `ζ = -1` for every `ρ` (`L_{-1} = 0` on `RB_s`), while
`HR(1,s)_0` for `ρ = t` is Theorem 1.4 for `B_s`.
Catalogue: rt-not-zeta-deformed-hodge-riemann-relations-hr-zeta. -/
theorem not_isHodgeRiemannTensor_neg_one (ρ : Dual ℝ ℝ) (s : Fin 1) :
    ¬ realA1.IsHodgeRiemannTensor csA ρ [] s (-1) (𝟙 _) := by
  unfold IsHodgeRiemannTensor
  rw [deformedLefschetzOperator_nil_neg_one]
  exact not_isSignedHodgeRiemann_zero _ _ _ (mkQ_one_mem_tensor s) (mkQ_one_ne_zero_tensor s)

/-- Non-instance: `HR̄(1,s)_ζ` fails at `ρ = 0`, for every `ζ`, once the identity of `BS(∅)` is a
projector onto `B_1` (`∅` is the only reduced expression of `1`; `L_ζ = 0` on `RB_s`).
Catalogue: rt-not-hr-bar-hr-all-reduced-expressions,
rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
theorem not_isHodgeRiemannTensorBar_zero_one
    (he : realA1.IsIndecomposableProjector csA [] (𝟙 _)) (ζ : ℝ) :
    ¬ realA1.IsHodgeRiemannTensorBar csA 0 0 ζ 1 := fun H ↦
  not_isHodgeRiemannTensor_zero_left 0 ζ
    ((isHodgeRiemannTensorBar_one_iff (P := realA1) (cs := csA) 0 0 ζ).1 H _ he)

/-- Non-instance: `HR̄(s,s)_ζ` fails at `ρ = 0` on `A₁` over `ℝ`, for every `ζ`, unconditionally:
for the model `B_s = BS(s)` (identity projector), `1̄ ≠ 0` lies in degree `-2` of
`im(𝟙 ⊗ id) ⊂ B̄S(ss)` and `L_ζ = 0`.
Catalogue: rt-not-hr-bar-hr-all-reduced-expressions,
rt-not-hr-bar-zeta-hr-zeta-all-reduced-expressions. -/
theorem not_isHodgeRiemannTensorBar_zero_simple (ζ : ℝ) :
    ¬ realA1.IsHodgeRiemannTensorBar csA 0 0 ζ (csA.simple 0) := fun H ↦ by
  have hT := H [0] (𝟙 _) isIndecomposableProjector_id_realA1 (csA.wordProd_singleton 0)
  unfold IsHodgeRiemannTensor at hT
  rw [deformedLefschetzOperator_zero_left] at hT
  refine not_isSignedHodgeRiemann_zero_of_mem _ _ _ (i := 2) two_ne_zero ?_
    (mkQ_one_ne_zero ([0] ++ [0]) 0 (by decide)) hT
  exact Submodule.subset_span ⟨1, ⟨one_mem_tensorSimpleSummand_id _ _ _ _,
    one_mem_grading_bottSamelsonObj realA1 csA ([0] ++ [0])⟩, rfl⟩

end CoxeterMatrix.Realization
