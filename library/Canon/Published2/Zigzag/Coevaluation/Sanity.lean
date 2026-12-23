/-
Tests for the coevaluation of the functors `M ↦ P_i ⊗ₖ e_i M` over the zigzag algebra.
-/
import Canon.Lemmas.GradedModule.Examples
import Canon.Published2.Zigzag.Coevaluation
import Canon.Zigzag.Algebra.Sanity

/-!
# Tests for the coevaluation over the zigzag algebra

The shift of the grading is the one of all graded modules, and it raises degrees.  In the image of
the regular module the generator `e_i ⊗ e_i` has degree `-2`.  The coevaluation is determined by a
universal property: linear maps from `M` to `P_i ⊗ V` are linear maps from `e_i M` to `V`.  Its
composite with the multiplication is the multiplication by a central element.
-/

namespace Published2.ZigzagCoevaluationSanity

universe u v

open CategoryTheory TensorProduct ZigzagAlgebra Zigzag

variable {k : Type u} [Field k] {m : ℕ}

/-- The shift of the grading is that of the category of all graded modules. -/
theorem gradingShift_comp_ι (a : ℤ) : gradingShift k m a ⋙ (finiteModules k m).ι =
    (finiteModules k m).ι ⋙ shiftFunctor (GradedModuleCatB (grading k m)) a :=
  rfl

/-- An element of degree `n` of `M` has degree `n + a` in `M{a}`. -/
theorem part_gradingShift (a n : ℤ) (M : ZigzagAlgebra.ModuleCat k m) :
    ((gradingShift k m a).obj M).part (n + a) = M.part n :=
  congrArg M.part (add_sub_cancel_right n a)

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) : IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) : SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

/-- In the image of the regular module the generator `e_i ⊗ e_i` has degree `-2`. -/
theorem tmul_mem_shiftedTensor (i : Fin m) :
    ((⟨e i, e_mul_self i⟩ : projectiveIdeal (k := k) i) ⊗ₜ[k]
      (⟨e i, e_mul_self i⟩ : idemPart i (GradedModuleCatB.regular (grading k m)))) ∈
        ((shiftedTensor i).obj ⟨GradedModuleCatB.regular (grading k m),
          GradedModuleCatB.isFGProjective_regular.1⟩).obj.deg (-2) :=
  HomogeneousModuleCat.tmul_mem_tensorPart (p := 0) (q := 0) (e_mem_grading i) (e_mem_grading i)

/-- The natural transformation consists of the coevaluation maps. -/
theorem coevaluation_app (i : Fin m) (M : ZigzagAlgebra.ModuleCat k m) (x : M.obj) :
    ((coevaluation i).app M).hom.1 x = coevaluationMap i M.obj x :=
  rfl

/-- The composite with the multiplication is the multiplication by the sum of twice the loop at `i`
and of the loops at the neighbours of `i`. -/
theorem evaluationMap_coevaluationMap (i : Fin m) (M : GradedModuleCatB (grading k m)) (x : M) :
    evaluationMap i M (coevaluationMap i M x) =
      (X i + X i + ∑ j : {j : Fin m // (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j}, X j.1 :
        ZigzagAlgebra k m) • x := by
  have h (j : Nbr i) :
      (path ⟨(j, i), j.2⟩ * path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) = X j.1 := by
    rw [ZigzagAlgebra.Sanity.path_mul_path]
    simp
  simp only [coevaluationMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, add_smul,
    Finset.sum_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · change (e i : ZigzagAlgebra k m) • (X i : ZigzagAlgebra k m) • x = _
    rw [← mul_smul, e_mul_X]
  · change (X i : ZigzagAlgebra k m) • (e i : ZigzagAlgebra k m) • x = _
    rw [← mul_smul, X_mul_e]
  · change (path ⟨(j, i), j.2⟩ : ZigzagAlgebra k m) •
      (path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) • x = _
    rw [← mul_smul, h]

/-- The coefficient of the loop on the first factor of `P_i ⊗ V`. -/
private noncomputable def loopPart (i : Fin m) (V : Type v) [AddCommGroup V] [Module k V] :
    projectiveIdeal (k := k) i ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift
    { toFun p := p.1.loop i • LinearMap.id
      map_add' p q := add_smul (p.1.loop i) (q.1.loop i) _
      map_smul' c p := mul_smul c (p.1.loop i) _ }

private theorem eq_sum_loopPart (i : Fin m) {V : Type v} [AddCommGroup V] [Module k V]
    (t : projectiveIdeal (k := k) i ⊗[k] V) :
    t = ⟨e i, e_mul_self i⟩ ⊗ₜ loopPart i V ((X i : ZigzagAlgebra k m) • t) +
      ⟨X i, X_mul_e i⟩ ⊗ₜ loopPart i V ((e i : ZigzagAlgebra k m) • t) +
      ∑ j : Nbr i, ⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ ⊗ₜ
        loopPart i V ((path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) • t) := by
  induction t with
  | zero => simp
  | add s t hs ht =>
    conv_lhs => rw [hs, ht]
    simp only [smul_add, map_add, tmul_add, Finset.sum_add_distrib]
    abel
  | tmul p v =>
    have hl (a : ZigzagAlgebra k m) : loopPart i V (a • p ⊗ₜ v) = (a * p.1).loop i • v := rfl
    have h1 : ((X i : ZigzagAlgebra k m) * p.1).loop i = p.1.idem i := by
      rw [X_mul]
      simp [X]
    have h2 (j : Nbr i) : ((path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) * p.1).loop i =
        p.1.arrow ⟨(j, i), j.2⟩ := by
      rw [path_mul]
      simp [path, X]
    have h3 : ((e i : ZigzagAlgebra k m) * p.1).loop i = p.1.loop i := by simp [e, arrowAt]
    have hp : p = p.1.idem i • ⟨e i, e_mul_self i⟩ + p.1.loop i • ⟨X i, X_mul_e i⟩ +
        ∑ j : Nbr i, p.1.arrow ⟨(j, i), j.2⟩ • ⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ := by
      refine Subtype.ext ?_
      conv_lhs => rw [← (p.2 : p.1 * e i = p.1), mul_e]
      simp
    simp only [hl, h1, h2, h3, tmul_smul]
    conv_lhs => rw [hp]
    simp only [add_tmul, sum_tmul, smul_tmul']

/-- **Universal property**: each linear map over the zigzag algebra from `M` to a module `P_i ⊗ₖ V`
comes from exactly one linear map `e_i M → V` over the field. -/
theorem existsUnique_comp_coevaluationMap (i : Fin m) (M : GradedModuleCatB (grading k m))
    {V : Type v} [AddCommGroup V] [Module k V]
    (f : M →ₗ[ZigzagAlgebra k m] projectiveIdeal (k := k) i ⊗[k] V) :
    ∃! g : idemPart i M →ₗ[k] V,
      f = TensorProduct.AlgebraTensorModule.map LinearMap.id g ∘ₗ coevaluationMap i M := by
  refine ⟨loopPart i V ∘ₗ f.restrictScalars k ∘ₗ (idemPart i M).subtype, ?_, fun g hg => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [eq_sum_loopPart i (f x)]
    simp only [LinearMap.comp_apply, coevaluationMap, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      map_sum, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, ← map_smul]
    rfl
  · refine LinearMap.ext fun y => ?_
    have h : loopPart i V (TensorProduct.AlgebraTensorModule.map
        (LinearMap.id : _ →ₗ[ZigzagAlgebra k m] _) g (coevaluationMap i M y)) = g y := by
      have hl (a : projectiveIdeal (k := k) i) (v : V) :
          loopPart i V (a ⊗ₜ v) = a.1.loop i • v := rfl
      have hy : (⟨(e i : ZigzagAlgebra k m) • y.1, by rw [y.2]; exact y.2⟩ : idemPart i M) = y :=
        Subtype.ext y.2
      simp only [coevaluationMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum,
        TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, hl]
      simp [e, X, path]
      exact congrArg g hy
    rw [← h]
    exact congrArg (loopPart i V) (LinearMap.congr_fun hg y.1).symm

end Published2.ZigzagCoevaluationSanity
