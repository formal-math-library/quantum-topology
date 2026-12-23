/-
Tests for finite-dimensional type 1 modules, their Grothendieck group and tensor products.
-/
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.NodeZeroIndependence
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSignTensor
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorDrinfeldJimbo
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignCentral
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignWeight
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.QuantumGroup.QuantumAffineModule.Sanity
import Canon.QuantumGroup.QuantumAffineRepGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for type 1 modules

The trivial and the evaluation module, the rank of a class in the Grothendieck group, the paths to
the highest root in types `A₁` and `A₂` with the generators `e_0`, `f_0` along them, and tensor
products with the trivial module, of two evaluation modules at `q = 2` and at `q = i`, and modules
that are no objects of the category. In every indecomposable finite type with generic `q` the
tensor product exists, is unique up to isomorphism and does not depend on the path to the highest
root.
-/

namespace QuantumGroup

namespace QuantumAffineRepGroupSanity

open QuantumGroup.QuantumAffine TensorProduct

section General

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Example. The trivial module. -/
noncomputable def trivialModule : TypeOneModule C q :=
  @TypeOneModule.mk I C q (RepModule (trivialEnd C q)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ ℂ)) (QuantumAffineModuleSanity.trivial_isTypeOne C q)

/-- The trivial module is trivial. -/
theorem isTrivialModule_trivialModule : IsTrivialModule C q (trivialModule C q) := by
  refine ⟨Module.finrank_self ℂ, fun v i => ⟨?_, fun s r => ?_⟩⟩
  · change k C q 1 i • (show RepModule (trivialEnd C q) from v) = v
    rw [QuantumAffineModuleSanity.trivial_smul]
    simp [trivialHom, k, freeK, trivialGen]
    exact one_smul ℂ v
  · change x C q s i r • (show RepModule (trivialEnd C q) from v) = 0
    rw [QuantumAffineModuleSanity.trivial_smul]
    simp [trivialHom, x, freeX, trivialGen]
    exact zero_smul ℂ v

/-- Example. The module of dimension one on which every `k_i` acts by `-1`. It is of type 1 at a
root of unity for which `-1` is a power of every `q_i`. -/
noncomputable def signModule (y : I → ℤ) (hy : ∀ i, ((qPow C q i ^ y i : ℂˣ) : ℂ) = -1) :
    TypeOneModule C q :=
  @TypeOneModule.mk I C q (RepModule (signWeightEnd C q)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ ℂ)) <| by
      refine ⟨fun v => ?_, eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem y fun i => ?_⟩
      · change signWeightHom C q (cHalf C q 1) * (show ℂ from v) = v
        simp [signWeightHom, cHalf, freeC, signWeightGen]
        exact one_mul (show ℂ from v)
      · rw [hy i]
        change signWeightHom C q (k C q 1 i) * (show ℂ from v) = _
        simp [signWeightHom, k, freeK, signWeightGen]
        exact neg_one_mul (show ℂ from v)

/-- It is not trivial: on a trivial module the `k_i` act as the identity. -/
theorem not_isTrivialModule_signModule [Nonempty I] (y : I → ℤ)
    (hy : ∀ i, ((qPow C q i ^ y i : ℂˣ) : ℂ) = -1) :
    ¬ IsTrivialModule C q (signModule C q y hy) := by
  intro h
  have h1 : signWeightHom C q (k C q 1 (Classical.arbitrary I)) * 1 = 1 :=
    (h.2 (RepModule.of (signWeightEnd C q) 1) _).1
  norm_num [signWeightHom, k, freeK, signWeightGen] at h1

/-- When no `q_i` is a root of unity, the trivial modules are those of dimension one. -/
theorem isTrivialModule_iff_finrank (hq : ∀ i, ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1)
    (V : TypeOneModule C q) : IsTrivialModule C q V ↔ Module.finrank ℂ V = 1 :=
  ⟨fun h => h.1, QuantumAffineExampleModules.isTrivialModule_of_finrank_one C q hq V⟩

/-- On a type 1 module the central element acts as the identity, so that it is a module over the
quantum loop algebra. -/
theorem cHalf_smul (M : TypeOneModule C q) (v : M) : cHalf C q 1 • v = v :=
  M.typeOne.1 v

/-- Every module of the category is of type 1, so the module on which `c^{1/2}` acts as `-1`
gives none: it has no object with that carrier and action. -/
theorem isTypeOne_carrier (M : TypeOneModule C q) : QuantumAffine.IsTypeOne C q M.carrier :=
  M.typeOne

/-- A trivial module is not the zero module. -/
theorem finrank_pos_of_isTrivialModule {V : TypeOneModule C q} (h : IsTrivialModule C q V) :
    0 < Module.finrank ℂ V :=
  h.1.ge

/-- A short exact sequence gives an additive relation of the classes. -/
theorem of_eq_add {N M P : TypeOneModule C q} (f : N →ₗ[QuantumAffine C q] M)
    (g : M →ₗ[QuantumAffine C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g) :
    RepGroup.of C q M = RepGroup.of C q N + RepGroup.of C q P :=
  (QuotientAddGroup.eq_iff_sub_mem (N := repRelations C q)).2
    (AddSubgroup.subset_closure ⟨N, M, P, f, g, hf, hg, h, rfl⟩)

/-- There is an additive map on the Grothendieck group that gives the dimension, so the class
of a module determines its dimension and the group is not zero. -/
theorem exists_rank :
    ∃ ψ : RepGroup C q →+ ℤ, ∀ M, ψ (RepGroup.of C q M) = Module.finrank ℂ M := by
  let χ : FreeAbelianGroup (TypeOneModule C q) →+ ℤ :=
    FreeAbelianGroup.lift fun M => (Module.finrank ℂ M : ℤ)
  have hle : repRelations C q ≤ χ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨N, M, P, f, g, hf, hg, h, rfl⟩
    let f' := f.restrictScalars ℂ
    let g' := g.restrictScalars ℂ
    have h1 : Module.finrank ℂ M = Module.finrank ℂ N + Module.finrank ℂ P := by
      rw [← LinearMap.finrank_range_add_finrank_ker g',
        LinearMap.range_eq_top.2 (show Function.Surjective g' from hg), finrank_top,
        LinearMap.exact_iff.1 (show Function.Exact f' g' from h),
        LinearMap.finrank_range_of_inj (f := f') hf, add_comm]
    simp [χ, h1]
  exact ⟨QuotientAddGroup.lift _ χ hle, fun M => FreeAbelianGroup.lift_apply_of _ M⟩

/-- A class determines the trace of every element of the algebra on the module: the relations
come from sequences of module maps, not only of linear maps. -/
theorem exists_trace (z : QuantumAffine C q) :
    ∃ ψ : RepGroup C q →+ ℂ,
      ∀ M, ψ (RepGroup.of C q M) = LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M z) := by
  let χ : FreeAbelianGroup (TypeOneModule C q) →+ ℂ :=
    FreeAbelianGroup.lift fun M => LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M z)
  have hle : repRelations C q ≤ χ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨N, M, P, f, g, hf, hg, h, rfl⟩
    set f' := f.restrictScalars ℂ
    set g' := g.restrictScalars ℂ
    obtain ⟨s, hs⟩ := g'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
    let e : M →ₗ[ℂ] M := LinearMap.id - s.comp g'
    have he : ∀ m, e m ∈ LinearMap.range f' := fun m =>
      (h _).1 (by
        show g' (m - s (g' m)) = 0
        rw [map_sub, show g' (s (g' m)) = g' m from LinearMap.congr_fun hs _, sub_self])
    let r : M →ₗ[ℂ] N := (LinearEquiv.ofInjective f' hf).symm.toLinearMap.comp (e.codRestrict _ he)
    have hfr : f'.comp r = e := LinearMap.ext fun m => congrArg Subtype.val
      ((LinearEquiv.ofInjective f' hf).apply_symm_apply ⟨e m, he m⟩)
    have hrf : r.comp f' = LinearMap.id := LinearMap.ext fun n => hf (by
      show (f'.comp r) (f' n) = f' n
      rw [hfr]
      show f' n - s (g' (f' n)) = f' n
      rw [show g' (f' n) = 0 from (h (f n)).2 ⟨n, rfl⟩, map_zero, sub_zero])
    set A := Algebra.lsmul ℂ ℂ M z
    have hN : A.comp f' = f'.comp (Algebra.lsmul ℂ ℂ N z) :=
      LinearMap.ext fun n => (f.map_smul z n).symm
    have hP : g'.comp A = (Algebra.lsmul ℂ ℂ P z).comp g' :=
      LinearMap.ext fun m => g.map_smul z m
    have hA : A = A.comp (f'.comp r) + A.comp (s.comp g') := by
      rw [hfr, ← LinearMap.comp_add, sub_add_cancel, LinearMap.comp_id]
    have hn : LinearMap.trace ℂ M (A.comp (f'.comp r)) =
        LinearMap.trace ℂ N (Algebra.lsmul ℂ ℂ N z) := by
      rw [← LinearMap.comp_assoc, hN, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hrf,
        LinearMap.id_comp]
    have hp : LinearMap.trace ℂ M (A.comp (s.comp g')) =
        LinearMap.trace ℂ P (Algebra.lsmul ℂ ℂ P z) := by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hP,
        LinearMap.comp_assoc, hs, LinearMap.comp_id]
    have ht : LinearMap.trace ℂ M A = LinearMap.trace ℂ N (Algebra.lsmul ℂ ℂ N z) +
        LinearMap.trace ℂ P (Algebra.lsmul ℂ ℂ P z) := by
      rw [hA, map_add, hn, hp]
    simp [χ, A, ht]
  exact ⟨QuotientAddGroup.lift _ χ hle, fun M => FreeAbelianGroup.lift_apply_of _ M⟩

/-- The class of the trivial module is not zero, and is not twice itself. -/
theorem of_trivialModule_ne_zero : RepGroup.of C q (trivialModule C q) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_rank C q
  intro h
  have := hψ (trivialModule C q)
  rw [h, map_zero, show Module.finrank ℂ (trivialModule C q) = 1 from
    (isTrivialModule_trivialModule C q).1] at this
  simp at this

/-- The classes of modules generate the Grothendieck group. -/
theorem closure_range_of : AddSubgroup.closure (Set.range (RepGroup.of C q)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem (AddSubgroup.closure (Set.range (RepGroup.of C q)))
  | of M => exact AddSubgroup.subset_closure ⟨M, rfl⟩
  | neg M ih => exact neg_mem ih
  | add y z hy hz => exact add_mem hy hz

/-- For `q_i ≠ ±1` the other Cartan generators are forced on a trivial module: `φ^+_{i,n}` with
`n ≠ 0` kills it. -/
theorem phi_smul_of_isTrivialModule {V : TypeOneModule C q} (h : IsTrivialModule C q V) (i : I)
    (hi : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) {n : ℕ} (hn : n ≠ 0) (v : V) :
    phi C q 1 i n • v = 0 := by
  have hr := congrArg (fun z => z • v) (mk_eq_of_rel (C := C) (q := q)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, (n : ℤ), 0, rfl, rfl⟩))
  have hx : ∀ s r (w : V), x C q s i r • w = 0 := fun s r w => (h.2 w i).2 s r
  have hneg : freePhi C q (-1) i (n : ℤ) = 0 := by
    rw [freePhi, if_neg]
    simp
    omega
  simp only [map_sub, map_mul, map_smul, sub_smul, mul_smul, smul_assoc, ← x.eq_1, hx, sub_zero,
    add_zero, hneg, map_zero, mul_zero, zero_smul, ← cHalfPow.eq_1,
    cHalfPow_smul V.typeOne.1] at hr
  rw [eq_comm, smul_eq_zero_iff_right (inv_ne_zero hi)] at hr
  exact hr

/-- The countable sum of trivial modules. -/
noncomputable abbrev trivialSumEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ) :=
  (Algebra.lsmul ℂ ℂ (ℕ →₀ ℂ)).comp (trivialHom C q)

/-- The action on the countable sum of trivial modules. -/
theorem trivialSum_smul (z : QuantumAffine C q) (w : RepModule (trivialSumEnd C q)) :
    z • w = trivialHom C q z • w :=
  rfl

/-- Non-example. The countable sum of trivial modules is of type 1 and is isomorphic to no object:
the objects are finite-dimensional. -/
theorem trivialSum_not_object :
    QuantumAffine.IsTypeOne C q (RepModule (trivialSumEnd C q)) ∧ ∀ M : TypeOneModule C q,
      IsEmpty (M ≃ₗ[QuantumAffine C q] RepModule (trivialSumEnd C q)) := by
  refine ⟨⟨fun w => ?_, eq_top_iff.2 fun w _ => Submodule.mem_iSup_of_mem 0 fun i => ?_⟩,
    fun M => ⟨fun e => ?_⟩⟩
  · rw [trivialSum_smul]
    simp [trivialHom, cHalf, freeC, trivialGen]
  · rw [trivialSum_smul]
    simp [trivialHom, k, freeK, trivialGen]
  · have : Module.Finite ℂ (RepModule (trivialSumEnd C q)) :=
      Module.Finite.equiv (e.restrictScalars ℂ)
    have h : Module.Finite ℂ (ℕ →₀ ℂ) := this
    exact (Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))) h

/-- Non-example. The one-dimensional module on which `c^{1/2}` acts as `-1` is isomorphic to no
object. -/
theorem signCentral_not_object (M : TypeOneModule C q) :
    IsEmpty (M ≃ₗ[QuantumAffine C q] RepModule (signCentralEnd C q)) := by
  refine ⟨fun e => ?_⟩
  have h := congrArg e (M.typeOne.1 (e.symm (RepModule.of (signCentralEnd C q) (1 : ℂ))))
  rw [map_smul, e.apply_symm_apply] at h
  have h1 : signCentralHom C q (cHalf C q 1) * (1 : ℂ) = 1 := h
  simp [signCentralHom, cHalf, freeC, signCentralGen] at h1
  norm_num at h1

/-- Non-example. The one-dimensional module on which the `k_i` act as `-1` is isomorphic to no
object, if `-1` is no power of some `q_i`: the weights are the `q_i^n`. -/
theorem signWeight_not_object (i : I) (hi : ∀ n : ℤ, ((qPow C q i ^ n : ℂˣ) : ℂ) ≠ -1)
    (M : TypeOneModule C q) :
    IsEmpty (M ≃ₗ[QuantumAffine C q] RepModule (signWeightEnd C q)) := by
  refine ⟨fun e => QuantumAffineModuleSanity.signWeight_not_isTypeOne C q i hi
    ⟨fun w => ?_, eq_top_iff.2 fun w _ => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [← map_smul, M.typeOne.1]
  · obtain ⟨v, rfl⟩ := e.surjective w
    refine Submodule.iSup_induction _ (motive := fun v => e v ∈
        ⨆ y, QuantumAffine.weightSpace C q (RepModule (signWeightEnd C q)) y)
      (M.typeOne.2.symm ▸ Submodule.mem_top (x := v))
      (fun y u hu => Submodule.mem_iSup_of_mem y fun j => ?_) (by simp) fun a b ha hb => by
        rw [map_add]; exact add_mem ha hb
    rw [← map_smul, hu j]
    exact map_smul (e.restrictScalars ℂ) _ _

/-- For `q` not a root of unity an object is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace [DecidableEq (I → ℤ)] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (M : TypeOneModule C q) : DirectSum.IsInternal (QuantumAffine.weightSpace C q M) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨QuantumAffine.iSupIndep_weightSpace hq, M.typeOne.2⟩

end General

section SlTwo

variable (q a : ℂˣ)

/-- The simple root and its negative are the roots of `A₁`. -/
theorem roots_A1 (β : Fin 1 → ℤ) :
    β ∈ (CartanDatum.typeA 1).roots ↔ β 0 = 1 ∨ β 0 = -1 := by
  constructor
  · rintro ⟨α, ⟨i, hi, -⟩, h⟩
    induction h with
    | refl => exact Or.inl (Fin.eq_zero i ▸ hi)
    | tail _ h ih =>
      obtain ⟨j, hj, -⟩ := h
      rw [Fin.eq_zero j] at hj
      simp [CartanDatum.toWeight, CartanDatum.simpleRoot,
        (CartanDatum.typeA 1).cartan_diag] at hj
      omega
  · intro h
    refine ⟨fun _ => 1, ⟨0, rfl, fun j hj => absurd (Fin.eq_zero j) hj⟩, ?_⟩
    rcases h with h | h
    · rw [show β = fun _ => 1 from funext fun j => Fin.eq_zero j ▸ h]
    · refine Relation.ReflTransGen.single ⟨0, ?_, fun j hj => absurd (Fin.eq_zero j) hj⟩
      simp [CartanDatum.toWeight, CartanDatum.simpleRoot, (CartanDatum.typeA 1).cartan_diag, h]

/-- A greatest root is the highest root. -/
theorem highestRoot_eq {I : Type} [Fintype I] (C : CartanDatum I) {θ : I → ℤ} (hθ : θ ∈ C.roots)
    (h : ∀ β ∈ C.roots, β ≤ θ) : C.highestRoot = θ := by
  have hex : ∃ t ∈ C.roots, ∀ β ∈ C.roots, β ≤ t := ⟨θ, hθ, h⟩
  rw [CartanDatum.highestRoot, CartanDatum.greatestRoot, dif_pos hex]
  exact le_antisymm (h _ hex.choose_spec.1) (hex.choose_spec.2 _ hθ)

/-- The empty list is the path to the highest root of `A₁`, and `[0]` is none. -/
theorem isHighestRootPath_A1 :
    IsHighestRootPath (CartanDatum.typeA 1) [] 0 ∧
      ¬ IsHighestRootPath (CartanDatum.typeA 1) [0] 0 := by
  have hone : pathSum ([] : List (Fin 1)) 0 0 = 1 := by simp [pathSum]
  refine ⟨⟨fun l hl => ?_, ?_⟩, fun h => ?_⟩
  · rw [List.suffix_nil.1 hl]
    exact (roots_A1 _).2 (Or.inl hone)
  · refine (highestRoot_eq _ ((roots_A1 _).2 (Or.inl hone)) fun β hβ j => ?_).symm
    rw [Fin.eq_zero j, hone]
    rcases (roots_A1 β).1 hβ with h | h <;> simp [h]
  · have := (roots_A1 _).1 (h.1 [0] (List.suffix_refl _))
    simp [pathSum] at this

/-- Value. For `sl(2)` the generators of the node `0` are `x^-_1 k⁻¹` and `k x^+_{-1}`. -/
theorem eZero_A1 :
    eZero (CartanDatum.typeA 1) q [] 0 =
        x (CartanDatum.typeA 1) q (-1) 0 1 * k (CartanDatum.typeA 1) q (-1) 0 ∧
      fZero (CartanDatum.typeA 1) q [] 0 =
        k (CartanDatum.typeA 1) q 1 0 * x (CartanDatum.typeA 1) q 1 0 (-1) := by
  have h : ∀ s : ℤˣ, kTheta (CartanDatum.typeA 1) q [] 0 s = k (CartanDatum.typeA 1) q s 0 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  constructor <;> simp [eZero, fZero, h]

variable (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
  ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0)

/-- Example. The evaluation module of quantum affine `sl(2)`. -/
noncomputable def evalModule : TypeOneModule (CartanDatum.typeA 1) q :=
  @TypeOneModule.mk _ _ q (RepModule (evalEnd (CartanDatum.typeA 1) q a hv)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)))
    (QuantumAffineModuleSanity.eval_isTypeOne _ q a hv)

/-- Value. On the evaluation module the lowering operator twice in a row is zero: along `[0]` the
operator `w⁻` sends `x^-_1` to a product of two lowering operators. -/
theorem evalRep_eZero_twice :
    evalRep (CartanDatum.typeA 1) q a hv (eZero (CartanDatum.typeA 1) q [0] 0) = 0 := by
  have h : evalRep (CartanDatum.typeA 1) q a hv
      ([0].foldr (wOperator (CartanDatum.typeA 1) q (-1)) (x (CartanDatum.typeA 1) q (-1) 0 1)) =
        0 := by
    simp only [List.foldr_cons, List.foldr_nil, wOperator, map_mul, map_sub]
    ext m n
    fin_cases m <;> fin_cases n <;>
      simp [evalRep, x, k, freeX, freeK, evalGen, Matrix.mul_apply, Fin.sum_univ_two]
  rw [eZero, map_mul, h, zero_mul]

/-- The evaluation module has dimension two, so it is not trivial. -/
theorem not_isTrivialModule_evalModule : ¬ IsTrivialModule _ q (evalModule q a hv) := by
  intro h
  have h2 : Module.finrank ℂ (evalModule q a hv) = 2 :=
    (Module.finrank_fin_fun ℂ : Module.finrank ℂ (Fin 2 → ℂ) = 2)
  exact absurd (h.1.symm.trans h2) (by norm_num)

/-- The trivial module is a unit on the left for the tensor product. -/
theorem isTensorProduct_trivial_left :
    IsTensorProduct _ q (trivialModule (CartanDatum.typeA 1) q) (evalModule q a hv)
      (evalModule q a hv) := by
  let T := trivialModule (CartanDatum.typeA 1) q
  let E := evalModule q a hv
  let val : T ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let φ : T ⊗[ℂ] E ≃ₗ[ℂ] E :=
    (TensorProduct.congr val (LinearEquiv.refl ℂ E)).trans (TensorProduct.lid ℂ E)
  refine ⟨[], 0, isHighestRootPath_A1.1, φ, fun v w => ?_⟩
  have hval : ∀ (z : QuantumAffine (CartanDatum.typeA 1) q) (v : T),
      val (z • v) = trivialHom (CartanDatum.typeA 1) q z * val v :=
    fun z v => QuantumAffineModuleSanity.trivial_smul _ q z v
  have hφ : ∀ (v : T) (u : E), φ (v ⊗ₜ u) = val v • u := fun v u => by simp [φ]
  have hcomm : ∀ (z : QuantumAffine (CartanDatum.typeA 1) q) (c : ℂ) (u : E),
      z • (c • u) = c • z • u := fun z c u => smul_comm z c u
  have hk : ∀ s : ℤˣ, trivialHom (CartanDatum.typeA 1) q
      (kTheta (CartanDatum.typeA 1) q [] 0 s) = 1 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit, trivialHom, k, freeK, trivialGen]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      simp [kUnit, trivialHom, k, freeK, trivialGen]
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩ <;>
    simp only [hφ, hcomm, map_add, hval, hk, eZero_A1 q, map_mul] <;>
    simp [trivialHom, k, x, freeK, freeX, trivialGen]

/-- A tensor product has the product of the dimensions. -/
theorem finrank_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {V W T : TypeOneModule C q} (h : IsTensorProduct C q V W T) :
    Module.finrank ℂ T = Module.finrank ℂ V * Module.finrank ℂ W := by
  obtain ⟨-, -, -, φ, -⟩ := h
  rw [← φ.finrank_eq, Module.finrank_tensorProduct]

/-- On a tensor product of two trivial modules the `k_i` act as the identity, so that the line on
which they act as `-1`, a type 1 module for `q = i`, is none. -/
theorem k_smul_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {V W T : TypeOneModule C q} (h : IsTensorProduct C q V W T)
    (hV : IsTrivialModule C q V) (hW : IsTrivialModule C q W) (i : I) (t : T) :
    k C q 1 i • t = t := by
  obtain ⟨l, j, -, φ, hφ⟩ := h
  obtain ⟨z, rfl⟩ := φ.surjective t
  induction z with
  | zero => rw [map_zero, smul_zero]
  | tmul v w => rw [(hφ v w).2.2.1 1 i, (hV.2 v i).1, (hW.2 w i).1]
  | add z z' hz hz' => rw [map_add, smul_add, hz, hz']

/-- The evaluation module is no tensor product of two trivial modules. -/
theorem not_isTensorProduct_trivial_trivial :
    ¬ IsTensorProduct _ q (trivialModule (CartanDatum.typeA 1) q)
      (trivialModule (CartanDatum.typeA 1) q) (evalModule q a hv) := by
  intro h
  have h1 := finrank_of_isTensorProduct h
  rw [(isTrivialModule_trivialModule _ q).1,
    show Module.finrank ℂ (evalModule q a hv) = 2 from
      (Module.finrank_fin_fun ℂ : Module.finrank ℂ (Fin 2 → ℂ) = 2)] at h1
  norm_num at h1

/-- Non-example. Tensoring with the trivial module keeps the evaluation point: the node `0` is
part of the product. -/
theorem not_isTensorProduct_trivial_eval (b : ℂˣ) (hab : a ≠ b) :
    ¬ IsTensorProduct _ q (trivialModule (CartanDatum.typeA 1) q) (evalModule q a hv)
      (evalModule q b hv) := by
  rintro ⟨l, j, hp, φ, hφ⟩
  obtain rfl := Fin.eq_zero j
  have hl : l = [] := by
    rcases l with _ | ⟨i, l⟩
    · rfl
    · obtain rfl := Fin.eq_zero i
      have h := congrFun (hp.2.trans isHighestRootPath_A1.1.2.symm) 0
      simp only [pathSum, List.count_cons_self, List.count_nil, if_true] at h
      omega
  subst hl
  let C := CartanDatum.typeA 1
  let one : trivialModule C q := RepModule.of (trivialEnd C q) (1 : ℂ)
  let g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    (RepModule.of (evalEnd C q b hv)).symm.toLinearMap.comp
      ((φ.toLinearMap.comp (TensorProduct.mk ℂ _ _ one)).comp
        (RepModule.of (evalEnd C q a hv)).toLinearMap)
  have key : ∀ z, (∀ w, φ (one ⊗ₜ (z • w)) = z • φ (one ⊗ₜ w)) →
      ∀ u, g (evalEnd C q a hv z u) = evalEnd C q b hv z (g u) := fun z hz u =>
    (congrArg (RepModule.of (evalEnd C q b hv)).symm (hz (RepModule.of (evalEnd C q a hv) u))).trans
      rfl
  have htriv : ∀ z, z • one = trivialHom C q z • one := fun z => rfl
  have hx : ∀ s r, trivialHom C q (x C q s 0 r) = 0 := fun s r => by
    simp [C, trivialHom, x, freeX, trivialGen]
  have hk : ∀ s, trivialHom C q (k C q s 0) = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [C, trivialHom, k, freeK, trivialGen]
  have fp := key (x C q 1 0 0) fun w => by
    refine ((hφ one w).1 0).trans ?_ |>.symm
    rw [htriv, hx, zero_smul, zero_tmul, zero_add]
  have fm := key (x C q (-1) 0 0) fun w => by
    refine ((hφ one w).2.1 0).trans ?_ |>.symm
    rw [htriv (k C q (-1) 0), htriv, hx, hk, zero_smul, zero_tmul, zero_add, one_smul]
  have f0 := key (eZero C q [] 0) fun w => by
    refine (hφ one w).2.2.2.1.trans ?_ |>.symm
    rw [htriv, (eZero_A1 q).1, map_mul, hx, zero_mul, zero_smul, zero_tmul, zero_add]
  have vals : ∀ (D : CartanDatum (Fin 1)) (c : ℂˣ)
      (hD : (qPow D q 0 : ℂ) - ((qPow D q 0)⁻¹ : ℂˣ) ≠ 0) (u : Fin 2 → ℂ),
      evalEnd D q c hD (x D q 1 0 0) u = ![u 1, 0] ∧
        evalEnd D q c hD (x D q (-1) 0 0) u = ![0, u 0] ∧
        evalEnd D q c hD (x D q (-1) 0 1 * k D q (-1) 0) u =
          ![0, (c : ℂ) * ((qPow D q 0 : ℂ)⁻¹ * u 0)] := fun D c hD u => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · funext p
      fin_cases p <;>
        simp [evalEnd_apply, evalRep, x, k, freeX, freeK, evalGen, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.mul_apply, mul_assoc]
  have val : ∀ (c : ℂˣ) (u : Fin 2 → ℂ),
      evalEnd C q c hv (x C q 1 0 0) u = ![u 1, 0] ∧
        evalEnd C q c hv (x C q (-1) 0 0) u = ![0, u 0] ∧
        evalEnd C q c hv (eZero C q [] 0) u = ![0, (c : ℂ) * ((q : ℂ)⁻¹ * u 0)] := fun c u => by
    have h := vals C c hv u
    rw [show qPow C q 0 = q by simp [C, qPow, CartanDatum.typeA, CartanDatum.ofSymm],
      ← (eZero_A1 q).1] at h
    exact h
  have h1 := fp ![1, 0]
  have h2 := fm ![1, 0]
  have h3 := f0 ![1, 0]
  rw [(val a _).1, (val b _).1] at h1
  rw [(val a _).2.1, (val b _).2.1] at h2
  rw [(val a _).2.2, (val b _).2.2] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1 h2 h3
  have hu1 : g ![1, 0] 1 = 0 := by
    rw [show (![0, 0] : Fin 2 → ℂ) = 0 by funext p; fin_cases p <;> rfl, map_zero] at h1
    simpa using (congrFun h1 0).symm
  rw [show (![0, (a : ℂ) * (q : ℂ)⁻¹] : Fin 2 → ℂ) = ((a : ℂ) * (q : ℂ)⁻¹) • ![0, 1] by
    funext p; fin_cases p <;> simp, map_smul, h2] at h3
  have h4 : (a : ℂ) * (q : ℂ)⁻¹ * g ![1, 0] 0 = b * ((q : ℂ)⁻¹ * g ![1, 0] 0) := by
    simpa using congrFun h3 1
  have hu0 : g ![1, 0] 0 ≠ 0 := fun h => by
    have hg : g ![1, 0] = 0 := by funext p; fin_cases p <;> assumption
    have hinj : one ⊗ₜ[ℂ] RepModule.of (evalEnd C q a hv) ![1, 0] = 0 :=
      φ.map_eq_zero_iff.1 ((RepModule.of (evalEnd C q b hv)).symm.map_eq_zero_iff.1 hg)
    let e : trivialModule C q ⊗[ℂ] evalModule q a hv ≃ₗ[ℂ] evalModule q a hv :=
      (TensorProduct.congr (show trivialModule C q ≃ₗ[ℂ] ℂ from LinearEquiv.refl ℂ ℂ)
        (LinearEquiv.refl ℂ _)).trans (TensorProduct.lid ℂ _)
    have he := (congrArg e hinj).trans (map_zero e)
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul] at he
    exact one_ne_zero (α := ℂ) (congrFun ((RepModule.of (evalEnd C q a hv)).map_eq_zero_iff.1
      ((one_smul ℂ _).symm.trans he)) 0)
  exact hab (Units.ext (mul_right_cancel₀ (mul_ne_zero (inv_ne_zero q.ne_zero) hu0)
    ((mul_assoc _ _ _).symm.trans h4)))

end SlTwo

section SlThree

/-- The roots of `A₂` are `±α_1`, `±α_2` and `±(α_1 + α_2)`. -/
theorem roots_A2 {β : Fin 2 → ℤ} (h : β ∈ (CartanDatum.typeA 2).roots) :
    β = ![1, 0] ∨ β = ![0, 1] ∨ β = ![1, 1] ∨ β = ![-1, 0] ∨ β = ![0, -1] ∨ β = ![-1, -1] := by
  simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨α, ⟨i, hi, hne⟩, h⟩ := h
  induction h with
  | refl =>
    fin_cases i
    · exact Or.inl ⟨hi, by simpa using hne 1 (by decide)⟩
    · exact Or.inr (Or.inl ⟨by simpa using hne 0 (by decide), hi⟩)
  | tail _ h ih =>
    obtain ⟨j, hj, hj'⟩ := h
    fin_cases j
    · have := hj' 1 (by decide)
      simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm,
        CartanMatrix.A, Fin.sum_univ_two] at hj
      omega
    · have := hj' 0 (by decide)
      simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm,
        CartanMatrix.A, Fin.sum_univ_two] at hj
      omega

/-- In type `A₂` the highest root is reached from `α_2` by adding `α_1`, and `α_2` alone is not
the highest root. -/
theorem isHighestRootPath_A2 :
    IsHighestRootPath (CartanDatum.typeA 2) [0] 1 ∧
      ¬ IsHighestRootPath (CartanDatum.typeA 2) [] 1 := by
  have h1 : pathSum ([] : List (Fin 2)) 1 = ![0, 1] := by
    funext j; fin_cases j <;> simp [pathSum]
  have h2 : pathSum [(0 : Fin 2)] 1 = ![1, 1] := by
    funext j; fin_cases j <;> simp [pathSum]
  have hr1 : ![0, 1] ∈ (CartanDatum.typeA 2).roots :=
    ⟨![0, 1], ⟨1, rfl, fun j hj => by fin_cases j <;> simp at hj ⊢⟩, Relation.ReflTransGen.refl⟩
  have hr2 : ![1, 1] ∈ (CartanDatum.typeA 2).roots := by
    refine ⟨![0, 1], ⟨1, rfl, fun j hj => by fin_cases j <;> simp at hj ⊢⟩,
      Relation.ReflTransGen.single ⟨0, ?_, fun j hj => by fin_cases j <;> simp at hj ⊢⟩⟩
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A, Fin.sum_univ_two]
  have htop : (CartanDatum.typeA 2).highestRoot = ![1, 1] :=
    highestRoot_eq _ hr2 fun β hβ j => by
      rcases roots_A2 hβ with h | h | h | h | h | h <;> subst h <;> fin_cases j <;> simp
  refine ⟨⟨fun l hl => ?_, by rw [h2, htop]⟩, fun h => ?_⟩
  · rcases List.suffix_cons_iff.1 hl with rfl | hl'
    · rwa [h2]
    · rw [List.suffix_nil.1 hl', h1]
      exact hr1
  · have := h.2
    rw [h1, htop] at this
    simpa using congrFun this 0

/-- Value. For `sl(3)` the generator `e_0` is the `q⁻¹`-commutator of `x^-_{1,0}` and `x^-_{2,1}`
times `k_θ⁻¹`. -/
theorem eZero_A2 (q : ℂˣ) :
    eZero (CartanDatum.typeA 2) q [0] 1 =
      (x (CartanDatum.typeA 2) q (-1) 0 0 * x (CartanDatum.typeA 2) q (-1) 1 1 -
        ((q⁻¹ : ℂˣ) : ℂ) • (x (CartanDatum.typeA 2) q (-1) 1 1 *
          x (CartanDatum.typeA 2) q (-1) 0 0)) *
        kTheta (CartanDatum.typeA 2) q [0] 1 (-1) := by
  have hq : qPow (CartanDatum.typeA 2) q 0 ^
      (((-1 : ℤˣ) : ℤ) * (CartanDatum.typeA 2).cartan 0 1) = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  have hx := k_mul_x (C := CartanDatum.typeA 2) (q := q) (-1) 0 1 1
  rw [hq] at hx
  have hk := k_mul_k_neg (C := CartanDatum.typeA 2) (q := q) (-1) 0
  rw [neg_neg] at hk
  have h : k (CartanDatum.typeA 2) q (-1) 0 * x (CartanDatum.typeA 2) q (-1) 1 1 *
      k (CartanDatum.typeA 2) q 1 0 =
        ((q⁻¹ : ℂˣ) : ℂ) • x (CartanDatum.typeA 2) q (-1) 1 1 := by
    have e : x (CartanDatum.typeA 2) q (-1) 1 1 * k (CartanDatum.typeA 2) q 1 0 =
        ((q⁻¹ : ℂˣ) : ℂ) •
          (k (CartanDatum.typeA 2) q 1 0 * x (CartanDatum.typeA 2) q (-1) 1 1) := by
      rw [hx, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, hk, one_mul]
  simp only [eZero, List.foldr_cons, List.foldr_nil, wOperator, neg_neg]
  rw [h, smul_mul_assoc]

/-- Value. For `sl(3)` the generator `f_0` is `k_θ` times the `q⁻¹`-commutator of `x^+_{1,0}` and
`x^+_{2,-1}`. -/
theorem fZero_A2 (q : ℂˣ) :
    fZero (CartanDatum.typeA 2) q [0] 1 =
      kTheta (CartanDatum.typeA 2) q [0] 1 1 *
        (x (CartanDatum.typeA 2) q 1 0 0 * x (CartanDatum.typeA 2) q 1 1 (-1) -
          ((q⁻¹ : ℂˣ) : ℂ) • (x (CartanDatum.typeA 2) q 1 1 (-1) *
            x (CartanDatum.typeA 2) q 1 0 0)) := by
  have hq : qPow (CartanDatum.typeA 2) q 0 ^
      (((1 : ℤˣ) : ℤ) * (CartanDatum.typeA 2).cartan 0 1) = q⁻¹ := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  have hk := k_mul_k_neg (C := CartanDatum.typeA 2) (q := q) 1 0
  have h : k (CartanDatum.typeA 2) q 1 0 * x (CartanDatum.typeA 2) q 1 1 (-1) *
      k (CartanDatum.typeA 2) q (-1) 0 =
        ((q⁻¹ : ℂˣ) : ℂ) • x (CartanDatum.typeA 2) q 1 1 (-1) := by
    rw [k_mul_x, hq, smul_mul_assoc, mul_assoc, hk, mul_one]
  simp only [fZero, List.foldr_cons, List.foldr_nil, wOperator]
  rw [h, smul_mul_assoc]

/-- The two paths to the highest root of `sl(3)` give the same generators of the node `0` up to
the sign, so a tensor product along one of them is one along the other. -/
theorem eZero_fZero_A2_path (q : ℂˣ) :
    eZero (CartanDatum.typeA 2) q [1] 0 = -eZero (CartanDatum.typeA 2) q [0] 1 ∧
      fZero (CartanDatum.typeA 2) q [1] 0 = -fZero (CartanDatum.typeA 2) q [0] 1 := by
  have hθ : ∀ s,
      kTheta (CartanDatum.typeA 2) q [1] 0 s = kTheta (CartanDatum.typeA 2) q [0] 1 s := by
    intro s
    have : pathSum [(1 : Fin 2)] 0 = pathSum [(0 : Fin 2)] 1 := by
      funext j; fin_cases j <;> simp [pathSum]
    simp only [kTheta, this]
  have hq : ∀ (s : ℤˣ) (i j : Fin 2), i ≠ j → qPow (CartanDatum.typeA 2) q i ^
      ((s : ℤ) * (CartanDatum.typeA 2).cartan i j) = q ^ (-(s : ℤ)) := by
    intro s i j hij
    fin_cases i <;> fin_cases j <;>
      simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] at hij ⊢
  have hw : ∀ (s : ℤˣ) (i j : Fin 2) (r : ℤ), i ≠ j →
      wOperator (CartanDatum.typeA 2) q s i (x (CartanDatum.typeA 2) q s j r) =
        x (CartanDatum.typeA 2) q s i 0 * x (CartanDatum.typeA 2) q s j r -
          ((q⁻¹ : ℂˣ) : ℂ) • (x (CartanDatum.typeA 2) q s j r *
            x (CartanDatum.typeA 2) q s i 0) := by
    intro s i j r hij
    have h := k_mul_x (C := CartanDatum.typeA 2) (q := q) s i j r
    rw [hq s i j hij] at h
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [wOperator]
      rw [h, smul_mul_assoc, mul_assoc, k_mul_k_neg, mul_one, smul_mul_assoc]
      simp
    · have hk := k_mul_k_neg (C := CartanDatum.typeA 2) (q := q) (-1) i
      rw [neg_neg] at hk
      have e : x (CartanDatum.typeA 2) q (-1) j r * k (CartanDatum.typeA 2) q 1 i =
          ((q⁻¹ : ℂˣ) : ℂ) •
            (k (CartanDatum.typeA 2) q 1 i * x (CartanDatum.typeA 2) q (-1) j r) := by
        rw [h, smul_smul, ← Units.val_mul]
        simp
      simp only [wOperator, neg_neg]
      rw [mul_assoc (k (CartanDatum.typeA 2) q (-1) i), e, mul_smul_comm, ← mul_assoc, hk, one_mul,
        smul_mul_assoc]
  have hrel : ∀ (s : ℤˣ) (i j : Fin 2) (r l : ℤ), i ≠ j →
      x (CartanDatum.typeA 2) q s i (r + 1) * x (CartanDatum.typeA 2) q s j l -
        ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ) • (x (CartanDatum.typeA 2) q s j l *
          x (CartanDatum.typeA 2) q s i (r + 1)) =
      ((q ^ (-(s : ℤ)) : ℂˣ) : ℂ) • (x (CartanDatum.typeA 2) q s i r *
          x (CartanDatum.typeA 2) q s j (l + 1)) -
        x (CartanDatum.typeA 2) q s j (l + 1) * x (CartanDatum.typeA 2) q s i r := by
    intro s i j r l hij
    have h := mk_eq_of_rel (C := CartanDatum.typeA 2) (q := q)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨s, i, j, r, l, rfl, rfl⟩)
    simpa [x, map_sub, map_mul, map_smul, hq s i j hij] using h
  have hi : (((q⁻¹ : ℂˣ) : ℂ)) * (q : ℂ) = 1 := by simp
  constructor
  · simp only [eZero, List.foldr_cons, List.foldr_nil, hθ, hw _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      hw _ _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    rw [← neg_mul]
    congr 1
    have h := hrel (-1) 0 1 0 0 (by decide)
    have hs : (q ^ (-((-1 : ℤˣ) : ℤ)) : ℂˣ) = q := by simp
    rw [hs, zero_add] at h
    have h' := congrArg (fun z => ((q⁻¹ : ℂˣ) : ℂ) • z) h
    simp only [smul_sub, smul_smul, hi, one_smul] at h'
    rw [← h', neg_sub]
  · simp only [fZero, List.foldr_cons, List.foldr_nil, hθ, hw _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      hw _ _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    rw [← mul_neg]
    congr 1
    have h := hrel 1 1 0 (-1) (-1) (by decide)
    have hs : (q ^ (-((1 : ℤˣ) : ℤ)) : ℂˣ) = q⁻¹ := by simp
    rw [hs, show (-1 : ℤ) + 1 = 0 from rfl] at h
    rw [h, neg_sub]

/-- Every path to the highest root of `sl(3)` gives the generators of the node `0` of the path
`[1]`, `2` up to one sign: the choice of path in a tensor product does not matter. -/
theorem eZero_fZero_A2_any_path (q : ℂˣ) (l : List (Fin 2)) (j : Fin 2)
    (h : IsHighestRootPath (CartanDatum.typeA 2) l j) :
    (∀ s, kTheta (CartanDatum.typeA 2) q l j s = kTheta (CartanDatum.typeA 2) q [0] 1 s) ∧
      ∃ ε : ℤˣ, eZero (CartanDatum.typeA 2) q l j =
          ((ε : ℤ) : ℂ) • eZero (CartanDatum.typeA 2) q [0] 1 ∧
        fZero (CartanDatum.typeA 2) q l j =
          ((ε : ℤ) : ℂ) • fZero (CartanDatum.typeA 2) q [0] 1 := by
  have hsum : pathSum l j = pathSum [(0 : Fin 2)] 1 :=
    h.2.trans isHighestRootPath_A2.1.2.symm
  refine ⟨fun s => by simp only [kTheta, hsum], ?_⟩
  have hlen : (l.count 0 : ℤ) + l.count 1 = 1 := by
    have h0 := congrFun hsum 0
    have h1 := congrFun hsum 1
    fin_cases j <;> simp [pathSum] at h0 h1 <;> omega
  have hl : l.length = 1 := by
    have hcount : ∀ m : List (Fin 2), m.length = m.count 0 + m.count 1 := fun m => by
      induction m with
      | nil => simp
      | cons x m ih => fin_cases x <;> simp [List.count_cons] <;> omega
    have := hcount l
    omega
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hl
  fin_cases i <;> fin_cases j
  · exact absurd (congrFun hsum 1) (by decide)
  · exact ⟨1, by simp, by simp⟩
  · refine ⟨-1, ?_, ?_⟩
    · rw [show ((((-1 : ℤˣ) : ℤ) : ℤ) : ℂ) = -1 by simp, neg_one_smul]
      exact (eZero_fZero_A2_path q).1
    · rw [show ((((-1 : ℤˣ) : ℤ) : ℤ) : ℂ) = -1 by simp, neg_one_smul]
      exact (eZero_fZero_A2_path q).2
  · exact absurd (congrFun hsum 0) (by decide)

/-- A tensor product along some path of `sl(3)` is, by the same identification, one along every
path. -/
theorem isTensorProduct_A2_every_path (q : ℂˣ) (V W T : TypeOneModule (CartanDatum.typeA 2) q)
    (h : IsTensorProduct _ q V W T) :
    ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T, ∀ (l : List (Fin 2)) (j : Fin 2),
      IsHighestRootPath (CartanDatum.typeA 2) l j → ∀ (v : V) (w : W),
        eZero (CartanDatum.typeA 2) q l j • φ (v ⊗ₜ w) =
            φ ((eZero (CartanDatum.typeA 2) q l j • v) ⊗ₜ
              (kTheta (CartanDatum.typeA 2) q l j (-1) • w) +
              v ⊗ₜ (eZero (CartanDatum.typeA 2) q l j • w)) ∧
          fZero (CartanDatum.typeA 2) q l j • φ (v ⊗ₜ w) =
            φ ((fZero (CartanDatum.typeA 2) q l j • v) ⊗ₜ w +
              (kTheta (CartanDatum.typeA 2) q l j 1 • v) ⊗ₜ
                (fZero (CartanDatum.typeA 2) q l j • w)) := by
  obtain ⟨l₀, j₀, h₀, φ, hφ⟩ := h
  refine ⟨φ, fun l j hlj v w => ?_⟩
  obtain ⟨hk₀, ε₀, he₀, hf₀⟩ := eZero_fZero_A2_any_path q l₀ j₀ h₀
  obtain ⟨hk, ε, he, hf⟩ := eZero_fZero_A2_any_path q l j hlj
  have hee : eZero (CartanDatum.typeA 2) q l j =
      (((ε * ε₀ : ℤˣ) : ℤ) : ℂ) • eZero (CartanDatum.typeA 2) q l₀ j₀ := by
    rw [he, he₀, smul_smul, ← Int.cast_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  have hff : fZero (CartanDatum.typeA 2) q l j =
      (((ε * ε₀ : ℤˣ) : ℤ) : ℂ) • fZero (CartanDatum.typeA 2) q l₀ j₀ := by
    rw [hf, hf₀, smul_smul, ← Int.cast_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  simp only [hk, ← hk₀, hee, hff, smul_assoc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← smul_add, map_smul]
  exact ⟨congrArg _ (hφ v w).2.2.2.1, congrArg _ (hφ v w).2.2.2.2⟩

end SlThree

section AnyFiniteType

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

include hC hind

/-- In every finite type two paths to the highest root give the same `k_θ`, and give `e_0` and
`f_0` of the quantum loop algebra up to nonzero scalars. -/
theorem toLoop_eZero_fZero_any_path (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l l' : List I}
    {j j' : I} (h : IsHighestRootPath C l j) (h' : IsHighestRootPath C l' j') :
    (∀ s, kTheta C q l' j' s = kTheta C q l j s) ∧
      (∃ c : ℂˣ, toLoop C q (eZero C q l' j') = (c : ℂ) • toLoop C q (eZero C q l j)) ∧
      ∃ c : ℂˣ, toLoop C q (fZero C q l' j') = (c : ℂ) • toLoop C q (fZero C q l j) :=
  ⟨fun s => kTheta_eq_of_path h' h s, exists_toLoop_eZero_eq_smul hC hind hq h h',
    exists_toLoop_fZero_eq_smul hC hind hq h h'⟩

/-- The choice of path is harmless in every finite type: a tensor product along one path is, by
the same identification, one along every other. -/
theorem isTensorProduct_every_path (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (V W T : TypeOneModule C q) (h : IsTensorProduct C q V W T) :
    ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T, ∀ (l : List I) (j : I), IsHighestRootPath C l j →
      ∀ (v : V) (w : W),
        eZero C q l j • φ (v ⊗ₜ w) =
            φ ((eZero C q l j • v) ⊗ₜ (kTheta C q l j (-1) • w) + v ⊗ₜ (eZero C q l j • w)) ∧
          fZero C q l j • φ (v ⊗ₜ w) =
            φ ((fZero C q l j • v) ⊗ₜ w + (kTheta C q l j 1 • v) ⊗ₜ (fZero C q l j • w)) := by
  obtain ⟨φ, hφ⟩ := h.forall_path hC hind hq
  exact ⟨φ, fun l j hlj v w => (hφ l j hlj v w).2.2.2⟩

/-- Two tensor products of the same modules, along whatever paths, are isomorphic. -/
theorem isTensorProduct_unique (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {V W T T' : TypeOneModule C q} (h : IsTensorProduct C q V W T)
    (h' : IsTensorProduct C q V W T') : Nonempty (T ≃ₗ[QuantumAffine C q] T') :=
  h.nonempty_linearEquiv hC hind hq h'

/-- For `q` not a root of unity any two modules have a tensor product. -/
theorem exists_tensorProduct (hq : ¬ IsOfFinOrder q) (V W : TypeOneModule C q) :
    ∃ T, IsTensorProduct C q V W T :=
  exists_isTensorProduct hC hind hq V W

end AnyFiniteType

section TensorEval

/-!
At `q = i` the tensor product of the evaluation modules at `a` and `-a` has currents
`x^+_r = (-a)^r Δ(e)`, `x^-_r = a^r Δ(f)` and vanishing `h_r`.
-/

open Matrix EvalSign

/-- Example. The type 1 module of the tensor product. -/
noncomputable def tensorModule (a : ℂˣ) : TypeOneModule (CartanDatum.typeA 1) unitI :=
  @TypeOneModule.mk _ _ unitI (RepModule (tensorEnd a)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 × Fin 2 → ℂ))) (tensor_isTypeOne a)


/-- Example. At `q = i` the tensor product of the evaluation modules at `a` and `-a`, neither of
them trivial. -/
theorem isTensorProduct_eval_eval (a : ℂˣ) :
    IsTensorProduct _ unitI (evalModule unitI a unitI_sub_inv)
      (evalModule unitI (-a) unitI_sub_inv) (tensorModule a) := by
  let E := evalEnd (CartanDatum.typeA 1) unitI a unitI_sub_inv
  let E' := evalEnd (CartanDatum.typeA 1) unitI (-a) unitI_sub_inv
  let φ : RepModule E ⊗[ℂ] RepModule E' ≃ₗ[ℂ] RepModule (tensorEnd a) :=
    (TensorProduct.congr (RepModule.of E).symm (RepModule.of E').symm).trans
      (((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))).equivFun.trans
        (RepModule.of (tensorEnd a)))
  have hφ : ∀ v w : Fin 2 → ℂ, φ (RepModule.of E v ⊗ₜ RepModule.of E' w) =
      RepModule.of (tensorEnd a) fun p => v p.1 * w p.2 := by
    intro v w
    simp only [φ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply]
    congr 1
    funext p
    rw [Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
    simp [mul_comm]
  have hd : qPow (CartanDatum.typeA 1) unitI 0 = unitI := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  have hk : ∀ s : ℤˣ, kTheta (CartanDatum.typeA 1) unitI [] 0 s =
      k (CartanDatum.typeA 1) unitI s 0 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit]
    · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one]
      rfl
  have key : ∀ (v : RepModule E) (w : RepModule E'),
      (∀ i, x (CartanDatum.typeA 1) unitI 1 i 0 • φ (v ⊗ₜ w) =
        φ ((x (CartanDatum.typeA 1) unitI 1 i 0 • v) ⊗ₜ (k (CartanDatum.typeA 1) unitI 1 i • w) +
          v ⊗ₜ (x (CartanDatum.typeA 1) unitI 1 i 0 • w))) ∧
      (∀ i, x (CartanDatum.typeA 1) unitI (-1) i 0 • φ (v ⊗ₜ w) =
        φ ((x (CartanDatum.typeA 1) unitI (-1) i 0 • v) ⊗ₜ w +
          (k (CartanDatum.typeA 1) unitI (-1) i • v) ⊗ₜ
            (x (CartanDatum.typeA 1) unitI (-1) i 0 • w))) ∧
      (∀ s i, k (CartanDatum.typeA 1) unitI s i • φ (v ⊗ₜ w) =
        φ ((k (CartanDatum.typeA 1) unitI s i • v) ⊗ₜ (k (CartanDatum.typeA 1) unitI s i • w))) ∧
      eZero (CartanDatum.typeA 1) unitI [] 0 • φ (v ⊗ₜ w) =
        φ ((eZero (CartanDatum.typeA 1) unitI [] 0 • v) ⊗ₜ
            (kTheta (CartanDatum.typeA 1) unitI [] 0 (-1) • w) +
          v ⊗ₜ (eZero (CartanDatum.typeA 1) unitI [] 0 • w)) ∧
      fZero (CartanDatum.typeA 1) unitI [] 0 • φ (v ⊗ₜ w) =
        φ ((fZero (CartanDatum.typeA 1) unitI [] 0 • v) ⊗ₜ w +
          (kTheta (CartanDatum.typeA 1) unitI [] 0 1 • v) ⊗ₜ
            (fZero (CartanDatum.typeA 1) unitI [] 0 • w)) := by
    intro v₀ w₀
    obtain ⟨v, rfl⟩ := (RepModule.of E).surjective v₀
    obtain ⟨w, rfl⟩ := (RepModule.of E').surjective w₀
    refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩
    all_goals try obtain rfl := Fin.eq_zero i
    all_goals try rcases Int.units_eq_one_or s with rfl | rfl
    all_goals
      simp only [eZero_A1 unitI, hk, map_add, RepModule.smul_of, hφ]
      try rw [← map_add (RepModule.of (tensorEnd a))]
    all_goals congr 1
    all_goals simp only [E, E', tensorEnd_apply, evalEnd_apply]
    all_goals funext ⟨p, p'⟩
    all_goals fin_cases p <;> fin_cases p' <;>
      simp [tensorHom, evalRep, k, x, freeK, freeX, tensorGen, evalGen, hd, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, coe_unitI, Complex.inv_I, Matrix.mul_apply,
        _root_.zpow_neg] <;>
      ring_nf <;> simp [Complex.I_sq]
  exact ⟨[], 0, isHighestRootPath_A1.1, φ, key⟩

end TensorEval

section TensorGeneric

open EvalTensor

/-- The evaluation module at `3`, `q = 2`. -/
noncomputable def evalThree : TypeOneModule CartanDatum.slTwo two :=
  @TypeOneModule.mk _ CartanDatum.slTwo two EvalThree _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))) isTypeOne_evalThree

/-- The evaluation module at `1`, `q = 2`. -/
noncomputable def evalOne : TypeOneModule CartanDatum.slTwo two :=
  @TypeOneModule.mk _ CartanDatum.slTwo two Factor _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))) isTypeOne_factor

/-- Their product, given by the currents. -/
noncomputable def productModule : TypeOneModule CartanDatum.slTwo two :=
  haveI : Module.Finite ℂ Factor := inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  @TypeOneModule.mk _ CartanDatum.slTwo two Product _ _ _ _
    (Module.Finite.equiv ident) isTypeOne_product

/-- Example. At `q = 2`, no root of unity, the module given by the currents is the tensor product
of the evaluation modules at `3` and `1`, neither of them trivial. -/
theorem isTensorProduct_generic :
    IsTensorProduct _ two evalThree evalOne productModule := by
  obtain ⟨φ, hφ⟩ := exists_coproduct_linearEquiv
  have hk : ∀ s, kTheta CartanDatum.slTwo two [] 0 s = k CartanDatum.slTwo two s 0 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  have he : eZero CartanDatum.slTwo two [] 0 =
        x CartanDatum.slTwo two (-1) 0 1 * k CartanDatum.slTwo two (-1) 0 ∧
      fZero CartanDatum.slTwo two [] 0 =
        k CartanDatum.slTwo two 1 0 * x CartanDatum.slTwo two 1 0 (-1) := eZero_A1 two
  refine ⟨[], 0, isHighestRootPath_A1.1, φ, fun v w => ⟨fun i => ?_, fun i => ?_, fun s i => ?_,
    ?_, ?_⟩⟩
  · obtain rfl := Fin.eq_zero i
    exact (hφ v w).1
  · obtain rfl := Fin.eq_zero i
    exact (hφ v w).2.1
  · obtain rfl := Fin.eq_zero i
    exact (hφ v w).2.2.1 s
  · rw [he.1, hk]
    exact (hφ v w).2.2.2.1
  · rw [he.2, hk]
    exact (hφ v w).2.2.2.2

/-- At `q = 2` no power of `q` other than the zeroth is `1`. -/
theorem two_not_isOfFinOrder : ¬ IsOfFinOrder two := fun h => by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) he
  simp [two, pow_eq_one_iff_of_nonneg, hn.ne'] at h2

end TensorGeneric

section TypeA3

/-- The roots of `A₃` have square length `2`. -/
theorem roots_A3_form {β : Fin 3 → ℤ} (h : β ∈ (CartanDatum.typeA 3).roots) :
    β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 - β 0 * β 1 - β 1 * β 2 = 1 := by
  obtain ⟨α, ⟨i, hi, hne⟩, h⟩ := h
  induction h with
  | refl => fin_cases i <;> simp_all [Fin.forall_fin_succ]
  | tail _ h ih =>
    obtain ⟨j, hj, hj'⟩ := h
    fin_cases j <;>
      simp [Fin.forall_fin_succ, CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA,
        CartanDatum.ofSymm, CartanMatrix.A, Fin.sum_univ_three] at hj hj' <;>
      obtain ⟨e1, e2⟩ := hj' <;> rw [hj, e1, e2] <;> linear_combination ih

/-- In type `A₃` adding `α₂`, then `α₁` to `α₃` is a path to the highest root; adding `α₁`, then
`α₂` is none, as `α₁ + α₃` is no root. -/
theorem isHighestRootPath_A3 :
    IsHighestRootPath (CartanDatum.typeA 3) [0, 1] 2 ∧
      ¬ IsHighestRootPath (CartanDatum.typeA 3) [1, 0] 2 := by
  have e2 : pathSum ([] : List (Fin 3)) 2 = ![0, 0, 1] := by decide
  have e12 : pathSum [(1 : Fin 3)] 2 = ![0, 1, 1] := by decide
  have e012 : pathSum [(0 : Fin 3), 1] 2 = ![1, 1, 1] := by decide
  have e02 : pathSum [(0 : Fin 3)] 2 = ![1, 0, 1] := by decide
  have hs : ∀ i : Fin 3, (fun k : Fin 3 => if k = i then (1 : ℤ) else 0) ∈
      (CartanDatum.typeA 3).roots := fun i =>
    ⟨_, ⟨i, if_pos rfl, fun j hj => if_neg hj⟩, Relation.ReflTransGen.refl⟩
  have r2 : ![0, 0, 1] ∈ (CartanDatum.typeA 3).roots := by
    convert hs 2 using 1; decide
  have step : ∀ {β γ : Fin 3 → ℤ}, β ∈ (CartanDatum.typeA 3).roots →
      (CartanDatum.typeA 3).IsSimpleReflection β γ → γ ∈ (CartanDatum.typeA 3).roots :=
    fun ⟨α, hα, h⟩ hr => ⟨α, hα, h.tail hr⟩
  have r12 : ![0, 1, 1] ∈ (CartanDatum.typeA 3).roots := by
    refine step r2 ⟨1, ?_, fun k hk => by fin_cases k <;> simp at hk ⊢⟩
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A, Fin.sum_univ_three]
  have r012 : ![1, 1, 1] ∈ (CartanDatum.typeA 3).roots := by
    refine step r12 ⟨0, ?_, fun k hk => by fin_cases k <;> simp at hk ⊢⟩
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm,
      CartanMatrix.A, Fin.sum_univ_three]
  have htop : (CartanDatum.typeA 3).highestRoot = ![1, 1, 1] :=
    highestRoot_eq _ r012 fun β hβ j => by
      have h := roots_A3_form hβ
      fin_cases j <;> simp <;>
        nlinarith [sq_nonneg (β 0 - β 1), sq_nonneg (β 1 - β 2), sq_nonneg (2 * β 0 - β 1),
          sq_nonneg (2 * β 2 - β 1),
          sq_nonneg (β 0 - β 2), sq_nonneg (β 0), sq_nonneg (β 1), sq_nonneg (β 2)]
  refine ⟨⟨fun l hl => ?_, by rw [e012, htop]⟩, fun h => ?_⟩
  · rcases List.suffix_cons_iff.1 hl with rfl | hl
    · rwa [e012]
    rcases List.suffix_cons_iff.1 hl with rfl | hl
    · rwa [e12]
    · rw [List.suffix_nil.1 hl, e2]
      exact r2
  · have := roots_A3_form (h.1 [0] ⟨[1], rfl⟩)
    rw [e02] at this
    simp at this

end TypeA3

end QuantumAffineRepGroupSanity

end QuantumGroup
