import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.LinearSeries
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.Module
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The braided category of topologically free modules of the quantum group

The comultiplication on the symbols is coassociative and counital, so when it respects the
relations the topologically free modules form a monoidal category, and a universal R-matrix
makes it braided.

## Main results

* `Canon.FormalQuantumGroup.TopologicallyFreeModule.exists_isBraidedBy`
-/

open scoped TensorProduct
open CategoryTheory PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

omit [Algebra ℚ k] in
theorem comulFirst_single {A : Type*} [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (x : A) :
    comulFirst Δ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0 x) =
        mapAlgHom (placeLegs ⟨![(0 : Fin 3), 1], by decide⟩) (Δ x) ∧
      comulFirst Δ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1 x) =
        legSeries 2 (PowerSeries.C x) :=
  ⟨tensorPowerLift_single _ _ 0 x, tensorPowerLift_single _ _ 1 x⟩

omit [Algebra ℚ k] in
theorem comulSecond_single {A : Type*} [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (x : A) :
    comulSecond Δ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0 x) =
        legSeries 0 (PowerSeries.C x) ∧
      comulSecond Δ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1 x) =
        mapAlgHom (placeLegs ⟨![(1 : Fin 3), 2], by decide⟩) (Δ x) :=
  ⟨tensorPowerLift_single _ _ 0 x, tensorPowerLift_single _ _ 1 x⟩

variable (d) in
theorem comul_generators (i : I) :
    comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) +
        legSeries 1 (PowerSeries.C (freeH i)) ∧
      comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) +
          legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) ∧
      comul d (freeF i) = legSeries 0 (PowerSeries.C (freeF i)) *
        legSeries 1 (kSeries d i (-freeH i)) + legSeries 1 (PowerSeries.C (freeF i)) :=
  ⟨FreeAlgebra.lift_ι_apply _ _, FreeAlgebra.lift_ι_apply _ _, FreeAlgebra.lift_ι_apply _ _⟩

/-- The series `exp (ℏ c H i)` is group-like. -/
theorem extend_comul_expSeries (i : I) (c : k) :
    HAdic.extend (comul d) (expSeries (k := k) (c • freeH i)) =
      legSeries 0 (expSeries (k := k) (c • freeH i)) *
        legSeries 1 (expSeries (k := k) (c • freeH i)) := by
  let h' (j : Fin 2) : ⨂[k] _ : Fin 2, Free I k :=
    c • PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) j (freeH i)
  have hc : Commute (h' 0) (h' 1) :=
    ((commute_singleAlgHom (k := k) (by decide) (freeH i) (freeH i)).smul_left c).smul_right c
  rw [extend_expSeries_of_apply (comul d) (y := h' 0 + h' 1) ?_, expSeries_add_of_commute hc]
  · simp [-PiTensorProduct.singleAlgHom_apply, legSeries, mapAlgHom_expSeries_apply, h']
  · rw [map_smul, (comul_generators d i).1, legSeries_C_apply, legSeries_C_apply, ← map_add,
      ← smul_add]
    exact (map_smul (constSeries k (⨂[k] _ : Fin 2, Free I k)) c _).symm

/-- The comultiplication on the symbols is coassociative. -/
theorem comul_coassoc (x : Free I k) :
    HAdic.extend (comulFirst (comul d)) (comul d x) =
      HAdic.extend (comulSecond (comul d)) (comul d x) := by
  refine DFunLike.congr_fun (?_ : (HAdic.extend (comulFirst (comul d))).comp (comul d) =
    (HAdic.extend (comulSecond (comul d))).comp (comul d)) x
  have leg : ∀ (u : PowerSeries (Free I k)),
      (HAdic.extend (comulFirst (comul d)) (legSeries 0 u) =
          mapAlgHom (placeLegs ⟨![(0 : Fin 3), 1], by decide⟩) (HAdic.extend (comul d) u) ∧
        HAdic.extend (comulFirst (comul d)) (legSeries 1 u) = legSeries 2 u) ∧
      (HAdic.extend (comulSecond (comul d)) (legSeries 0 u) = legSeries 0 u ∧
        HAdic.extend (comulSecond (comul d)) (legSeries 1 u) =
          mapAlgHom (placeLegs ⟨![(1 : Fin 3), 2], by decide⟩) (HAdic.extend (comul d) u)) := by
    refine fun u ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      rw [legSeries, HAdic.extend_map_right]
    · rw [← HAdic.extend_map_left]
      exact congrArg (HAdic.extend · u) (AlgHom.ext fun y ↦ (comulFirst_single _ y).1)
    · rw [legSeries, ← HAdic.extend_constSeries_comp]
      exact congrArg (HAdic.extend · u) (AlgHom.ext fun y ↦
        (comulFirst_single _ y).2.trans (legSeries_C_apply _ y))
    · rw [legSeries, ← HAdic.extend_constSeries_comp]
      exact congrArg (HAdic.extend · u) (AlgHom.ext fun y ↦
        (comulSecond_single _ y).1.trans (legSeries_C_apply _ y))
    · rw [← HAdic.extend_map_left]
      exact congrArg (HAdic.extend · u) (AlgHom.ext fun y ↦ (comulSecond_single _ y).2)
  refine FreeAlgebra.hom_ext (funext fun x ↦ ?_)
  rcases x with i | i | i
  · change HAdic.extend _ (comul d (freeH i)) = HAdic.extend _ (comul d (freeH i))
    simp only [(comul_generators d i).1, map_add, (leg _).1.1, (leg _).1.2, (leg _).2.1,
      (leg _).2.2, HAdic.extend_apply_C, HAdic.mapAlgHom_placeLegs_legSeries]
    exact add_assoc _ _ _
  · change HAdic.extend _ (comul d (freeE i)) = HAdic.extend _ (comul d (freeE i))
    simp only [(comul_generators d i).2.1, map_add, map_mul, (leg _).1.1, (leg _).1.2,
      (leg _).2.1, (leg _).2.2, HAdic.extend_apply_C, kSeries, extend_comul_expSeries,
      HAdic.mapAlgHom_placeLegs_legSeries]
    simp only [Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [mul_add, mul_assoc, add_assoc]
  · change HAdic.extend _ (comul d (freeF i)) = HAdic.extend _ (comul d (freeF i))
    have e : half d i • (-freeH i) = (-half d i) • (freeH i : Free I k) := by module
    simp only [(comul_generators d i).2.2, map_add, map_mul, (leg _).1.1, (leg _).1.2,
      (leg _).2.1, (leg _).2.2, HAdic.extend_apply_C, kSeries, e, extend_comul_expSeries,
      HAdic.mapAlgHom_placeLegs_legSeries]
    simp only [Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [add_mul, mul_assoc, add_assoc]

namespace TopologicallyFreeModule

open FiniteType (LinearSeries.comp LinearSeries.const LinearSeries.Intertwines)
open FiniteType.LinearSeries (comp_assoc comp_const const_comp ser ser_mul const_comp_const
  const_comp_const_assoc const_whisker)

variable {X Y Z X' Y' : TopologicallyFreeModule a d}

omit [Algebra ℚ k] in
/-- Conjugation by an isomorphism, as an exchange of composites. -/
theorem const_comp_conj {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (e : A ≃ₗ[k] B) (s : PowerSeries (Module.End k A)) :
    LinearSeries.comp (LinearSeries.const e.toLinearMap)
        (ser (mapAlgHom (e.conjAlgEquiv k).toAlgHom s)) =
      LinearSeries.comp (ser s) (LinearSeries.const e.toLinearMap) := by
  rw [const_comp, comp_const]
  funext N
  refine LinearMap.ext fun v ↦ ?_
  simp [ser, mapAlgHom_apply]

omit [Algebra ℚ k] in
theorem ser_one {V : Type*} [AddCommGroup V] [Module k V] :
    ser (1 : PowerSeries (Module.End k V)) = LinearSeries.const LinearMap.id := by
  funext N
  simp only [ser, coeff_one, FiniteType.LinearSeries.const]
  split_ifs <;> rfl

omit [Algebra ℚ k] in
theorem intertwines_iff_inv {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] {s : ℕ → A →ₗ[k] A} {t : ℕ → B →ₗ[k] B} {f : ℕ → A →ₗ[k] B} {g : ℕ → B →ₗ[k] A}
    (h : LinearSeries.Intertwines s t f)
    (h₁ : LinearSeries.comp f g = LinearSeries.const LinearMap.id)
    (h₂ : LinearSeries.comp g f = LinearSeries.const LinearMap.id) :
    LinearSeries.Intertwines t s g := by
  have id_l : ∀ {C D : Type _} [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
      (u : ℕ → C →ₗ[k] D), LinearSeries.comp (LinearSeries.const LinearMap.id) u = u :=
    fun u ↦ (const_comp _ u).trans rfl
  have id_r : ∀ {C D : Type _} [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
      (u : ℕ → C →ₗ[k] D), LinearSeries.comp u (LinearSeries.const LinearMap.id) = u :=
    fun u ↦ (comp_const u _).trans rfl
  unfold FiniteType.LinearSeries.Intertwines at h ⊢
  calc LinearSeries.comp t g = LinearSeries.comp (LinearSeries.comp g f) (LinearSeries.comp t g) :=
        by rw [h₂, id_l]
    _ = LinearSeries.comp g (LinearSeries.comp (LinearSeries.comp s f) g) := by
        rw [h, comp_assoc, comp_assoc]
    _ = LinearSeries.comp g s := by rw [comp_assoc, h₁, id_r]

/-- An isomorphism given by a series and its inverse. -/
def isoOfSeries {X Y : TopologicallyFreeModule a d} (f : X ⟶ Y) (g : ℕ → Y.space →ₗ[k] X.space)
    (h₁ : LinearSeries.comp f.series g = LinearSeries.const LinearMap.id)
    (h₂ : LinearSeries.comp g f.series = LinearSeries.const LinearMap.id) : X ≅ Y where
  hom := f
  inv := ⟨g, fun x ↦ intertwines_iff_inv (f.comm x) h₁ h₂⟩
  hom_inv_id := Hom.ext h₁
  inv_hom_id := Hom.ext h₂

/-- An isomorphism of the underlying modules which exchanges the actions. -/
def isoOfConj {X Y : TopologicallyFreeModule a d} (e : X.space ≃ₗ[k] Y.space)
    (h : (mapAlgHom (e.conjAlgEquiv k).toAlgHom).comp X.action = Y.action) : X ≅ Y :=
  isoOfSeries
    ⟨LinearSeries.const e.toLinearMap, fun x ↦ by
      unfold FiniteType.LinearSeries.Intertwines
      rw [show Y.actionSeries x = ser (mapAlgHom (e.conjAlgEquiv k).toAlgHom (X.action x)) from
        funext fun N ↦ congrArg (coeff N) (DFunLike.congr_fun h.symm x)]
      exact (const_comp_conj e (X.action x)).symm⟩
    (LinearSeries.const e.symm.toLinearMap)
    ((const_comp_const _ _).trans (congrArg _ (LinearMap.ext e.symm_apply_apply)))
    ((const_comp_const _ _).trans (congrArg _ (LinearMap.ext e.apply_symm_apply)))

theorem pairAction_leg (X Y : TopologicallyFreeModule a d) (i : Fin 2) (x : Free I k) :
    pairAction X Y (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x) =
      ![mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space) (X.action x),
        mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space) (Y.action x)] i := by
  rw [pairAction, tensorPowerLift_single]
  fin_cases i <;> rfl

variable (X Y Z)

/-- The action of three factors of symbols on `((U ⊗ V) ⊗ W)[[ℏ]]`. -/
def tripleAction :=
  tensorPowerLift (k := k) (A := Free I k)
    (B := PowerSeries (Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)))
    ![(mapAlgHom ((Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space).comp
        (Module.End.rTensorAlgHom k X.space Y.space))).comp X.action,
      (mapAlgHom ((Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space).comp
        (Module.End.lTensorAlgHom k Y.space X.space))).comp Y.action,
      (mapAlgHom (Module.End.lTensorAlgHom k Z.space (X.space ⊗[k] Y.space))).comp Z.action]
    fun i j h x y ↦ by
      have h01 : ∀ (e : Module.End k X.space) (e' : Module.End k Y.space),
          Commute ((e.rTensor Y.space).rTensor Z.space) ((e'.lTensor X.space).rTensor Z.space) :=
        fun e e' ↦ TensorProduct.ext_threefold fun u v w ↦ rfl
      have h02 : ∀ (e : Module.End k (X.space ⊗[k] Y.space)) (e' : Module.End k Z.space),
          Commute (e.rTensor Z.space) (e'.lTensor (X.space ⊗[k] Y.space)) :=
        fun e e' ↦ TensorProduct.ext' fun u w ↦ rfl
      refine HAdic.commute_of_coeff fun m n ↦ ?_
      fin_cases i <;> fin_cases j <;> (first | exact absurd rfl h | skip) <;>
        simp [mapAlgHom_apply]
      · exact h01 _ _
      · exact h02 _ _
      · exact (h01 _ _).symm
      · exact h02 _ _
      · exact (h02 _ _).symm
      · exact (h02 _ _).symm

/-- The associator of the underlying modules, as a conjugation. -/
abbrev assocConj :
    Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space) →ₐ[k]
      Module.End k (X.space ⊗[k] (Y.space ⊗[k] Z.space)) :=
  ((TensorProduct.assoc k X.space Y.space Z.space).conjAlgEquiv k).toAlgHom

theorem tripleAction_leg (x : Free I k) :
    tripleAction X Y Z (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 0 x) =
        mapAlgHom ((Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space).comp
          (Module.End.rTensorAlgHom k X.space Y.space)) (X.action x) ∧
      tripleAction X Y Z (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 1 x)
          =
        mapAlgHom ((Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space).comp
          (Module.End.lTensorAlgHom k Y.space X.space)) (Y.action x) ∧
      tripleAction X Y Z (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 2 x)
          =
        mapAlgHom (Module.End.lTensorAlgHom k Z.space (X.space ⊗[k] Y.space)) (Z.action x) :=
  ⟨tensorPowerLift_single _ _ 0 x, tensorPowerLift_single _ _ 1 x, tensorPowerLift_single _ _ 2 x⟩

/-- The three pairs of factors in three. -/
theorem tripleAction_placeLegs :
    (mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space)).comp (pairAction X Y) =
        (tripleAction X Y Z).comp (placeLegs ⟨![0, 1], by decide⟩) ∧
      (mapAlgHom (Module.End.lTensorAlgHom k (Y.space ⊗[k] Z.space) X.space)).comp
          (pairAction Y Z) =
        (mapAlgHom (assocConj X Y Z)).comp
          ((tripleAction X Y Z).comp (placeLegs ⟨![1, 2], by decide⟩)) := by
  constructor <;>
  · refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ PowerSeries.ext fun N ↦ ?_
    fin_cases i <;>
      simp [-PiTensorProduct.singleAlgHom_apply, placeLegs, pairAction_leg, tripleAction_leg,
        mapAlgHom_apply]
    all_goals first
      | rfl
      | exact TensorProduct.ext_threefold fun u v w ↦ rfl
      | exact TensorProduct.ext (LinearMap.ext fun u ↦ TensorProduct.ext' fun v w ↦ rfl)

variable {X Y Z}

theorem extend_pairAction_legSeries (X Y : TopologicallyFreeModule a d) (u : PowerSeries (Free I k))
    :
    HAdic.extend (pairAction X Y) (legSeries 0 u) =
        mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space) (HAdic.extend X.action u) ∧
      HAdic.extend (pairAction X Y) (legSeries 1 u) =
        mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space) (HAdic.extend Y.action u) := by
  constructor <;>
    rw [legSeries, HAdic.extend_map_right, ← HAdic.extend_map_left]
  · exact congrArg (HAdic.extend · u) (AlgHom.ext fun x ↦ pairAction_leg X Y 0 x)
  · exact congrArg (HAdic.extend · u) (AlgHom.ext fun x ↦ pairAction_leg X Y 1 x)

theorem extend_pairAction_congr (X Y : TopologicallyFreeModule a d)
    {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (h : u - v ∈ relationIdeal d a 2) :
    HAdic.extend (pairAction X Y) u = HAdic.extend (pairAction X Y) v := by
  rw [← sub_eq_zero, ← map_sub]
  exact extend_pairAction_eq_zero X Y h

variable (X Y Z) in
theorem extend_tripleAction_congr {u v : PowerSeries (⨂[k] _ : Fin 3, Free I k)}
    (h : u - v ∈ relationIdeal d a 3) :
    (HAdic.extend (tripleAction X Y Z)) u =
      (HAdic.extend (tripleAction X Y Z)) v := by
  refine HAdic.extend_eq_of_sub_mem_closedSpan _ ?_ h
  rintro _ ⟨i, r, hr, rfl⟩
  have act : ∀ (W : TopologicallyFreeModule a d) {V : Type u} [AddCommGroup V] [Module k V]
      (g : Module.End k W.space →ₐ[k] Module.End k V)
      (φ : Free I k →ₐ[k] PowerSeries (Module.End k V)),
      (∀ x, φ x = mapAlgHom g (W.action x)) → HAdic.extend φ r = 0 := fun W V _ _ g φ hφ ↦ by
    rw [show φ = (mapAlgHom g).comp W.action from AlgHom.ext hφ, HAdic.extend_map_left,
      W.rel r hr, map_zero]
  rw [legSeries, HAdic.extend_map_right]
  fin_cases i
  · exact act X _ _ fun x ↦ (tripleAction_leg X Y Z x).1
  · exact act Y _ _ fun x ↦ (tripleAction_leg X Y Z x).2.1
  · exact act Z _ _ fun x ↦ (tripleAction_leg X Y Z x).2.2

variable (h : IsCompatible a d)

variable (X Y Z) in
theorem pairAction_tensor_left :
    pairAction (tensor h X Y) Z =
      (HAdic.extend (tripleAction X Y Z)).comp (comulFirst (comul d)) := by
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  change pairAction (tensor h X Y) Z (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦
      Free I k) i x) =
    (HAdic.extend (tripleAction X Y Z))
      (comulFirst (comul d) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i
          x))
  fin_cases i
  · refine (pairAction_leg _ _ 0 x).trans ?_
    simp only [Fin.zero_eta, (comulFirst_single _ x).1, HAdic.extend_map_right,
      ← (tripleAction_placeLegs X Y Z).1, HAdic.extend_map_left]
    rfl
  · refine (pairAction_leg _ _ 1 x).trans ?_
    simp only [Fin.mk_one, (comulFirst_single _ x).2, legSeries_C_apply, HAdic.extend_apply_C,
      (tripleAction_leg X Y Z x).2.2]
    rfl

variable (X Y Z) in
theorem pairAction_tensor_right :
    pairAction X (tensor h Y Z) = (mapAlgHom (assocConj X Y Z)).comp
      ((HAdic.extend (tripleAction X Y Z)).comp (comulSecond (comul d))) := by
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  change pairAction X (tensor h Y Z) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦
      Free I k) i x) =
    mapAlgHom (assocConj X Y Z) ((HAdic.extend (tripleAction X Y Z))
      (comulSecond (comul d) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k)
          i x)))
  fin_cases i
  · refine (pairAction_leg _ _ 0 x).trans ?_
    simp only [Fin.zero_eta, (comulSecond_single _ x).1, legSeries_C_apply, HAdic.extend_apply_C,
      (tripleAction_leg X Y Z x).1]
    refine PowerSeries.ext fun N ↦ ?_
    simp [mapAlgHom_apply]
    exact TensorProduct.ext (LinearMap.ext fun u ↦ TensorProduct.ext' fun v w ↦ rfl)
  · refine (pairAction_leg _ _ 1 x).trans ?_
    simp only [Fin.mk_one, (comulSecond_single _ x).2]
    rw [HAdic.map_extend_map (assocConj X Y Z) (tripleAction X Y Z)]
    exact (HAdic.extend_map_left _ _ _).symm.trans
      (congrArg (HAdic.extend · (comul d x)) (tripleAction_placeLegs X Y Z).2)

variable (X Y Z) in
theorem extend_pairAction_tensor (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    HAdic.extend (pairAction (tensor h X Y) Z) u =
        HAdic.extend (tripleAction X Y Z) (HAdic.extend (comulFirst (comul d)) u) ∧
      HAdic.extend (pairAction X (tensor h Y Z)) u =
        mapAlgHom (assocConj X Y Z)
          (HAdic.extend (tripleAction X Y Z) (HAdic.extend (comulSecond (comul d)) u)) := by
  constructor
  · refine Eq.trans ?_ (HAdic.extend_extend (tripleAction X Y Z) (comulFirst (comul d)) u)
    exact congrArg (HAdic.extend · u) (pairAction_tensor_left X Y Z h)
  · rw [HAdic.map_extend_extend (assocConj X Y Z) (tripleAction X Y Z)]
    exact congrArg (HAdic.extend · u) (pairAction_tensor_right X Y Z h)

variable (X Y Z) in
theorem assoc_action (x : Free I k) :
    mapAlgHom (assocConj X Y Z) ((tensor h (tensor h X Y) Z).action x) =
      (tensor h X (tensor h Y Z)).action x := by
  refine (congrArg (mapAlgHom (assocConj X Y Z))
    (extend_pairAction_tensor X Y Z h (comul d x)).1).trans ?_
  rw [comul_coassoc]
  exact (extend_pairAction_tensor X Y Z h (comul d x)).2.symm

variable (X Y Z) in
/-- The associativity isomorphism. -/
def assocIso : tensor h (tensor h X Y) Z ≅ tensor h X (tensor h Y Z) :=
  isoOfConj (X := tensor h (tensor h X Y) Z) (Y := tensor h X (tensor h Y Z))
    (TensorProduct.assoc k X.space Y.space Z.space) (AlgHom.ext (assoc_action X Y Z h))

theorem leftUnit_leg (X : TopologicallyFreeModule a d) (u : PowerSeries (Free I k)) :
    mapAlgHom ((TensorProduct.lid k X.space).conjAlgEquiv k).toAlgHom
        (HAdic.extend (pairAction (unit h) X) (legSeries 0 u)) =
        mapAlgHom ((Algebra.ofId k (Module.End k X.space)).comp (counit I k)) u ∧
      mapAlgHom ((TensorProduct.lid k X.space).conjAlgEquiv k).toAlgHom
        (HAdic.extend (pairAction (unit h) X) (legSeries 1 u)) = HAdic.extend X.action u := by
  have hl := extend_pairAction_legSeries (unit h) X u
  have hu : HAdic.extend (unit h).action u =
      mapAlgHom ((Algebra.ofId k (Module.End k k)).comp (counit I k)) u :=
    HAdic.extend_constSeries_comp _ u
  constructor
  · rw [hl.1, hu]
    refine PowerSeries.ext fun N ↦ ?_
    simp [mapAlgHom_apply, AlgHom.commutes, Algebra.ofId_apply]
  · rw [hl.2]
    refine PowerSeries.ext fun N ↦ ?_
    simp [mapAlgHom_apply]
    exact LinearMap.ext fun w ↦
      (TensorProduct.lid_tmul (coeff N (HAdic.extend X.action u) w) (1 : k)).trans (one_smul k _)

theorem leftUnit_action (X : TopologicallyFreeModule a d) :
    (mapAlgHom ((TensorProduct.lid k X.space).conjAlgEquiv k).toAlgHom).comp
      ((HAdic.extend (pairAction (unit h) X)).comp (comul d)) = X.action := by
  refine FreeAlgebra.hom_ext (funext fun x ↦ ?_)
  have hl := leftUnit_leg h X
  rcases x with i | i | i <;>
    simp only [Function.comp_apply, AlgHom.comp_apply]
  · rw [show FreeAlgebra.ι k (Sum.inl i) = freeH i from rfl, (comul_generators d i).1]
    simp only [map_add, (hl _).1, (hl _).2, HAdic.extend_apply_C]
    simp [mapAlgHom_apply, counit, freeH]
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl i)) = freeE i from rfl,
      (comul_generators d i).2.1]
    simp only [map_add, map_mul, (hl _).1, (hl _).2, HAdic.extend_apply_C, kSeries,
      mapAlgHom_expSeries_apply]
    simp [mapAlgHom_apply, counit, freeE, freeH, expSeries_zero_eq_one]
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr i)) = freeF i from rfl,
      (comul_generators d i).2.2]
    simp only [map_add, map_mul, (hl _).1, (hl _).2, HAdic.extend_apply_C, kSeries]
    simp [mapAlgHom_apply, counit, freeF, freeH]

theorem rightUnit_leg (X : TopologicallyFreeModule a d) (u : PowerSeries (Free I k)) :
    mapAlgHom ((TensorProduct.rid k X.space).conjAlgEquiv k).toAlgHom
        (HAdic.extend (pairAction X (unit h)) (legSeries 1 u)) =
        mapAlgHom ((Algebra.ofId k (Module.End k X.space)).comp (counit I k)) u ∧
      mapAlgHom ((TensorProduct.rid k X.space).conjAlgEquiv k).toAlgHom
        (HAdic.extend (pairAction X (unit h)) (legSeries 0 u)) = HAdic.extend X.action u := by
  have hl := extend_pairAction_legSeries X (unit h) u
  have hu : HAdic.extend (unit h).action u =
      mapAlgHom ((Algebra.ofId k (Module.End k k)).comp (counit I k)) u :=
    HAdic.extend_constSeries_comp _ u
  constructor
  · rw [hl.2, hu]
    refine PowerSeries.ext fun N ↦ ?_
    simp [mapAlgHom_apply, AlgHom.commutes, Algebra.ofId_apply]
  · rw [hl.1]
    refine PowerSeries.ext fun N ↦ ?_
    simp [mapAlgHom_apply]
    exact LinearMap.ext fun w ↦
      (TensorProduct.rid_tmul (coeff N (HAdic.extend X.action u) w) (1 : k)).trans (one_smul k _)

theorem rightUnit_action (X : TopologicallyFreeModule a d) :
    (mapAlgHom ((TensorProduct.rid k X.space).conjAlgEquiv k).toAlgHom).comp
      ((HAdic.extend (pairAction X (unit h))).comp (comul d)) = X.action := by
  refine FreeAlgebra.hom_ext (funext fun x ↦ ?_)
  have hl := rightUnit_leg h X
  rcases x with i | i | i <;>
    simp only [Function.comp_apply, AlgHom.comp_apply]
  · rw [show FreeAlgebra.ι k (Sum.inl i) = freeH i from rfl, (comul_generators d i).1]
    simp only [map_add, (hl _).1, (hl _).2, HAdic.extend_apply_C]
    simp [mapAlgHom_apply, counit, freeH]
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl i)) = freeE i from rfl,
      (comul_generators d i).2.1]
    simp only [map_add, map_mul, (hl _).1, (hl _).2, HAdic.extend_apply_C, kSeries]
    simp [mapAlgHom_apply, counit, freeE, freeH]
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr i)) = freeF i from rfl,
      (comul_generators d i).2.2]
    simp only [map_add, map_mul, (hl _).1, (hl _).2, HAdic.extend_apply_C, kSeries,
      mapAlgHom_expSeries_apply]
    simp [mapAlgHom_apply, counit, freeF, freeH, expSeries_zero_eq_one]

/-- The unit isomorphism on the left. -/
def leftUnitIso (X : TopologicallyFreeModule a d) : tensor h (unit h) X ≅ X :=
  isoOfConj (X := tensor h (unit h) X) (TensorProduct.lid k X.space) (leftUnit_action h X)

/-- The unit isomorphism on the right. -/
def rightUnitIso (X : TopologicallyFreeModule a d) : tensor h X (unit h) ≅ X :=
  isoOfConj (X := tensor h X (unit h)) (TensorProduct.rid k X.space) (rightUnit_action h X)

/-- The monoidal category of topologically free modules. -/
@[implicit_reducible]
def monoidal : MonoidalCategory (TopologicallyFreeModule a d) :=
  { ({ tensorObj := tensor h
       whiskerLeft := fun Z _ _ f ↦ whiskerLeft h Z f
       whiskerRight := fun f Z ↦ whiskerRight h f Z
       tensorUnit := unit h
       associator := fun X Y Z ↦ assocIso X Y Z h
       leftUnitor := leftUnitIso h
       rightUnitor := rightUnitIso h } :
      MonoidalCategoryStruct (TopologicallyFreeModule a d)) with
    tensorHom_def := fun _ _ ↦ rfl
    id_tensorHom_id := fun X Y ↦ Hom.ext <| by
      change LinearSeries.comp (fun N ↦ (LinearSeries.const LinearMap.id N).rTensor Y.space)
        (fun N ↦ (LinearSeries.const LinearMap.id N).lTensor X.space) =
          LinearSeries.const LinearMap.id
      rw [(const_whisker _).1, (const_whisker _).2, const_comp_const]
      simp
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ Hom.ext <| by
      change LinearSeries.comp (LinearSeries.comp (fun N ↦ (f₁.series N).rTensor _)
          (fun N ↦ (f₂.series N).lTensor _))
          (LinearSeries.comp (fun N ↦ (g₁.series N).rTensor _) (fun N ↦ (g₂.series N).lTensor _)) =
        LinearSeries.comp (fun N ↦ (LinearSeries.comp f₁.series g₁.series N).rTensor _)
          (fun N ↦ (LinearSeries.comp f₂.series g₂.series N).lTensor _)
      rw [← FiniteType.LinearSeries.comp_rTensor, ← FiniteType.LinearSeries.comp_lTensor]
      simp only [comp_assoc]
      rw [← comp_assoc (fun N ↦ (f₂.series N).lTensor _) (fun N ↦ (g₁.series N).rTensor _),
        FiniteType.LinearSeries.comp_lTensor_rTensor, comp_assoc]
    whiskerLeft_id := fun X Y ↦ Hom.ext <| (const_whisker _).2.trans <| by
      rw [LinearMap.lTensor_id]; rfl
    id_whiskerRight := fun X Y ↦ Hom.ext <| (const_whisker _).1.trans <| by
      rw [LinearMap.rTensor_id]; rfl
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ Hom.ext <| by
      change LinearSeries.comp (LinearSeries.comp
          (fun N ↦ (LinearSeries.comp (fun M ↦ (f₁.series M).rTensor X₂.space)
            (fun M ↦ (f₂.series M).lTensor Y₁.space) N).rTensor X₃.space)
          (fun N ↦ (f₃.series N).lTensor (Y₁.space ⊗[k] Y₂.space)))
          (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space Y₃.space).toLinearMap) =
        LinearSeries.comp
          (LinearSeries.const (TensorProduct.assoc k X₁.space X₂.space X₃.space).toLinearMap)
          (LinearSeries.comp (fun N ↦ (f₁.series N).rTensor (X₂.space ⊗[k] X₃.space))
            (fun N ↦ (LinearSeries.comp (fun M ↦ (f₂.series M).rTensor X₃.space)
              (fun M ↦ (f₃.series M).lTensor Y₂.space) N).lTensor Y₁.space))
      rw [← FiniteType.LinearSeries.comp_rTensor, ← FiniteType.LinearSeries.comp_lTensor]
      simp only [comp_assoc]
      have e₁ : LinearSeries.comp (fun N ↦ (f₃.series N).lTensor (Y₁.space ⊗[k] Y₂.space))
          (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space Y₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space X₃.space).toLinearMap)
            (fun N ↦ ((f₃.series N).lTensor Y₂.space).lTensor Y₁.space) := by
        rw [comp_const, const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      have e₂ : LinearSeries.comp
            (fun N ↦ ((f₂.series N).lTensor Y₁.space).rTensor X₃.space)
            (LinearSeries.const (TensorProduct.assoc k Y₁.space Y₂.space X₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k Y₁.space X₂.space X₃.space).toLinearMap)
            (fun N ↦ ((f₂.series N).rTensor X₃.space).lTensor Y₁.space) := by
        rw [comp_const, const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      have e₃ : LinearSeries.comp
            (fun N ↦ ((f₁.series N).rTensor X₂.space).rTensor X₃.space)
            (LinearSeries.const (TensorProduct.assoc k Y₁.space X₂.space X₃.space).toLinearMap) =
          LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k X₁.space X₂.space X₃.space).toLinearMap)
            (fun N ↦ (f₁.series N).rTensor (X₂.space ⊗[k] X₃.space)) := by
        rw [comp_const, const_comp]
        exact funext fun N ↦ TensorProduct.ext_threefold fun a b c ↦ rfl
      rw [e₁, ← comp_assoc (fun N ↦ ((f₂.series N).lTensor Y₁.space).rTensor X₃.space), e₂,
        comp_assoc, ← comp_assoc (fun N ↦ ((f₁.series N).rTensor X₂.space).rTensor X₃.space), e₃,
        comp_assoc]
    leftUnitor_naturality := fun {X Y} f ↦ Hom.ext <| by
      change LinearSeries.comp (fun N ↦ (f.series N).lTensor k)
          (LinearSeries.const (TensorProduct.lid k Y.space).toLinearMap) =
        LinearSeries.comp (LinearSeries.const (TensorProduct.lid k X.space).toLinearMap) f.series
      rw [comp_const, const_comp]
      exact funext fun N ↦ TensorProduct.ext' fun a b ↦ by simp
    rightUnitor_naturality := fun {X Y} f ↦ Hom.ext <| by
      change LinearSeries.comp (fun N ↦ (f.series N).rTensor k)
          (LinearSeries.const (TensorProduct.rid k Y.space).toLinearMap) =
        LinearSeries.comp (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap) f.series
      rw [comp_const, const_comp]
      exact funext fun N ↦ TensorProduct.ext' fun a b ↦ by simp
    pentagon := fun W X Y Z ↦ Hom.ext <| by
      change LinearSeries.comp (A := ((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)
          (B := (W.space ⊗[k] (X.space ⊗[k] Y.space)) ⊗[k] Z.space) (fun N ↦ (LinearSeries.const
          (TensorProduct.assoc k W.space X.space Y.space).toLinearMap N).rTensor Z.space)
          (LinearSeries.comp (LinearSeries.const
            (TensorProduct.assoc k W.space (X.space ⊗[k] Y.space) Z.space).toLinearMap)
            (fun N ↦ (LinearSeries.const
              (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap N).lTensor W.space)) =
        LinearSeries.comp (A := ((W.space ⊗[k] X.space) ⊗[k] Y.space) ⊗[k] Z.space)
          (B := (W.space ⊗[k] X.space) ⊗[k] (Y.space ⊗[k] Z.space)) (LinearSeries.const
            (TensorProduct.assoc k (W.space ⊗[k] X.space) Y.space Z.space).toLinearMap)
          (LinearSeries.const
            (TensorProduct.assoc k W.space X.space (Y.space ⊗[k] Z.space)).toLinearMap)
      rw [(const_whisker _).1, (const_whisker _).2]
      simp only [const_comp_const]
      exact congrArg _ (TensorProduct.ext_fourfold fun a b c d ↦ rfl)
    triangle := fun X Y ↦ Hom.ext <| by
      change LinearSeries.comp
          (LinearSeries.const (TensorProduct.assoc k X.space k Y.space).toLinearMap)
          (fun N ↦ (LinearSeries.const (TensorProduct.lid k Y.space).toLinearMap N).lTensor
            X.space) =
        fun N ↦ (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap N).rTensor Y.space
      rw [(const_whisker _).1, (const_whisker _).2, const_comp_const]
      exact congrArg _ (TensorProduct.ext_threefold fun a r b ↦ by simp [TensorProduct.smul_tmul]) }

/-- The exchange of the factors carries one pair action to the other. -/
theorem pairAction_flip (X Y : TopologicallyFreeModule a d)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    mapAlgHom ((TensorProduct.comm k X.space Y.space).conjAlgEquiv k).toAlgHom
        (HAdic.extend (pairAction X Y) u) =
      HAdic.extend (pairAction Y X) (HAdic.flip u) := by
  rw [← HAdic.extend_map_left, HAdic.flip, HAdic.extend_map_right]
  refine congrArg (HAdic.extend · u)
    (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ PowerSeries.ext fun N ↦ ?_)
  fin_cases i <;>
    simp [-PiTensorProduct.singleAlgHom_apply, placeLegs, pairAction_leg, mapAlgHom_apply] <;>
    exact TensorProduct.ext' fun v w ↦ rfl

theorem braidingSeries_eq (X Y : TopologicallyFreeModule a d)
    (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    braidingSeries X Y R = LinearSeries.comp (ser (HAdic.extend (pairAction X Y) R))
      (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap) :=
  (comp_const _ _).symm

/-- The braiding of two modules given by a universal R-matrix. -/
def braidIso {R R' : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : R * R' - 1 ∈ relationIdeal d a 2 ∧ R' * R - 1 ∈ relationIdeal d a 2)
    (hΔ : ∀ x, HAdic.flip (comul d x) * R - R * comul d x ∈ relationIdeal d a 2)
    (X Y : TopologicallyFreeModule a d) : tensor h X Y ≅ tensor h Y X :=
  isoOfSeries (X := tensor h X Y) (Y := tensor h Y X)
    ⟨braidingSeries X Y R, fun x ↦ by
      change LinearSeries.comp (ser (HAdic.extend (pairAction X Y) (comul d x)))
          (braidingSeries X Y R) =
        LinearSeries.comp (braidingSeries X Y R)
          (ser (HAdic.extend (pairAction Y X) (comul d x)))
      have e : HAdic.extend (pairAction Y X) (comul d x) =
          mapAlgHom ((TensorProduct.comm k X.space Y.space).conjAlgEquiv k).toAlgHom
            (HAdic.extend (pairAction X Y) (HAdic.flip (comul d x))) := by
        rw [pairAction_flip, HAdic.flip_flip]
      rw [braidingSeries_eq, comp_assoc (ser (HAdic.extend (pairAction X Y) R)), e,
        const_comp_conj, ← comp_assoc, ← comp_assoc, ← ser_mul, ← ser_mul, ← map_mul, ← map_mul,
        extend_pairAction_congr X Y (hΔ x)]⟩
    (LinearSeries.comp (LinearSeries.const (TensorProduct.comm k X.space Y.space).symm.toLinearMap)
      (ser (HAdic.extend (pairAction X Y) R')))
    (by
      change LinearSeries.comp (braidingSeries X Y R) _ = _
      rw [braidingSeries_eq, comp_assoc, ← comp_assoc (LinearSeries.const _) (LinearSeries.const _),
        const_comp_const, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, const_comp]
      simp only [LinearMap.comp_id]
      exact (ser_mul _ _).symm.trans (by
        rw [← map_mul, extend_pairAction_congr X Y hR.2, map_one, ser_one]))
    (by
      change LinearSeries.comp _ (braidingSeries X Y R) = _
      rw [braidingSeries_eq, comp_assoc, ← comp_assoc (ser _) (ser _), ← ser_mul, ← map_mul,
        extend_pairAction_congr X Y hR.1, map_one, ser_one, const_comp_const, const_comp_const]
      exact congrArg _ (LinearMap.ext fun v ↦ by simp))

variable (X Y Z) in
/-- The map `(U ⊗ V) ⊗ W → V ⊗ (U ⊗ W)` moving the first factor. -/
def moveFirst : (X.space ⊗[k] Y.space) ⊗[k] Z.space ≃ₗ[k] Y.space ⊗[k] (X.space ⊗[k] Z.space) :=
  (TensorProduct.congr (TensorProduct.comm k X.space Y.space) (LinearEquiv.refl k Z.space)).trans
    (TensorProduct.assoc k Y.space X.space Z.space)

variable (X Y Z) in
/-- The map `(U ⊗ V) ⊗ W → (U ⊗ W) ⊗ V` moving the last factor. -/
def moveLast : (X.space ⊗[k] Y.space) ⊗[k] Z.space ≃ₗ[k] (X.space ⊗[k] Z.space) ⊗[k] Y.space :=
  (TensorProduct.assoc k X.space Y.space Z.space).trans
    ((TensorProduct.congr (LinearEquiv.refl k X.space)
      (TensorProduct.comm k Y.space Z.space)).trans
      (TensorProduct.assoc k X.space Z.space Y.space).symm)

variable (X Y Z) in
/-- The outer pair of factors in three. -/
theorem tripleAction_outer :
    (mapAlgHom ((moveFirst X Y Z).conjAlgEquiv k).toAlgHom).comp
          ((tripleAction X Y Z).comp (placeLegs ⟨![0, 2], by decide⟩)) =
        (mapAlgHom (Module.End.lTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)).comp
          (pairAction X Z) ∧
      (mapAlgHom ((moveLast X Y Z).conjAlgEquiv k).toAlgHom).comp
          ((tripleAction X Y Z).comp (placeLegs ⟨![0, 2], by decide⟩)) =
        (mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)).comp
          (pairAction X Z) := by
  constructor <;>
  · refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ PowerSeries.ext fun N ↦ ?_
    fin_cases i <;>
      simp [-PiTensorProduct.singleAlgHom_apply, placeLegs, pairAction_leg, tripleAction_leg,
        mapAlgHom_apply, moveFirst, moveLast]
    all_goals first
      | exact TensorProduct.ext_threefold fun u v w ↦ rfl
      | exact TensorProduct.ext (LinearMap.ext fun u ↦ TensorProduct.ext' fun v w ↦ rfl)

variable (X Y Z) in
theorem extend_pairAction_right {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R) :
    HAdic.extend (pairAction X (tensor h Y Z)) R =
      mapAlgHom (assocConj X Y Z)
        (HAdic.extend (tripleAction X Y Z) (HAdic.leg13 R) *
          HAdic.extend (tripleAction X Y Z) (HAdic.leg12 R)) := by
  rw [(extend_pairAction_tensor X Y Z h R).2, extend_tripleAction_congr X Y Z hR.comul_second,
    map_mul (HAdic.extend (tripleAction X Y Z))]

variable (X Y Z) in
theorem extend_pairAction_left {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R) :
    HAdic.extend (pairAction (tensor h X Y) Z) R =
      HAdic.extend (tripleAction X Y Z) (HAdic.leg13 R) *
        HAdic.extend (tripleAction X Y Z) (HAdic.leg23 R) := by
  rw [(extend_pairAction_tensor X Y Z h R).1, extend_tripleAction_congr X Y Z hR.comul_first,
    map_mul (HAdic.extend (tripleAction X Y Z))]

variable (X Y Z) in
theorem extend_tripleAction_legs (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space)
        (HAdic.extend (pairAction X Y) u) =
        HAdic.extend (tripleAction X Y Z) (HAdic.leg12 u) ∧
      mapAlgHom (Module.End.lTensorAlgHom k (Y.space ⊗[k] Z.space) X.space)
        (HAdic.extend (pairAction Y Z) u) =
        mapAlgHom (assocConj X Y Z) (HAdic.extend (tripleAction X Y Z) (HAdic.leg23 u)) := by
  constructor
  · rw [HAdic.leg12, HAdic.extend_map_right, ← (tripleAction_placeLegs X Y Z).1]
    exact (HAdic.extend_map_left (C := Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space))
      _ (pairAction X Y) u).symm
  · rw [HAdic.leg23, HAdic.map_extend_map (assocConj X Y Z) (tripleAction X Y Z),
      ← (tripleAction_placeLegs X Y Z).2]
    exact (HAdic.extend_map_left (C := Module.End k (X.space ⊗[k] (Y.space ⊗[k] Z.space)))
      _ (pairAction Y Z) u).symm

variable (X Y Z) in
theorem extend_tripleAction_leg13 (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    mapAlgHom ((moveFirst X Y Z).conjAlgEquiv k).toAlgHom
        (HAdic.extend (tripleAction X Y Z) (HAdic.leg13 u)) =
        mapAlgHom (Module.End.lTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)
          (HAdic.extend (pairAction X Z) u) ∧
      mapAlgHom ((moveLast X Y Z).conjAlgEquiv k).toAlgHom
        (HAdic.extend (tripleAction X Y Z) (HAdic.leg13 u)) =
        mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Z.space) Y.space)
          (HAdic.extend (pairAction X Z) u) := by
  constructor
  · rw [HAdic.leg13, HAdic.map_extend_map (D := Module.End k (Y.space ⊗[k] (X.space ⊗[k] Z.space)))
      ((moveFirst X Y Z).conjAlgEquiv k).toAlgHom (tripleAction X Y Z),
      (tripleAction_outer X Y Z).1]
    exact HAdic.extend_map_left (C := Module.End k (Y.space ⊗[k] (X.space ⊗[k] Z.space)))
      _ (pairAction X Z) u
  · rw [HAdic.leg13, HAdic.map_extend_map (D := Module.End k ((X.space ⊗[k] Z.space) ⊗[k] Y.space))
      ((moveLast X Y Z).conjAlgEquiv k).toAlgHom (tripleAction X Y Z),
      (tripleAction_outer X Y Z).2]
    exact HAdic.extend_map_left (C := Module.End k ((X.space ⊗[k] Z.space) ⊗[k] Y.space))
      _ (pairAction X Z) u

include h in
/-- A universal R-matrix makes the topologically free modules a braided monoidal category. -/
theorem exists_isBraidedBy {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R) :
    ∃ (M : MonoidalCategory (TopologicallyFreeModule a d))
      (B : @BraidedCategory (TopologicallyFreeModule a d) _ M), IsBraidedBy R M B := by
  obtain ⟨R', hR'⟩ := hR.isUnit
  let c := braidIso h hR' hR.flip_comul_mul
  refine ⟨monoidal h, @BraidedCategory.mk _ _ (monoidal h) c ?_ ?_ ?_ ?_,
    h, fun X Y Z ↦ assocIso X Y Z h, leftUnitIso h, rightUnitIso h, c,
    fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hR, fun _ _ ↦ rfl, rfl, fun _ _ ↦ HEq.rfl⟩
  · intro X Y Y' f
    refine Hom.ext ?_
    change LinearSeries.comp (fun N ↦ (f.series N).lTensor X.space) (braidingSeries X Y' R) =
      LinearSeries.comp (braidingSeries X Y R) (fun N ↦ (f.series N).rTensor X.space)
    have hn := intertwines_pairAction (X := X) (X' := X) (Y := Y) (Y' := Y')
      (f := fun N ↦ (f.series N).lTensor X.space) (fun i y ↦ by
      simp only [pairAction, tensorPowerLift_single]
      fin_cases i <;>
        simp [-PiTensorProduct.singleAlgHom_apply, mapAlgHom_apply]
      · exact (FiniteType.LinearSeries.comp_lTensor_rTensor _ _).symm
      · exact (FiniteType.LinearSeries.comp_lTensor _ _).trans
          ((congrArg (fun (t : ℕ → Y.space →ₗ[k] Y'.space) N ↦ (t N).lTensor X.space)
            (f.comm y)).trans (FiniteType.LinearSeries.comp_lTensor _ _).symm)) R
    rw [braidingSeries_eq, braidingSeries_eq, ← comp_assoc]
    erw [← hn]
    rw [comp_assoc, comp_assoc]
    congr 1
    rw [comp_const, const_comp]
    exact funext fun N ↦ TensorProduct.ext' fun v w ↦ rfl
  · intro X X' f Z
    refine Hom.ext ?_
    change LinearSeries.comp (fun N ↦ (f.series N).rTensor Z.space) (braidingSeries X' Z R) =
      LinearSeries.comp (braidingSeries X Z R) (fun N ↦ (f.series N).lTensor Z.space)
    have hn := intertwines_pairAction (X := X) (X' := X') (Y := Z) (Y' := Z)
      (f := fun N ↦ (f.series N).rTensor Z.space) (fun i y ↦ by
      simp only [pairAction, tensorPowerLift_single]
      fin_cases i <;>
        simp [-PiTensorProduct.singleAlgHom_apply, mapAlgHom_apply]
      · exact (FiniteType.LinearSeries.comp_rTensor _ _).trans
          ((congrArg (fun (t : ℕ → X.space →ₗ[k] X'.space) N ↦ (t N).rTensor Z.space)
            (f.comm y)).trans (FiniteType.LinearSeries.comp_rTensor _ _).symm)
      · exact FiniteType.LinearSeries.comp_lTensor_rTensor _ _) R
    rw [braidingSeries_eq, braidingSeries_eq, ← comp_assoc]
    erw [← hn]
    rw [comp_assoc, comp_assoc]
    congr 1
    rw [comp_const, const_comp]
    exact funext fun N ↦ TensorProduct.ext' fun v w ↦ rfl
  · intro X Y Z
    refine Hom.ext ?_
    let cA (U V W : TopologicallyFreeModule a d) :=
      LinearSeries.const (TensorProduct.assoc k U.space V.space W.space).toLinearMap
    change LinearSeries.comp (cA X Y Z)
        (LinearSeries.comp (braidingSeries X (tensor h Y Z) R) (cA Y Z X)) =
      LinearSeries.comp (B := (Y.space ⊗[k] X.space) ⊗[k] Z.space)
        (fun N ↦ (braidingSeries X Y R N).rTensor Z.space)
        (LinearSeries.comp (B := Y.space ⊗[k] (X.space ⊗[k] Z.space)) (cA Y X Z)
          (fun N ↦ (braidingSeries X Z R N).lTensor Y.space))
    rw [braidingSeries_eq, braidingSeries_eq, braidingSeries_eq, extend_pairAction_right X Y Z h hR,
      ← FiniteType.LinearSeries.comp_rTensor, ← FiniteType.LinearSeries.comp_lTensor,
      (const_whisker _).1, (const_whisker _).2,
      show (fun N ↦ (ser (HAdic.extend (pairAction X Y) R) N).rTensor Z.space) =
        ser (HAdic.extend (tripleAction X Y Z) (HAdic.leg12 R)) from
        (congrArg ser (extend_tripleAction_legs X Y Z R).1),
      show (fun N ↦ (ser (HAdic.extend (pairAction X Z) R) N).lTensor Y.space) =
        ser (mapAlgHom ((moveFirst X Y Z).conjAlgEquiv k).toAlgHom
          (HAdic.extend (tripleAction X Y Z) (HAdic.leg13 R))) from
        (congrArg ser (extend_tripleAction_leg13 X Y Z R).1.symm)]
    simp only [cA]
    erw [← comp_assoc, ← comp_assoc, const_comp_conj, ser_mul]
    simp only [comp_assoc, const_comp_const, const_comp_const_assoc]
    rw [show (TensorProduct.assoc k Y.space X.space Z.space).toLinearMap ∘ₗ
      (TensorProduct.comm k X.space Y.space).toLinearMap.rTensor Z.space =
        (moveFirst X Y Z).toLinearMap from rfl,
      ← comp_assoc (LinearSeries.const (moveFirst X Y Z).toLinearMap), const_comp_conj]
    simp only [comp_assoc, const_comp_const]
    exact congrArg (LinearSeries.comp _) (congrArg (LinearSeries.comp _)
      (congrArg LinearSeries.const (TensorProduct.ext_threefold fun u v w ↦ rfl)))
  · intro X Y Z
    refine Hom.ext ?_
    let cS (U V W : TopologicallyFreeModule a d) :=
      LinearSeries.const (TensorProduct.assoc k U.space V.space W.space).symm.toLinearMap
    change LinearSeries.comp (cS X Y Z)
        (LinearSeries.comp (braidingSeries (tensor h X Y) Z R) (cS Z X Y)) =
      LinearSeries.comp (B := X.space ⊗[k] (Z.space ⊗[k] Y.space))
        (fun N ↦ (braidingSeries Y Z R N).lTensor X.space)
        (LinearSeries.comp (B := (X.space ⊗[k] Z.space) ⊗[k] Y.space) (cS X Z Y)
          (fun N ↦ (braidingSeries X Z R N).rTensor Y.space))
    have h23 : (fun N ↦ (ser (HAdic.extend (pairAction Y Z) R) N).lTensor X.space) =
        LinearSeries.comp (cS X Y Z) (LinearSeries.comp
          (ser (HAdic.extend (tripleAction X Y Z) (HAdic.leg23 R)))
          (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)) := by
      rw [← const_comp_conj, const_comp_const_assoc]
      refine (congrArg ser (extend_tripleAction_legs X Y Z R).2).trans ?_
      rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        const_comp]
      rfl
    rw [braidingSeries_eq, braidingSeries_eq, braidingSeries_eq, extend_pairAction_left X Y Z h hR,
      ← FiniteType.LinearSeries.comp_rTensor, ← FiniteType.LinearSeries.comp_lTensor,
      (const_whisker _).1, (const_whisker _).2, h23,
      show (fun N ↦ (ser (HAdic.extend (pairAction X Z) R) N).rTensor Y.space) =
        ser (mapAlgHom ((moveLast X Y Z).conjAlgEquiv k).toAlgHom
          (HAdic.extend (tripleAction X Y Z) (HAdic.leg13 R))) from
        (congrArg ser (extend_tripleAction_leg13 X Y Z R).2.symm)]
    simp only [cS]
    erw [ser_mul]
    simp only [comp_assoc, const_comp_const, const_comp_const_assoc]
    rw [show (TensorProduct.assoc k X.space Z.space Y.space).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k Y.space Z.space).toLinearMap.lTensor X.space ∘ₗ
        (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap =
        (moveLast X Y Z).toLinearMap from rfl,
      ← comp_assoc (LinearSeries.const (moveLast X Y Z).toLinearMap), const_comp_conj]
    simp only [comp_assoc, const_comp_const]
    exact congrArg (LinearSeries.comp _) (congrArg (LinearSeries.comp _) (congrArg
      (LinearSeries.comp _) (congrArg LinearSeries.const
        (TensorProduct.ext_threefold fun u v w ↦ rfl))))

end TopologicallyFreeModule

end Canon.FormalQuantumGroup

end
