import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Tensor
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The monoidal category of weight representations

Morphisms preserve weights and commute with the operators; `tensorStruct` is the tensor structure
with given associators, and the usual associators make a monoidal category.
-/

open scoped TensorProduct
open CategoryTheory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}

section Category

variable {V V' W W' : WeightRepresentation R q}

/-- A morphism of weight representations: a linear map that preserves weights and commutes with
every `E i` and `F i`.


-/
@[ext]
structure Hom (V W : WeightRepresentation R q) where
  /-- The linear map. -/
  toLinearMap : V.space →ₗ[S] W.space
  map_mem : ∀ μ, ∀ v ∈ V.weightSpace μ, toLinearMap v ∈ W.weightSpace μ
  comm_E : ∀ i v, toLinearMap (V.E i v) = W.E i (toLinearMap v)
  comm_F : ∀ i v, toLinearMap (V.F i v) = W.F i (toLinearMap v)

/-- Weight representations form a category. -/
instance : Category (WeightRepresentation R q) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap,
    fun μ v h => g.map_mem μ _ (f.map_mem μ v h),
    fun i v => by simp [f.comm_E, g.comm_E], fun i v => by simp [f.comm_F, g.comm_F]⟩

@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
theorem id_toLinearMap (V : WeightRepresentation R q) :
    (𝟙 V : V ⟶ V).toLinearMap = LinearMap.id :=
  rfl

@[simp]
theorem comp_toLinearMap {U : WeightRepresentation R q} (f : V ⟶ W) (g : W ⟶ U) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

theorem map_K (f : V ⟶ W) (i : I) (v : V.space) :
    f.toLinearMap (V.K i v) = W.K i (f.toLinearMap v) :=
  LinearMap.congr_fun (V.ext_weight (f := f.toLinearMap ∘ₗ V.K i) (g := W.K i ∘ₗ f.toLinearMap)
    fun μ x hx => by simp [V.K_apply i hx, W.K_apply i (f.map_mem μ x hx)]) v

theorem map_Kinv (f : V ⟶ W) (i : I) (v : V.space) :
    f.toLinearMap (V.Kinv i v) = W.Kinv i (f.toLinearMap v) :=
  LinearMap.congr_fun (V.ext_weight (f := f.toLinearMap ∘ₗ V.Kinv i)
    (g := W.Kinv i ∘ₗ f.toLinearMap)
    fun μ x hx => by simp [V.Kinv_apply i hx, W.Kinv_apply i (f.map_mem μ x hx)]) v

instance : Zero (V ⟶ W) := ⟨⟨0, by simp, by simp, by simp⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap,
    fun μ v h => add_mem (f.map_mem μ v h) (g.map_mem μ v h),
    fun i v => by simp [f.comm_E, g.comm_E], fun i v => by simp [f.comm_F, g.comm_F]⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f => ⟨-f.toLinearMap, fun μ v h => neg_mem (f.map_mem μ v h),
    fun i v => by simp [f.comm_E], fun i v => by simp [f.comm_F]⟩⟩

instance : SMul S (V ⟶ W) :=
  ⟨fun r f => ⟨r • f.toLinearMap, fun μ v h => Submodule.smul_mem _ r (f.map_mem μ v h),
    fun i v => by simp [f.comm_E], fun i v => by simp [f.comm_F]⟩⟩

@[simp]
theorem zero_toLinearMap : (0 : V ⟶ W).toLinearMap = 0 :=
  rfl

@[simp]
theorem add_toLinearMap (f g : V ⟶ W) : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  rfl

@[simp]
theorem smul_toLinearMap (r : S) (f : V ⟶ W) : (r • f).toLinearMap = r • f.toLinearMap :=
  rfl

instance : AddCommGroup (V ⟶ W) where
  add_assoc f g h := hom_ext (add_assoc _ _ _)
  zero_add f := hom_ext (zero_add _)
  add_zero f := hom_ext (add_zero _)
  add_comm f g := hom_ext (add_comm _ _)
  neg_add_cancel f := hom_ext (neg_add_cancel f.toLinearMap)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Preadditive (WeightRepresentation R q) where
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp _ _ _)

instance : Module S (V ⟶ W) :=
  Function.Injective.module S ⟨⟨Hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => hom_ext)
    fun _ _ => rfl

/-- Morphisms are added and multiplied by scalars pointwise. -/
instance : Linear S (WeightRepresentation R q) where
  smul_comp _ _ _ _ _ _ := hom_ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (LinearMap.smul_comp _ _ _)

/-- An isomorphism from a linear equivalence that preserves weights and commutes with the
operators. -/
def isoOfLinearEquiv (e : V.space ≃ₗ[S] W.space)
    (hmem : ∀ μ, ∀ v ∈ V.weightSpace μ, e v ∈ W.weightSpace μ)
    (hmem' : ∀ μ, ∀ w ∈ W.weightSpace μ, e.symm w ∈ V.weightSpace μ)
    (hE : ∀ i v, e (V.E i v) = W.E i (e v)) (hF : ∀ i v, e (V.F i v) = W.F i (e v)) :
    V ≅ W where
  hom := ⟨e.toLinearMap, hmem, hE, hF⟩
  inv := ⟨e.symm.toLinearMap, hmem',
    fun i w => e.symm_apply_eq.2 (by simp [hE]),
    fun i w => e.symm_apply_eq.2 (by simp [hF])⟩
  hom_inv_id := hom_ext (by ext; simp)
  inv_hom_id := hom_ext (by ext; simp)

theorem map_tensorWeightSpace {f : V.space →ₗ[S] V'.space} {g : W.space →ₗ[S] W'.space}
    (hf : ∀ μ, ∀ v ∈ V.weightSpace μ, f v ∈ V'.weightSpace μ)
    (hg : ∀ μ, ∀ w ∈ W.weightSpace μ, g w ∈ W'.weightSpace μ) (l : X) :
    ∀ x ∈ V.tensorWeightSpace W l, TensorProduct.map f g x ∈ V'.tensorWeightSpace W' l :=
  V.tensorWeightSpace_le W (N := (V'.tensorWeightSpace W' l).comap (TensorProduct.map f g))
    fun μ ν h v hv w hw => h ▸ V'.tmul_mem_tensorWeightSpace W' (hf μ v hv) (hg ν w hw)

theorem map_tensorF (f : V ⟶ V') (g : W ⟶ W') (i : I) (x : V.space ⊗[S] W.space) :
    TensorProduct.map f.toLinearMap g.toLinearMap (V.tensorF W i x) =
      V'.tensorF W' i (TensorProduct.map f.toLinearMap g.toLinearMap x) :=
  LinearMap.congr_fun (f := TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ V.tensorF W i)
    (g := V'.tensorF W' i ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap)
    (TensorProduct.ext' fun v w => by simp [tensorF_tmul, f.comm_F, g.comm_F, map_Kinv]) x

/-- The tensor product of two morphisms. -/
def tensorHom (f : V ⟶ V') (g : W ⟶ W') : tensor V W ⟶ tensor V' W' where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  map_mem := map_tensorWeightSpace f.map_mem g.map_mem
  comm_E i x := by
    refine LinearMap.congr_fun (?_ : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
      V.tensorE W i = V'.tensorE W' i ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap) x
    exact TensorProduct.ext' fun v w => by
      simp [tensorE_tmul, f.comm_E, g.comm_E, map_K]
  comm_F i x := map_tensorF f g i x

variable (V W) (U : WeightRepresentation R q)

/-- The associator. -/
def associator : tensor (tensor V W) U ≅ tensor V (tensor W U) :=
  isoOfLinearEquiv (TensorProduct.assoc S V.space W.space U.space)
    (fun l => (tensor V W).tensorWeightSpace_le U
      (N := ((tensor V (tensor W U)).weightSpace l).comap
        (TensorProduct.assoc S V.space W.space U.space).toLinearMap)
      fun m t hmt x hx u hu => by
        refine V.tensorWeightSpace_le W (N := ((tensor V (tensor W U)).weightSpace l).comap
          ((TensorProduct.assoc S V.space W.space U.space).toLinearMap ∘ₗ
            (TensorProduct.mk S (V.space ⊗[S] W.space) U.space).flip u))
          (fun μ ν h v hv w hw => ?_) hx
        subst h hmt
        rw [add_assoc]
        exact V.tmul_mem_tensorWeightSpace (tensor W U) hv
          (W.tmul_mem_tensorWeightSpace U hw hu))
    (fun l => V.tensorWeightSpace_le (tensor W U)
      (N := ((tensor (tensor V W) U).weightSpace l).comap
        (TensorProduct.assoc S V.space W.space U.space).symm.toLinearMap)
      fun μ m hμm v hv x hx => by
        refine W.tensorWeightSpace_le U (N := ((tensor (tensor V W) U).weightSpace l).comap
          ((TensorProduct.assoc S V.space W.space U.space).symm.toLinearMap ∘ₗ
            TensorProduct.mk S V.space (W.space ⊗[S] U.space) v))
          (fun ν t h w hw u hu => ?_) hx
        subst h hμm
        rw [← add_assoc]
        exact (tensor V W).tmul_mem_tensorWeightSpace U (V.tmul_mem_tensorWeightSpace W hv hw) hu)
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.assoc S V.space W.space U.space).toLinearMap ∘ₗ
        (tensor V W).tensorE U i)
      (g := V.tensorE (tensor W U) i ∘ₗ
        (TensorProduct.assoc S V.space W.space U.space).toLinearMap)
      (TensorProduct.ext_threefold fun v w u => by
        change (TensorProduct.assoc S V.space W.space U.space)
            ((V.E i v ⊗ₜ W.K i w + v ⊗ₜ W.E i w) ⊗ₜ U.K i u + (v ⊗ₜ w) ⊗ₜ U.E i u) =
          V.E i v ⊗ₜ (tensor W U).K i (w ⊗ₜ u) + v ⊗ₜ W.tensorE U i (w ⊗ₜ u)
        rw [K_tmul, tensorE_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          map_add, add_assoc]
        rfl) x)
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.assoc S V.space W.space U.space).toLinearMap ∘ₗ
        (tensor V W).tensorF U i)
      (g := V.tensorF (tensor W U) i ∘ₗ
        (TensorProduct.assoc S V.space W.space U.space).toLinearMap)
      (TensorProduct.ext_threefold fun v w u => by
        change (TensorProduct.assoc S V.space W.space U.space)
            ((V.F i v ⊗ₜ w + V.Kinv i v ⊗ₜ W.F i w) ⊗ₜ u +
              (tensor V W).Kinv i (v ⊗ₜ w) ⊗ₜ U.F i u) =
          V.F i v ⊗ₜ (w ⊗ₜ u) + V.Kinv i v ⊗ₜ W.tensorF U i (w ⊗ₜ u)
        rw [Kinv_tmul, tensorF_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          map_add, add_assoc]
        rfl) x)

/-- The left unitor. -/
def leftUnitor : tensor (unit R q) V ≅ V :=
  isoOfLinearEquiv (TensorProduct.lid S V.space)
    (fun l => (unit R q).tensorWeightSpace_le V
      (N := (V.weightSpace l).comap (TensorProduct.lid S V.space).toLinearMap)
      fun μ ν h r hr v hv => by
        rcases eq_or_ne μ 0 with rfl | hμ
        · rw [zero_add] at h
          exact h ▸ Submodule.smul_mem _ r hv
        · rw [unit_weightSpace_eq_bot R q hμ, Submodule.mem_bot] at hr
          subst hr
          simp)
    (fun l v hv => by
      simpa using (unit R q).tmul_mem_tensorWeightSpace V
        (mem_unit_weightSpace_zero R q 1) hv)
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.lid S V.space).toLinearMap ∘ₗ (unit R q).tensorE V i)
      (g := V.E i ∘ₗ (TensorProduct.lid S V.space).toLinearMap)
      (TensorProduct.ext' fun r v => by
        change (TensorProduct.lid S V.space) ((0 : S) ⊗ₜ V.K i v + r ⊗ₜ V.E i v) = _
        simp) x)
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.lid S V.space).toLinearMap ∘ₗ (unit R q).tensorF V i)
      (g := V.F i ∘ₗ (TensorProduct.lid S V.space).toLinearMap)
      (TensorProduct.ext' fun r v => by
        change (TensorProduct.lid S V.space) ((0 : S) ⊗ₜ v + (unit R q).Kinv i r ⊗ₜ V.F i v) = _
        rw [unit_Kinv]
        simp) x)

/-- The right unitor. -/
def rightUnitor : tensor V (unit R q) ≅ V :=
  isoOfLinearEquiv (TensorProduct.rid S V.space)
    (fun l => V.tensorWeightSpace_le (unit R q)
      (N := (V.weightSpace l).comap (TensorProduct.rid S V.space).toLinearMap)
      fun μ ν h v hv r hr => by
        rcases eq_or_ne ν 0 with rfl | hν
        · rw [add_zero] at h
          exact h ▸ Submodule.smul_mem _ r hv
        · rw [unit_weightSpace_eq_bot R q hν, Submodule.mem_bot] at hr
          subst hr
          simp)
    (fun l v hv => by
      simpa using V.tmul_mem_tensorWeightSpace (unit R q) hv
        (mem_unit_weightSpace_zero R q 1))
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.rid S V.space).toLinearMap ∘ₗ V.tensorE (unit R q) i)
      (g := V.E i ∘ₗ (TensorProduct.rid S V.space).toLinearMap)
      (TensorProduct.ext' fun v r => by
        change (TensorProduct.rid S V.space) (V.E i v ⊗ₜ (unit R q).K i r + v ⊗ₜ (0 : S)) = _
        rw [unit_K]
        simp) x)
    (fun i x => LinearMap.congr_fun
      (f := (TensorProduct.rid S V.space).toLinearMap ∘ₗ V.tensorF (unit R q) i)
      (g := V.F i ∘ₗ (TensorProduct.rid S V.space).toLinearMap)
      (TensorProduct.ext' fun v r => by
        change (TensorProduct.rid S V.space) (V.F i v ⊗ₜ r + V.Kinv i v ⊗ₜ (0 : S)) = _
        simp) x)

variable (R q) in
/-- The tensor product of weight representations, the unit and the unit isomorphisms, with given
associators. -/
@[instance_reducible]
def tensorStruct
    (α : ∀ A B C : WeightRepresentation R q,
      tensor (tensor A B) C ≅ tensor A (tensor B C)) :
    MonoidalCategoryStruct (WeightRepresentation R q) where
  tensorObj := tensor
  tensorHom := tensorHom
  whiskerLeft A _ _ g := tensorHom (𝟙 A) g
  whiskerRight f B := tensorHom f (𝟙 B)
  tensorUnit := unit R q
  associator := α
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

instance : MonoidalCategoryStruct (WeightRepresentation R q) :=
  tensorStruct R q associator

/-- Weight representations form a monoidal category: weights add, the operators act through
`E ↦ E ⊗ K + 1 ⊗ E`, `F ↦ F ⊗ 1 + K⁻¹ ⊗ F`, the unit is the ring in weight zero and the
associator is the usual one.


-/
instance monoidal : MonoidalCategory (WeightRepresentation R q) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext TensorProduct.map_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext (TensorProduct.map_comp _ _ _ _).symm)
    (associator_naturality := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (leftUnitor_naturality := fun f => hom_ext (TensorProduct.ext' fun r v =>
      (map_smul f.toLinearMap r v).symm))
    (rightUnitor_naturality := fun f => hom_ext (TensorProduct.ext' fun v r =>
      (map_smul f.toLinearMap r v).symm))
    (pentagon := fun _ _ _ _ => hom_ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (triangle := fun _ _ => hom_ext (TensorProduct.ext_threefold fun a r b =>
      (TensorProduct.smul_tmul r a b).symm))

end Category

end WeightRepresentation

end Canon

end
