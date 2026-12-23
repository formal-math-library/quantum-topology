/-
The monoidal category of weight representations of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRepTensorObj
import Canon.Published3.QuantumGroup.WeightRepTrivial
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal category of weight representations

With the tensor product `Published3.QuantumGroup.WeightRep.tensorObj M N`, through the coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, and the trivial representation
`Published3.QuantumGroup.WeightRep.trivial D k q` the weight representations of a quantum group form
a monoidal category, `Published3.QuantumGroup.WeightRep.monoidalCategory`.  It is `k`-linear.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

/-- A morphism of weight representations commutes with the elements `K_μ`. -/
theorem hom_comp_K {M N : WeightRep D k q} (f : M ⟶ N) (μ : X →+ ℤ) :
    f.1 ∘ₗ M.K μ = N.K μ ∘ₗ f.1 :=
  M.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.K_apply μ hv, map_smul,
      N.K_apply μ (f.2.2.2 x v hv)]

/-- The tensor product of two morphisms of weight representations commutes with the operators of
`E_i`. -/
theorem map_comp_tensorE {M M' N N' : WeightRep D k q} (f : M ⟶ M') (g : N ⟶ N') (i : I) :
    TensorProduct.map f.1 g.1 ∘ₗ (tensorObj M N).E i =
      (tensorObj M' N').E i ∘ₗ TensorProduct.map f.1 g.1 := by
  change _ ∘ₗ tensorE M N i = tensorE M' N' i ∘ₗ _
  rw [tensorE, tensorE, LinearMap.comp_add, LinearMap.add_comp, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp, f.2.1, g.2.1,
    hom_comp_K g]
  rfl

/-- The tensor product of two morphisms of weight representations commutes with the operators of
`F_i`. -/
theorem map_comp_tensorF {M M' N N' : WeightRep D k q} (f : M ⟶ M') (g : N ⟶ N') (i : I) :
    TensorProduct.map f.1 g.1 ∘ₗ (tensorObj M N).F i =
      (tensorObj M' N').F i ∘ₗ TensorProduct.map f.1 g.1 := by
  change _ ∘ₗ tensorF M N i = tensorF M' N' i ∘ₗ _
  rw [tensorF, tensorF, LinearMap.comp_add, LinearMap.add_comp, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp, f.2.2.1, g.2.2.1,
    hom_comp_K f]
  rfl

/-- The associativity isomorphism of the tensor product of modules commutes with the operators of
`E_i`. -/
theorem assoc_comp_tensorE (M N P : WeightRep D k q) (i : I) :
    (TensorProduct.assoc k M.V N.V P.V).toLinearMap ∘ₗ (tensorObj (tensorObj M N) P).E i =
      (tensorObj M (tensorObj N P)).E i ∘ₗ (TensorProduct.assoc k M.V N.V P.V).toLinearMap := by
  change _ ∘ₗ tensorE (tensorObj M N) P i = tensorE M (tensorObj N P) i ∘ₗ _
  rw [tensorE, tensorE, tensorObj_K]
  refine TensorProduct.ext_threefold fun u v w => ?_
  change TensorProduct.assoc k M.V N.V P.V
      ((M.E i u ⊗ₜ N.K (C.d i • h i) v + u ⊗ₜ N.E i v) ⊗ₜ P.K (C.d i • h i) w +
        (u ⊗ₜ v) ⊗ₜ P.E i w) =
    M.E i u ⊗ₜ (N.K (C.d i • h i) v ⊗ₜ P.K (C.d i • h i) w) +
      u ⊗ₜ (N.E i v ⊗ₜ P.K (C.d i • h i) w + v ⊗ₜ P.E i w)
  rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_tmul, TensorProduct.tmul_add, add_assoc]

/-- The associativity isomorphism of the tensor product of modules commutes with the operators of
`F_i`. -/
theorem assoc_comp_tensorF (M N P : WeightRep D k q) (i : I) :
    (TensorProduct.assoc k M.V N.V P.V).toLinearMap ∘ₗ (tensorObj (tensorObj M N) P).F i =
      (tensorObj M (tensorObj N P)).F i ∘ₗ (TensorProduct.assoc k M.V N.V P.V).toLinearMap := by
  change _ ∘ₗ tensorF (tensorObj M N) P i = tensorF M (tensorObj N P) i ∘ₗ _
  rw [tensorF, tensorF, tensorObj_K]
  refine TensorProduct.ext_threefold fun u v w => ?_
  change TensorProduct.assoc k M.V N.V P.V
      ((M.F i u ⊗ₜ v + M.K (-(C.d i • h i)) u ⊗ₜ N.F i v) ⊗ₜ w +
        (M.K (-(C.d i • h i)) u ⊗ₜ N.K (-(C.d i • h i)) v) ⊗ₜ P.F i w) =
    M.F i u ⊗ₜ (v ⊗ₜ w) +
      M.K (-(C.d i • h i)) u ⊗ₜ (N.F i v ⊗ₜ w + N.K (-(C.d i • h i)) v ⊗ₜ P.F i w)
  rw [TensorProduct.add_tmul, map_add, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_tmul, TensorProduct.tmul_add, add_assoc]

/-- The left unit isomorphism of the tensor product of modules commutes with the operators of
`E_i`. -/
theorem lid_comp_tensorE (M : WeightRep D k q) (i : I) :
    (TensorProduct.lid k M.V).toLinearMap ∘ₗ (tensorObj (trivial D k q) M).E i =
      M.E i ∘ₗ (TensorProduct.lid k M.V).toLinearMap := by
  refine TensorProduct.ext' fun (c : k) (v : M.V) => ?_
  change TensorProduct.lid k M.V ((0 : k) ⊗ₜ M.K (C.d i • h i) v + c ⊗ₜ M.E i v) = M.E i (c • v)
  rw [TensorProduct.zero_tmul, zero_add, TensorProduct.lid_tmul, map_smul]

/-- The left unit isomorphism of the tensor product of modules commutes with the operators of
`F_i`. -/
theorem lid_comp_tensorF (M : WeightRep D k q) (i : I) :
    (TensorProduct.lid k M.V).toLinearMap ∘ₗ (tensorObj (trivial D k q) M).F i =
      M.F i ∘ₗ (TensorProduct.lid k M.V).toLinearMap := by
  change _ ∘ₗ tensorF (trivial D k q) M i = _
  rw [tensorF, trivial_K]
  refine TensorProduct.ext' fun (c : k) (v : M.V) => ?_
  change TensorProduct.lid k M.V ((0 : k) ⊗ₜ v + c ⊗ₜ M.F i v) = M.F i (c • v)
  rw [TensorProduct.zero_tmul, zero_add, TensorProduct.lid_tmul, map_smul]

/-- The right unit isomorphism of the tensor product of modules commutes with the operators of
`E_i`. -/
theorem rid_comp_tensorE (M : WeightRep D k q) (i : I) :
    (TensorProduct.rid k M.V).toLinearMap ∘ₗ (tensorObj M (trivial D k q)).E i =
      M.E i ∘ₗ (TensorProduct.rid k M.V).toLinearMap := by
  change _ ∘ₗ tensorE M (trivial D k q) i = _
  rw [tensorE, trivial_K]
  refine TensorProduct.ext' fun (v : M.V) (c : k) => ?_
  change TensorProduct.rid k M.V (M.E i v ⊗ₜ c + v ⊗ₜ (0 : k)) = M.E i (c • v)
  rw [TensorProduct.tmul_zero, add_zero, TensorProduct.rid_tmul, map_smul]

/-- The right unit isomorphism of the tensor product of modules commutes with the operators of
`F_i`. -/
theorem rid_comp_tensorF (M : WeightRep D k q) (i : I) :
    (TensorProduct.rid k M.V).toLinearMap ∘ₗ (tensorObj M (trivial D k q)).F i =
      M.F i ∘ₗ (TensorProduct.rid k M.V).toLinearMap := by
  refine TensorProduct.ext' fun (v : M.V) (c : k) => ?_
  change TensorProduct.rid k M.V (M.F i v ⊗ₜ c + M.K (-(C.d i • h i)) v ⊗ₜ (0 : k)) = M.F i (c • v)
  rw [TensorProduct.tmul_zero, add_zero, TensorProduct.rid_tmul, map_smul]

/-- The isomorphism of weight representations given by a linear equivalence that commutes with the
operators `E_i` and `F_i` and preserves the weight in both directions. -/
def isoOfLinearEquiv {M N : WeightRep D k q} (e : M.V ≃ₗ[k] N.V)
    (hE : ∀ i, e.toLinearMap ∘ₗ M.E i = N.E i ∘ₗ e.toLinearMap)
    (hF : ∀ i, e.toLinearMap ∘ₗ M.F i = N.F i ∘ₗ e.toLinearMap)
    (hw : ∀ x, ∀ v ∈ M.weight x, e v ∈ N.weight x)
    (hw' : ∀ x, ∀ w ∈ N.weight x, e.symm w ∈ M.weight x) : M ≅ N where
  hom := ⟨e.toLinearMap, hE, hF, hw⟩
  inv := ⟨e.symm.toLinearMap,
    fun i => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (hE i) (e.symm v)).symm),
    fun i => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (hF i) (e.symm v)).symm), hw'⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- The tensor product, the tensor product of morphisms, the unit and the associativity and unit
isomorphisms of weight representations: those of the tensor product of modules. -/
@[instance_reducible]
def monoidalCategoryStruct : MonoidalCategoryStruct (WeightRep D k q) where
  tensorObj := tensorObj
  whiskerLeft M _ _ f := ⟨TensorProduct.map LinearMap.id f.1,
    map_comp_tensorE (𝟙 M) f, map_comp_tensorF (𝟙 M) f,
    fun _ _ ht => Submodule.map_mem_tensorGrading (fun _ _ hv => hv) f.2.2.2 ht⟩
  whiskerRight f N := ⟨TensorProduct.map f.1 LinearMap.id,
    map_comp_tensorE f (𝟙 N), map_comp_tensorF f (𝟙 N),
    fun _ _ ht => Submodule.map_mem_tensorGrading f.2.2.2 (fun _ _ hw => hw) ht⟩
  tensorHom f g := ⟨TensorProduct.map f.1 g.1, map_comp_tensorE f g, map_comp_tensorF f g,
    fun _ _ ht => Submodule.map_mem_tensorGrading f.2.2.2 g.2.2.2 ht⟩
  tensorUnit := trivial D k q
  associator M N P :=
    isoOfLinearEquiv (TensorProduct.assoc k M.V N.V P.V)
      (assoc_comp_tensorE M N P) (assoc_comp_tensorF M N P)
      (fun _ _ ht => Submodule.assoc_mem_tensorGrading ht)
      (fun _ _ ht => Submodule.assoc_symm_mem_tensorGrading ht)
  leftUnitor M :=
    isoOfLinearEquiv (TensorProduct.lid k M.V)
      (lid_comp_tensorE M) (lid_comp_tensorF M)
      (fun _ _ ht => Submodule.lid_mem_of_mem_tensorGrading
        (fun _ ha => singleDegree_of_ne k k ha) ht)
      (fun _ _ hv => Submodule.lid_symm_mem_tensorGrading (singleDegree_self k k 0) hv)
  rightUnitor M :=
    isoOfLinearEquiv (TensorProduct.rid k M.V)
      (rid_comp_tensorE M) (rid_comp_tensorF M)
      (fun _ _ ht => Submodule.rid_mem_of_mem_tensorGrading
        (fun _ ha => singleDegree_of_ne k k ha) ht)
      (fun _ _ hv => Submodule.rid_symm_mem_tensorGrading (singleDegree_self k k 0) hv)

instance : (forget (D := D) (k := k) (q := q)).Faithful where
  map_injective hfg := hom_ext (ModuleCat.hom_ext_iff.mp hfg)

/-- The **monoidal category of weight representations** of the quantum group of a root datum, over a
commutative ring `k` at a unit `q`.

* The tensor product of two objects is `WeightRep.tensorObj`, with the action through the coproduct
  `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`; the tensor product of two
  morphisms is the tensor product of the two linear maps.
* The unit object is the trivial representation `k`.
* The associativity isomorphism is `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`, and the left and right unit
  isomorphisms are `c ⊗ v ↦ c • v` and `v ⊗ c ↦ c • v`.

See more: egno-tensor-categories p.109
See more: egno-tensor-categories p.120
Convention: the monoidal category of modules over a bialgebra, for the weight representations and the coproduct of Theorem 5.7.2 of the cited book. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory (WeightRep D k q) :=
  letI := monoidalCategoryStruct (D := D) (k := k) (q := q)
  Monoidal.induced forget
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by simp; rfl
      whiskerRight_eq := fun _ _ => by simp; rfl
      tensorHom_eq := fun _ _ => by simp; rfl
      associator_eq := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

instance instMonoidalCategory : MonoidalCategory (WeightRep D k q) :=
  monoidalCategory

instance monoidalPreadditive : MonoidalPreadditive (WeightRep D k q) where
  whiskerLeft_zero := hom_ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := hom_ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.map_add_left _ _ _)

instance monoidalLinear : MonoidalLinear k (WeightRep D k q) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (TensorProduct.map_smul_right _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (TensorProduct.map_smul_left _ _ _)

end WeightRep

end Published3.QuantumGroup

end
