/-
The braiding of graded modules by a bicharacter.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightOperator
import Canon.Published3.QuantumGroup.WeightRepTensor
import Mathlib.Algebra.Group.AddChar
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings of graded modules

The weight representations of a root datum without simple roots are the modules graded by the
weights, the representations of a torus. A bicharacter `β` of the group of weights gives a braiding,
the flip multiplied by `β x y` on vectors of the weights `x` and `y`.

## Main definition

* `Published3.QuantumGroup.WeightRep.bicharacterBraided β`: the braided monoidal category.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

open Classical in
/-- The flip of a tensor product of weight representations, multiplied by `f x y` on the tensors of
vectors of the weights `x` and `y`. -/
def weightedFlip (f : X → X → k) (M N : WeightRep D k q) : M.V ⊗[k] N.V →ₗ[k] N.V ⊗[k] M.V :=
  (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ weightOperator M.isInternal N.isInternal f

/-- The value of the flip on a tensor of weight vectors. -/
theorem weightedFlip_tmul (f : X → X → k) (M N : WeightRep D k q) {x y : X} {v : M.V} {w : N.V}
    (hv : v ∈ M.weight x) (hw : w ∈ N.weight y) : weightedFlip f M N (v ⊗ₜ w) = f x y • w ⊗ₜ v := by
  classical
  rw [weightedFlip, LinearMap.comp_apply, weightOperator_tmul _ _ _ hv hw, map_smul]
  rfl

/-- The flips for inverse functions are inverse to each other. -/
theorem weightedFlip_comp (f g : X → X → k) (hfg : ∀ x y, f x y * g y x = 1) (M N : WeightRep D k q) :
    weightedFlip g N M ∘ₗ weightedFlip f M N = LinearMap.id :=
  tensor_ext_weight M.iSup_weight N.iSup_weight fun x y v hv w hw => by
    rw [LinearMap.comp_apply, weightedFlip_tmul f M N hv hw, map_smul, weightedFlip_tmul g N M hw hv,
      smul_smul, hfg, one_smul, LinearMap.id_apply]

/-- The flip preserves the weight. -/
theorem weightedFlip_mem (f : X → X → k) (M N : WeightRep D k q) (x : X) {t : M.V ⊗[k] N.V}
    (ht : t ∈ (tensorObj M N).weight x) : weightedFlip f M N t ∈ (tensorObj N M).weight x :=
  Submodule.tensorGrading_induction (p := fun t => weightedFlip f M N t ∈ (tensorObj N M).weight x)
    (by rw [map_zero]; exact zero_mem _)
    (fun a b hab v hv w hw => by
      rw [weightedFlip_tmul f M N hv hw, ← hab, add_comm]
      exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading hw hv))
    (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht

variable [IsEmpty I]

/-- The isomorphism `M ⊗ N ≅ N ⊗ M` given by a bicharacter. -/
def bicharacterIso (β : AddChar X (AddChar X kˣ)) (M N : WeightRep D k q) : M ⊗ N ≅ N ⊗ M :=
  isoOfLinearEquiv
    (LinearEquiv.ofLinearMap (weightedFlip (fun x y => (β x y : k)) M N)
      (weightedFlip (fun y x => (((β x y)⁻¹ : kˣ) : k)) N M)
      (weightedFlip_comp _ _ (fun y x => by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) N M)
      (weightedFlip_comp _ _ (fun x y => by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) M N))
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun x _ ht => weightedFlip_mem _ M N x ht)
    fun x _ ht => weightedFlip_mem _ N M x ht

/-- The **braided monoidal category of graded modules** attached to a bicharacter `β` of the group
`X`, with values in the units of `k`. The objects are the weight representations of a root datum
without simple roots, that is, the `k`-modules graded by `X`; the braiding `M ⊗ N ⟶ N ⊗ M` takes
`v ⊗ w` to `β x y • w ⊗ v` for `v` of weight `x` and `w` of weight `y`.

See more: dgno-braided-fusion-i p.91
Convention: `X` is any abelian group, written additively, `k` any commutative ring and the modules may have any rank; the source has finite groups and vector spaces of finite dimension. -/
@[instance_reducible]
def bicharacterBraided (β : AddChar X (AddChar X kˣ)) : BraidedCategory (WeightRep D k q) where
  braiding := bicharacterIso β
  braiding_naturality_right M N P f := hom_ext <|
    tensor_ext_weight M.iSup_weight N.iSup_weight fun x y v hv w hw => by
      change weightedFlip _ M P (v ⊗ₜ f.1 w) = f.1.rTensor M.V (weightedFlip _ M N (v ⊗ₜ w))
      rw [weightedFlip_tmul _ M N hv hw, weightedFlip_tmul _ M P hv (f.2.2.2 y w hw), map_smul]
      rfl
  braiding_naturality_left f P := hom_ext <|
    tensor_ext_weight (iSup_weight _) P.iSup_weight fun x y v hv w hw => by
      change weightedFlip _ _ P (f.1 v ⊗ₜ w) = f.1.lTensor P.V (weightedFlip _ _ P (v ⊗ₜ w))
      rw [weightedFlip_tmul _ _ P hv hw, weightedFlip_tmul _ _ P (f.2.2.2 x v hv) hw, map_smul]
      rfl
  hexagon_forward M N P := hom_ext <| TensorProduct.ext <|
    tensor_ext_weight M.iSup_weight N.iSup_weight fun x y v hv w hw => P.linearMap_ext fun z u hu => by
      change TensorProduct.assoc k _ _ _ (weightedFlip _ M (tensorObj N P) (v ⊗ₜ (w ⊗ₜ u))) =
        (weightedFlip _ M P).lTensor N.V (TensorProduct.assoc k _ _ _
          (weightedFlip _ M N (v ⊗ₜ w) ⊗ₜ u))
      refine (congrArg (TensorProduct.assoc k N.V P.V M.V) (weightedFlip_tmul _ M (tensorObj N P) hv
        (Submodule.tmul_mem_tensorGrading hw hu))).trans ?_
      rw [weightedFlip_tmul _ M N hv hw, ← smul_tmul', map_smul, map_smul, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, weightedFlip_tmul _ M P hv hu, tmul_smul, smul_smul, ← Units.val_mul,
        ← AddChar.map_add_eq_mul]
      exact map_smul _ _ _
  hexagon_reverse M N P := hom_ext <| TensorProduct.ext <| M.linearMap_ext fun x v hv =>
    tensor_ext_weight N.iSup_weight P.iSup_weight fun y z w hw u hu => by
      change (TensorProduct.assoc k _ _ _).symm (weightedFlip _ (tensorObj M N) P ((v ⊗ₜ w) ⊗ₜ u)) =
        (weightedFlip _ M P).rTensor N.V ((TensorProduct.assoc k _ _ _).symm
          (v ⊗ₜ weightedFlip _ N P (w ⊗ₜ u)))
      refine (congrArg (TensorProduct.assoc k P.V M.V N.V).symm (weightedFlip_tmul _ (tensorObj M N) P
        (Submodule.tmul_mem_tensorGrading hv hw) hu)).trans ?_
      rw [weightedFlip_tmul _ N P hw hu, tmul_smul, map_smul, map_smul, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, weightedFlip_tmul _ M P hv hu, ← smul_tmul', smul_smul, ← Units.val_mul,
        mul_comm, ← AddChar.mul_apply, ← AddChar.map_add_eq_mul]
      exact map_smul _ _ _

end Published3.QuantumGroup.WeightRep

end
