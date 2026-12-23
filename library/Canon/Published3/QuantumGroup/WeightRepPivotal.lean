/-
The pivotal structures of the weight representations of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.ProjectiveWeightRep
import Canon.Published3.QuantumGroup.WeightRepBidual

/-!
# The pivotal structures of the weight representations

A character `χ` of the weight lattice of a quantum group with `χ (α i) = q_i ^ 2` for all simple
roots, where `q_i = q ^ d_i`, gives a pivotal structure on the category of finitely generated
projective weight representations.

## Main definition

* `Published3.QuantumGroup.ProjectiveWeightRep.pivotalOfCharacter χ hχ`: the pivotal structure.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace ProjectiveWeightRep

variable (χ : AddChar X kˣ) (hχ : ∀ i, χ (α i) = q ^ (2 * C.d i))

/-- The isomorphisms from the weight representations to their double duals are natural. -/
theorem bidualIso_naturality {M N : ProjectiveWeightRep D k q} (f : M ⟶ N) :
    f ≫ (bidualIso χ hχ N).hom = (bidualIso χ hχ M).hom ≫ (fᘁ)ᘁ := by
  refine ObjectProperty.hom_ext _ (WeightRep.hom_ext (LinearMap.ext fun v =>
    LinearMap.ext fun g : Module.Dual k N.obj.V => ?_))
  refine Eq.trans ?_ (dual_apply (fᘁ) ((bidualIso χ hχ M).hom.hom.1 v) g).symm
  refine Eq.trans ?_ (dual_apply f g (M.obj.characterAction χ v)).symm
  exact congrArg g (M.obj.hom_characterAction χ f.hom v).symm

/-- The isomorphisms from the weight representations to their double duals are compatible with the
tensor product. -/
theorem bidualIso_tensor (M N : ProjectiveWeightRep D k q) :
    (bidualIso χ hχ (M ⊗ N)).hom ≫ doubleDualTensorHom M N =
      (bidualIso χ hχ M).hom ⊗ₘ (bidualIso χ hχ N).hom := by
  rw [doubleDualTensorHom, ← Category.assoc, ← Iso.eq_comp_inv]
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := Nᘁ ⊗ Mᘁ)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, rightDualTensorIso_inv_comp_evaluation]
  refine ObjectProperty.hom_ext _ (WeightRep.hom_ext (TensorProduct.ext_fourfold'
    fun v w (g : Module.Dual k N.obj.V) (f : Module.Dual k M.obj.V) => ?_))
  have h1 := congrArg (fun u : (Nᘁ ⊗ Mᘁ) ⊗ (M ⊗ N) ⟶ 𝟙_ (ProjectiveWeightRep D k q) =>
      u.hom.1 ((g ⊗ₜ[k] f) ⊗ₜ[k] (M.obj.characterAction χ v ⊗ₜ[k] N.obj.characterAction χ w)))
    (rightDualTensorIso_inv_comp_evaluation M N)
  refine Eq.trans ?_ ((h1.trans (tensor_evaluation_apply M N g f _ _)).trans ?_)
  · exact congrArg (show Module.Dual k (M ⊗ N).obj.V from
      (rightDualTensorIso M N).inv.hom.1 (g ⊗ₜ[k] f)) (M.obj.characterAction_tmul χ N.obj v w)
  · refine Eq.trans ?_ (tensor_evaluation_apply Nᘁ Mᘁ ((bidualIso χ hχ M).hom.hom.1 v)
      ((bidualIso χ hχ N).hom.hom.1 w) g f).symm
    exact mul_comm (f (M.obj.characterAction χ v)) (g (N.obj.characterAction χ w))

/-- The **pivotal structure** on the category of finitely generated projective weight
representations that is given by a character `χ` of the group of weights with `χ (α i) = q_i ^ 2`
for all simple roots, where `q_i = q ^ d_i`: the isomorphism from a representation `M` to its double
dual sends a vector `v` of weight `x` to the functional `f ↦ χ(x) f(v)` on the dual of `M`.

See more: snyder-tingley-half-twist p.16
See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.16
See more: dsps-dualizable-tensor-categories p.85
Convention: the second source takes the element `K_2ρ`, hence the character `x ↦ q ^ (2ρ, x)`; every character with the same values at the simple roots acts as a pivotal element. -/
@[instance_reducible]
def pivotalOfCharacter : PivotalCategoryB (ProjectiveWeightRep D k q) where
  pivotalIso := bidualIso χ hχ
  pivotalIso_naturality := bidualIso_naturality χ hχ
  pivotalIso_tensor := bidualIso_tensor χ hχ

end ProjectiveWeightRep

end Published3.QuantumGroup

end
