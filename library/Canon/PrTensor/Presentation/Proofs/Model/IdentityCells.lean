import Canon.Lemmas.PrTensor.Bimodule
import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.TensCells

/-!
# Identities among exhaustive cells of `Tens`

Where composites are exhibited by triangles, only identities leave classes alone. Hence, if all
endomorphisms of a bimodule category come from functors, its identity comes from the identity
functor, and if all endomorphisms of a tensor category come from bimodule categories, its
identity comes from the regular bimodule category.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace PrTensor

/-- A bimodule functor is unchanged by composition with an identity functor on the right. -/
theorem hom_comp_id_eq {k : Type u} [Field k] {C D : TensCat k} {M N : BimodCatB C D}
    (F : M ⟶ N) : F ≫ 𝟙 N = F := by
  obtain ⟨f, hp⟩ := F
  have key : f.comp (TensorCat.BimoduleFunctor.id k C.carrier D.carrier N.carrier) = f := by
    obtain @⟨G, ⟨⟩, ⟨⟩, hG, hm⟩ := f
    unfold TensorCat.BimoduleFunctor.comp TensorCat.BimoduleFunctor.id
      TensorCat.leftLinearComp TensorCat.rightLinearComp
    congr 1 <;> (try congr 1) <;> (try congr 1) <;> (try (funext a b)) <;>
      first
        | exact Category.id_comp _
        | exact Category.comp_id _
        | exact proof_irrel_heq _ _
  change BimodCatB.Hom.mk _ _ = BimodCatB.Hom.mk f hp
  congr 1

namespace TensCells

variable {k : Type u} [Field k] {Z : GammaSpace.{u + 1} 3} (A : TensCells k Z)

/-- Where every endomorphism of a bimodule category is a functor and functors compose, its
identity is the identity functor. -/
theorem identity_bimodule_eq (hZ : IsInjectivelyFibrant Z) {C D : TensCat k}
    (hS : (firstLine (Hom (A.obj C) (A.obj D))).IsSegalSpace) (M : BimodCatB C D)
    (hE : Function.Surjective fun F : M ⟶ M ↦ SSet.π₀.mk (A.functor F))
    (hcomp : ∀ F G : M ⟶ M,
      ∃ σ, IsComposite (A.functor F) (A.functor G) (A.functor (F ≫ G)) σ) :
    SSet.π₀.mk (MultiSimplicialSpace.identity (A.bimodule M)) =
      SSet.π₀.mk (A.functor (𝟙 M)) := by
  obtain ⟨F, hF⟩ := hE (SSet.π₀.mk (MultiSimplicialSpace.identity (A.bimodule M)))
  obtain ⟨σ, hσ⟩ := hcomp F (𝟙 M)
  rw [hom_comp_id_eq F] at hσ
  exact hF.symm.trans (BrTensModel.Universe.MultiSimplicialSpace.IsComposite.π₀_mk_eq (hσ := hσ)
    (isInjectivelyFibrant_hom _ _
    (GammaSpace.isInjectivelyFibrant_level hZ 1)) hS (isComposite_degeneracy_zero _) hF rfl)

/-- Where every endomorphism of a tensor category is a bimodule category and these compose by
relative products, its identity is its regular bimodule category. -/
theorem identity_obj_eq (hZ : IsInjectivelyFibrant Z)
    (hS : (firstLine (Z.level 1)).IsSegalSpace) (C : TensCat k)
    (hE : Function.Surjective fun M : BimodCatB C C ↦ SSet.π₀.mk (A.bimodule M))
    (hcomp : ∀ {M N R : BimodCatB C C}, BimodCatB.Composite M N R →
      ∃ σ, IsComposite (A.bimodule M) (A.bimodule N) (A.bimodule R) σ) :
    SSet.π₀.mk (MultiSimplicialSpace.identity (A.obj C)) =
      SSet.π₀.mk (A.bimodule (BimodCatB.regular C)) := by
  obtain ⟨M, hM⟩ := hE (SSet.π₀.mk (MultiSimplicialSpace.identity (A.obj C)))
  obtain ⟨σ, hσ⟩ := hcomp (BimodCatB.Composite.ofRightAction M)
  exact hM.symm.trans (BrTensModel.Universe.MultiSimplicialSpace.IsComposite.π₀_mk_eq (hσ := hσ)
    (GammaSpace.isInjectivelyFibrant_level hZ 1) hS (isComposite_degeneracy_zero _) hM rfl)

end TensCells

end BraidedDualizability.TensModel

end
