import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Labels
import Canon.PrTensor.Presentation.Proofs.Model.MoritaAssembly

/-!
# Identities and the unit of a model

The labels of a model have identities as identity labels, and its vector spaces label a unit
object of the functor on Segal's category.

## Main results

* `BraidedDualizability.TensModel.TensorModel.isUnitObj_vect`: vector spaces label a unit.
* `BraidedDualizability.TensModel.TensorModel.labelsIdentities`: identities label identities.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor (TensCat BimodCatB BrTensCat TensPresentation)

namespace BraidedDualizability.TensModel.TensorModel

open BrTensModel.Universe

variable {k : Type u} [Field k] (T : TensorModel k)

/-- The functor of a model on Segal's category is a symmetric monoidal complete 3-fold Segal
space. -/
theorem isSymmetricMonoidalComplete :
    IsSymmetricMonoidalComplete (ofGammaSpace T.category.space) :=
  isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal

/-- The value of a model at one point is a complete 3-fold Segal space. -/
theorem isCompleteNFoldSegal_value :
    IsCompleteNFoldSegal ((ofGammaSpace T.category.space).obj (1 : ℕ)) :=
  T.isSymmetricMonoidalComplete.2 _

/-- The value of a model at no point has an object, being equivalent to a point. -/
theorem nonempty_object_zero : Nonempty (T.category.space.level 0).Object := by
  have h := HigherCat.IsWeakEquivalence.bijective_mapπ₀ ((isWeakEquivalence_iff _).1
    (T.category.symmetricMonoidal.segal 0 (op (zeroIndex 3))))
  obtain ⟨c, -⟩ := h.2 (SSet.π₀.mk ((Limits.Pi.lift fun b : Fin 0 ↦ b.elim0 :
    (Δ[0] : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  exact SSet.π₀.mk_surjective c |>.nonempty

/-- The category of vector spaces labels a unit object. -/
theorem isUnitObj_vect :
    TensorCat.IsUnitObj (ofGammaSpace T.category.space)
      (T.cells.obj (BrTensCat.vect k).toTensCat) := by
  obtain ⟨x⟩ := T.nonempty_object_zero
  refine ⟨T.isSymmetricMonoidalComplete.1, x,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal T.isCompleteNFoldSegal_value _ _).2 ?_⟩
  refine Eq.trans ?_ (T.unit x)
  exact congrArg (fun g ↦ SSet.π₀.mk (objMap (T.category.space.levels.map g) x))
    (Canon.SegalGamma.Hom.ext (funext fun i ↦ i.elim0))

/-- Regular bimodule categories, identity functors and identity transformations label
identities. -/
theorem labelsIdentities :
    TensPresentation.LabelsIdentities (W := (ofGammaSpace T.category.space).obj (1 : ℕ))
      T.cells.obj @T.cells.one @T.cells.two @T.cells.three :=
  ⟨fun C ↦ TensCells.isEquivalentObj_idHom T.isInjectivelyFibrant T.isCompleteNFoldSegal_value _
      (T.identity_obj C),
    fun M ↦ TensCells.isEquivalentObj_idHom₂ T.isInjectivelyFibrant T.isCompleteNFoldSegal_value M
      (T.identity_bimodule M),
    fun f ↦ TensCells.isEquivalentObj_idHom₃ T.isInjectivelyFibrant T.isCompleteNFoldSegal_value
      T.functorComposition f⟩

end BraidedDualizability.TensModel.TensorModel

end
