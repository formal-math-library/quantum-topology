import Canon.PrTensor.Presentation.Proofs.Model.CellBasic
import Canon.PrTensor.Presentation.Proofs.Model.HomStrings
import Canon.PrTensor.Presentation.Proofs.Model.StringEdge

/-!
# Cocontinuous bimodule functors as strings of length one

A cocontinuous bimodule functor gives the string of length one of its morphism of collages, a
bimodule transformation the string of its icon, whose diagonal components are identities; this is
functorial, and the string begins and ends at the edges of the two bimodule categories on the nose.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatBimodule.moritaFunctor`: the strings of bimodule
  functors.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon LevelCondition

variable {k : Type u} [Field k]

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k} (M N : Canon.TensorCatBimodule S T)

/-- The icon of a bimodule transformation has invertible diagonal components: they are
identities. -/
theorem isIsoDiag_collageMap {F G : BimHom k S.carrier T.carrier M.carrier N.carrier}
    (η : F ⟶ G) :
    LevelHom.IsIsoDiag (LevelHom.ofCollageHomFunctor.map ((collageMap M N).map η)) :=
  moritaCondition.isIsoDiag_of_component (L := moritaLevel M) (L' := moritaLevel N) _ fun i X ↦ by
    fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))

/-- The strings of bimodule functors and the morphisms of strings of their transformations. -/
def moritaFunctor :
    BimHom k S.carrier T.carrier M.carrier N.carrier ⥤ (moritaStrings k).cat 1 1 1 where
  obj F := homString (moritaLevel M) (moritaLevel N)
    (LevelHom.ofCollageHom ((collageMap M N).obj F))
  map η := homStringMap (L := moritaLevel M) (L' := moritaLevel N)
    (LevelHom.ofCollageHomFunctor.map ((collageMap M N).map η)) (isIsoDiag_collageMap M N η)
  map_id F := by
    refine Eq.trans ?_ (homStringMap_id (L := moritaLevel M) (L' := moritaLevel N) _)
    congr 1
    exact (congrArg LevelHom.ofCollageHomFunctor.map ((collageMap M N).map_id F)).trans
      (LevelHom.ofCollageHomFunctor.map_id _)
  map_comp {F G H} η θ := by
    refine Eq.trans ?_ (homStringMap_comp (L := moritaLevel M) (L' := moritaLevel N) _ _
      (isIsoDiag_collageMap M N η) (isIsoDiag_collageMap M N θ))
    congr 1
    exact (congrArg LevelHom.ofCollageHomFunctor.map ((collageMap M N).map_comp η θ)).trans
      (LevelHom.ofCollageHomFunctor.map_comp _ _)

/-- The string of a bimodule functor begins at the edge of its source. -/
theorem moritaFunctor_source (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj ((moritaFunctor M N).obj F) =
      moritaEdge M :=
  homString_source _

/-- The string of a bimodule functor ends at the edge of its target. -/
theorem moritaFunctor_target (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj ((moritaFunctor M N).obj F) =
      moritaEdge N :=
  homString_target _

end TensorCatBimodule

end BraidedDualizability.TensModel

end
