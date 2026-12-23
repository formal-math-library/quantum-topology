import Canon.Topology.Category.DeltaGenerated.Quillen.H3
import Canon.Topology.Category.DeltaGenerated.Quillen.H4
import Canon.Topology.Category.DeltaGenerated.Quillen.TwoOfThree
import Canon.Topology.Category.DeltaGenerated.Quillen.CompressionW


universe u

namespace DeltaGenerated.modelCategoryQuillen

open CategoryTheory HomotopicalAlgebra MorphismProperty DeltaGeneratedQuillen

noncomputable scoped instance instModelCategory : ModelCategory DeltaGenerated.{u} := by
  haveI : HasSmallObjectArgument.{u} Igen.{u} := hasSmallObjectArgument_Igen
  haveI : HasSmallObjectArgument.{u} Jgen.{u} := hasSmallObjectArgument_Jgen
  haveI : (weakEquivalences DeltaGenerated.{u}).HasTwoOutOfThreeProperty := h5
  haveI : IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations DeltaGenerated.{u})
      (trivialFibrations DeltaGenerated.{u}) := by
    rw [cofibrations_eq_of_h2 h2, trivialFibrations_eq_of_h2 h2]
    exact { rlp := rlp_llp_rlp _, llp := rfl }
  haveI : IsWeakFactorizationSystem (trivialCofibrations DeltaGenerated.{u})
      (fibrations DeltaGenerated.{u}) := by
    rw [h6_of_header h2 h3_soa_J h4 h5, fibrations_eq, ← h1]
    exact { rlp := rlp_llp_rlp _, llp := rfl }
  exact ModelCategory.mk' DeltaGenerated.{u}

end DeltaGenerated.modelCategoryQuillen
