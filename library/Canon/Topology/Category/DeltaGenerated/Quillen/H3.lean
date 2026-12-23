import Canon.Topology.Category.DeltaGenerated.Quillen.Header
import Canon.Topology.Category.DeltaGenerated.Quillen.Small

universe u

namespace DeltaGeneratedQuillen

open CategoryTheory MorphismProperty

/-- H3a holds: `ℵ₀` is a cardinal for the small object argument for `I`. -/
theorem h3_soa_I : H3_soa_I.{u} := isCardinalForSmallObjectArgument_Igen

/-- H3b holds: `ℵ₀` is a cardinal for the small object argument for `J`. -/
theorem h3_soa_J : H3_soa_J.{u} := isCardinalForSmallObjectArgument_Jgen

/-- The small object argument applies to `I`. -/
theorem hasSmallObjectArgument_Igen : HasSmallObjectArgument.{u} Igen.{u} :=
  hasSmallObjectArgument_I h3_soa_I

/-- The small object argument applies to `J`. -/
theorem hasSmallObjectArgument_Jgen : HasSmallObjectArgument.{u} Jgen.{u} :=
  hasSmallObjectArgument_J h3_soa_J

/-- Every morphism factors functorially as a map in `Igen.rlp.llp` followed by a map in
`Igen.rlp`: a map with the left lifting property against all maps having the right lifting
property against `I`, followed by a map with the right lifting property against `I`. -/
theorem hasFunctorialFactorization_Igen :
    HasFunctorialFactorization Igen.{u}.rlp.llp Igen.{u}.rlp :=
  hasFunctorialFactorization_I h3_soa_I

/-- Every morphism factors functorially as a `J`-cofibration followed by a Serre fibration. -/
theorem hasFunctorialFactorization_Jgen :
    HasFunctorialFactorization Jgen.{u}.rlp.llp Jgen.{u}.rlp :=
  hasFunctorialFactorization_J h3_soa_J

end DeltaGeneratedQuillen
