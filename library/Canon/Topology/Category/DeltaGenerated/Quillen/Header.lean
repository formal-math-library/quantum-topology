import Canon.Topology.Category.DeltaGenerated
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Recognizing the Quillen model structure on delta-generated spaces

Two sets of maps generate the model structure: `Igen`, the inclusions of the boundaries of cubes,
and `Jgen`, the inclusions of the bottom faces of cylinders over cubes. This file gives a name to
each hypothesis of the recognition argument and derives what follows formally from them, namely
the descriptions of the cofibrations and the trivial cofibrations, and the two factorizations.
Files importing this one supply the proofs of the hypotheses.
-/

universe u

open CategoryTheory MorphismProperty Limits
open HomotopicalAlgebra Topology unitInterval

namespace DeltaGeneratedQuillen

open DeltaGenerated
open DeltaGenerated.modelCategoryQuillen

/-- Membership in `serreFibrations` means that the underlying continuous map is a Serre
fibration. -/
theorem serreFibrations_iff {total base : DeltaGenerated.{u}} (proj : total ⟶ base) :
    serreFibrations proj ↔ IsSerreFibration proj.hom.hom :=
  ⟨fun fib => fib, fun fib => fib⟩

/-! ### Hypotheses of the recognition argument -/

/-- The Serre fibrations are exactly the morphisms with the right lifting property against
`Jgen`. -/
def H1_rlp_J : Prop :=
  Jgen.{u}.rlp = serreFibrations.{u}

/-- The morphisms with the right lifting property against `Igen` are exactly the weak homotopy
equivalences that are also Serre fibrations. -/
def H2_rlp_I : Prop :=
  MorphismProperty.rlp Igen.{u} = weakHomotopyEquivalences.{u} ⊓ serreFibrations.{u}

/-- For `Igen`, the small object argument can be carried out with the cardinal `ℵ₀`. -/
def H3_soa_I : Prop :=
  letI := Cardinal.fact_isRegular_aleph0.{u}; letI := Cardinal.orderBotAleph0OrdToType.{u}
  Igen.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u}

/-- For `Jgen`, the small object argument can be carried out with the cardinal `ℵ₀`. -/
def H3_soa_J : Prop :=
  letI := Cardinal.fact_isRegular_aleph0.{u}; letI := Cardinal.orderBotAleph0OrdToType.{u}
  Jgen.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u}

/-- Every morphism that lifts on the left against `Jgen.rlp` is a weak homotopy equivalence. -/
def H4_Jcof_weq : Prop :=
  MorphismProperty.llp (MorphismProperty.rlp Jgen.{u}) ≤ weakHomotopyEquivalences.{u}

/-- Weak homotopy equivalences satisfy the two-out-of-three property. -/
def H5_twoOfThree : Prop :=
  HasTwoOutOfThreeProperty weakHomotopyEquivalences.{u}

/-- A morphism is a trivial cofibration exactly when it lifts on the left against
`Jgen.rlp`. -/
def H6_tcof : Prop :=
  trivialCofibrations DeltaGenerated.{u} = MorphismProperty.llp (MorphismProperty.rlp Jgen.{u})

/-- The first hypothesis, `H1_rlp_J`, is true. -/
theorem h1 : H1_rlp_J.{u} := by
  change Jgen.{u}.rlp = serreFibrations.{u}
  ext total base proj
  exact jgen_rlp_iff proj

/-! ### Formal consequences -/

/-- The small object argument is available for `Igen`. -/
theorem hasSmallObjectArgument_I (hcard : H3_soa_I.{u}) :
    HasSmallObjectArgument.{u} Igen.{u} :=
  ⟨⟨Cardinal.aleph0.{u}, Cardinal.fact_isRegular_aleph0,
    Cardinal.orderBotAleph0OrdToType, hcard⟩⟩

/-- The small object argument is available for `Jgen`. -/
theorem hasSmallObjectArgument_J (hcard : H3_soa_J.{u}) :
    HasSmallObjectArgument.{u} Jgen.{u} :=
  ⟨⟨Cardinal.aleph0.{u}, Cardinal.fact_isRegular_aleph0,
    Cardinal.orderBotAleph0OrdToType, hcard⟩⟩

/-- A morphism is a cofibration exactly when it lifts on the left against `Igen.rlp`. -/
theorem cofibrations_eq_of_h2 (triv : H2_rlp_I.{u}) : cofibrations DeltaGenerated.{u} =
    Igen.{u}.rlp.llp :=
  calc cofibrations DeltaGenerated.{u}
    _ = (weakHomotopyEquivalences.{u} ⊓ serreFibrations.{u}).llp := cofibrations_eq
    _ = Igen.{u}.rlp.llp := by rw [triv]

/-- A morphism is a trivial fibration exactly when it lifts on the right against `Igen`. -/
theorem trivialFibrations_eq_of_h2 (triv : H2_rlp_I.{u}) :
    trivialFibrations DeltaGenerated.{u} = Igen.{u}.rlp :=
  calc trivialFibrations DeltaGenerated.{u}
    _ = weakHomotopyEquivalences.{u} ⊓ serreFibrations.{u} := inf_comm _ _
    _ = Igen.{u}.rlp := triv.symm

/-- The hypothesis `H6_tcof` follows from the others. A trivial cofibration is factored through a
morphism of `Jgen.rlp`, and the retract argument puts it in `Jgen.rlp.llp`. Conversely, `Jgen.rlp`
contains `Igen.rlp`, so whatever lifts against the former is a cofibration. -/
theorem h6_of_header (triv : H2_rlp_I.{u}) (hcard : H3_soa_J.{u})
    (weqJ : H4_Jcof_weq.{u}) (cancel : H5_twoOfThree.{u}) :
    H6_tcof.{u} := by
  have : HasSmallObjectArgument.{u} Jgen.{u} := hasSmallObjectArgument_J hcard
  have : HasTwoOutOfThreeProperty weakHomotopyEquivalences.{u} := cancel
  have fewer : Igen.{u}.rlp ≤ Jgen.{u}.rlp := by
    rw [triv, h1]
    exact inf_le_right
  change trivialCofibrations DeltaGenerated.{u} = Jgen.{u}.rlp.llp
  refine le_antisymm ?_ ?_
  · intro A B g hg
    obtain ⟨cofib, equiv⟩ := hg
    rw [cofibrations_eq_of_h2 triv] at cofib
    let fact := factorizationData Jgen.{u}.rlp.llp Jgen.{u}.rlp g
    have whole : weakHomotopyEquivalences.{u} (fact.i ≫ fact.p) := by
      rw [fact.fac]
      exact equiv
    have second : weakHomotopyEquivalences.{u} fact.p :=
      weakHomotopyEquivalences.of_precomp fact.i fact.p (weqJ _ fact.hi) whole
    have lifts : Igen.{u}.rlp fact.p := by
      rw [triv]
      exact ⟨second, (jgen_rlp_iff fact.p).mp fact.hp⟩
    have : HasLiftingProperty g fact.p := cofib _ lifts
    exact of_retract (RetractArrow.ofLeftLiftingProperty fact.fac) fact.hi
  · intro A B g hg
    refine ⟨?_, weqJ _ hg⟩
    rw [cofibrations_eq_of_h2 triv]
    exact antitone_llp fewer _ hg

/-- Every morphism factors functorially as a cofibration followed by a trivial fibration. -/
theorem hasFunctorialFactorization_I (hcard : H3_soa_I.{u}) :
    HasFunctorialFactorization Igen.{u}.rlp.llp Igen.{u}.rlp :=
  have : HasSmallObjectArgument.{u} Igen.{u} := hasSmallObjectArgument_I hcard
  inferInstance

/-- Every morphism factors functorially as a trivial cofibration followed by a Serre
fibration. -/
theorem hasFunctorialFactorization_J (hcard : H3_soa_J.{u}) :
    HasFunctorialFactorization Jgen.{u}.rlp.llp Jgen.{u}.rlp :=
  have : HasSmallObjectArgument.{u} Jgen.{u} := hasSmallObjectArgument_J hcard
  inferInstance

end DeltaGeneratedQuillen
