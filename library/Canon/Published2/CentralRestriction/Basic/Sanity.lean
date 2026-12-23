import Canon.Lemmas.Links2.CentralRestriction.Forget
import Canon.Published2.CentralRestriction.Basic

/-!
# Tests for the restriction of centered bimodule categories

* The underlying category is unchanged. The bimodule category structure is the twist, and the
  centered structure at `p` is preceded, or followed, by the isomorphism of central functors.
* The vector spaces, as a centered bimodule category over themselves, restricted along the forgetful
  functor of the representations of a monoid: a representation sends `V` to the tensor product of
  its underlying vector space with `V`. -/

namespace Published2.CentralRestriction.Tests

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C' C D' D : CentralAlg A B}

section Values

variable (H : CentralAlgFunctor C' C) (K : CentralAlgFunctor D' D) (M : CenteredBimod C D)

/-- The restriction of the left action has the underlying category of the given bimodule. -/
theorem nonempty_equivalence_restrictLeft :
    Nonempty ((restrictLeft H M).carrier ≌ M.carrier) :=
  ⟨(CategoryTheory.Equivalence.refl : M.carrier ≌ M.carrier)⟩

/-- The restriction of the right action has the underlying category of the given bimodule. -/
theorem nonempty_equivalence_restrictRight :
    Nonempty ((restrictRight K M).carrier ≌ M.carrier) :=
  ⟨(CategoryTheory.Equivalence.refl : M.carrier ≌ M.carrier)⟩

/-- The bimodule category structure of the restriction is the twist by the functor. -/
theorem toBimoduleStructure_restrictLeft :
    (restrictLeft H M).toBimodCatB.toBimoduleStructure =
      BimoduleTwist.twistLeft H.functor M.toBimodCatB.toBimoduleStructure :=
  rfl

/-- The bimodule category structure of the restriction is the twist by the functor. -/
theorem toBimoduleStructure_restrictRight :
    (restrictRight K M).toBimodCatB.toBimoduleStructure =
      BimoduleTwist.twistRight K.functor M.toBimodCatB.toBimoduleStructure :=
  rfl

/-- The centered structure of the restriction of the left action at `p` and `m`. -/
theorem centering_restrictLeft (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    ((restrictLeft H M).centering p m).hom = H.iso.hom.app p ⊵ₗ m ≫ (M.centering p m).hom :=
  rfl

/-- The centered structure of the restriction of the right action at `p` and `m`. -/
theorem centering_restrictRight (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    ((restrictRight K M).centering p m).hom = (M.centering p m).hom ≫ m ⊴ᵣ K.iso.inv.app p :=
  rfl

end Values

/-- The vector spaces as a centered bimodule category over the representations of a monoid `G` and
the vector spaces: a representation `x` sends `V` to `x ⊗ V`. -/
theorem actionObj_restrictLeft_forgetRep (k : Type u) [Field k] (G : Type) [Monoid G]
    (x : Action (ModuleCat.{u} k) G) (V : ModuleCat.{u} k) :
    (restrictLeft (forgetRep k G) (CenteredBimod.regular _)).toBimodCatB.leftAction.actionObj x V =
      (x.V ⊗ V : ModuleCat.{u} k) :=
  rfl

/-- The vector spaces as a centered bimodule category over the vector spaces and the representations
of a monoid `G`: a representation `x` sends `V` to `V ⊗ x`. -/
theorem actionObj_restrictRight_forgetRep (k : Type u) [Field k] (G : Type) [Monoid G]
    (x : Action (ModuleCat.{u} k) G) (V : ModuleCat.{u} k) :
    (restrictRight (forgetRep k G)
        (CenteredBimod.regular _)).toBimodCatB.rightAction.actionObj V x =
      (V ⊗ x.V : ModuleCat.{u} k) :=
  rfl

end Published2.CentralRestriction.Tests
