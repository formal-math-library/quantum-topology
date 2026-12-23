/-
Natural transformations of centered bimodule functors.
-/
import Canon.PrTensor.Centered

/-!
# Natural transformations of centered bimodule functors

For two morphisms `F`, `G : M ⟶ N` of centered bimodule categories between central algebras `C`
and `D`, a natural transformation of centered bimodule functors from `F` to `G` is a natural
transformation of the underlying functors that is a morphism of module functors for the left
actions of `C` and for the right actions of `D`.  The centered structures of `M` and `N` enter
no condition.  These are the 4-morphisms of the Morita theory of braided tensor categories.

## Main definitions

* `PrTensor.CenteredBimod.NatTrans F G`: the natural transformations of centered bimodule
  functors from `F` to `G`.
-/

namespace PrTensor

open CategoryTheory

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredBimod

/-- A natural transformation of centered bimodule functors from `F` to `G`, for two morphisms
`F`, `G : M ⟶ N` of centered bimodule categories between the central algebras `C` and `D`: a
natural transformation `ν : F ⇒ G` of the underlying functors that is a morphism of module
functors for the left actions of `C` and for the right actions of `D`, that is, a bimodule
transformation.  No condition involves the centered structures of `M` and `N`.

See more: brochier-jordan-snyder-dualizability p.43 -/
structure NatTrans {M N : CenteredBimod C D} (F G : Hom M N) where
  /-- The underlying natural transformation. -/
  app : F.toHom.toBimoduleFunctor.toFunctor ⟶ G.toHom.toBimoduleFunctor.toFunctor
  /-- The transformation commutes with the lineators of the left and of the right action. -/
  isBimoduleTransformation : TensorCat.IsBimoduleTransformation C.carrier D.carrier app

end CenteredBimod

end PrTensor
