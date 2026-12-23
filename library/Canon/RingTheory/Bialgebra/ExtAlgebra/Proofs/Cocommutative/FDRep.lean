/-
The Etingof–Ostrik conjecture for the representations of a finite group.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.TensorCategory.Model
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.TensorCategory.Transfer
import Canon.Lemmas.TensorCat.TrivialRep
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.Cocommutative

/-!
# The Etingof–Ostrik conjecture for representations of finite groups

Over any field, both conclusions of the Etingof–Ostrik conjecture hold for the category of
finite-dimensional representations of a finite group.

* `GarsideBaxter.FiniteGeneration.finiteType_unitExtAlgebra_fdRep`.
* `GarsideBaxter.FiniteGeneration.exists_generators_over_unitExtAlgebra_fdRep`.
-/

noncomputable section

universe u

open CategoryTheory Abelian MonoidalCategory

namespace GarsideBaxter.FiniteGeneration

variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- `Ext^•(1, 1)` in the representations of a finite group is finitely generated. -/
theorem finiteType_unitExtAlgebra_fdRep :
    letI : HasExt.{u + 1} (FDRep k G) := HasExt.standard _
    Algebra.FiniteType k (ExtAlgebra (𝟙_ (FDRep k G))) :=
  letI : HasExt.{u + 1} (FDRep k G) := HasExt.standard _
  have : EnoughProjectives (FDRep k G) := TensorCat.RegularRep.enoughProjectives k G
  (hasFiniteCohomology_monoidAlgebra k G).finiteType_unitExtAlgebra (F := fdRepModule k G)
    fdRepModuleUnitIso

/-- `Ext^•(X, X)` is finite over `Ext^•(1, 1)` in the representations of a finite group. -/
theorem exists_generators_over_unitExtAlgebra_fdRep (X : FDRep k G) :
    letI : HasExt.{u + 1} (FDRep k G) := HasExt.standard _
    ∃ (m : ℕ) (g : Fin m → ExtAlgebra X), ∀ x : ExtAlgebra X,
      ∃ a : Fin m → ExtAlgebra (𝟙_ (FDRep k G)),
        x = ∑ i, TensorCat.unitExtAction k X (a i) * g i :=
  letI : HasExt.{u + 1} (FDRep k G) := HasExt.standard _
  have : EnoughProjectives (FDRep k G) := TensorCat.RegularRep.enoughProjectives k G
  (hasFiniteCohomology_monoidAlgebra k G).exists_generators_over_unitExtAlgebra
    (F := fdRepModule k G) fdRepModuleUnitIso X (fdRepModuleTensorIso X)

end GarsideBaxter.FiniteGeneration

end
