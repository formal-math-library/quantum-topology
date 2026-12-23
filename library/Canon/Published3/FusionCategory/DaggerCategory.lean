import Canon.Lemmas.FusionMat.Dagger
import Canon.Published3.FusionCategory.MatrixCategory

/-!
# Adjoints in the fusion category of complex F-symbols

* `Published3.FSymbolSystem.daggerCategory`: the adjoints of the morphisms of the fusion category of
  a system of complex F-symbols.
-/

universe u

namespace Published3

open CategoryTheory

/-- The **adjoints** of the morphisms of the fusion category of a system `T` of complex F-symbols.
An object is a direct sum of simple objects `[a]`, so for each label `a` it has a Hilbert space
whose orthonormal basis is the set of its summands `[a]`, and a morphism is a linear map of these
Hilbert spaces for each label. Its adjoint consists of the adjoint linear maps, that is, its matrix
is the conjugate transpose. If the F-symbols are unitary, these adjoints make the category a unitary
fusion category.

See more: kitaev-anyons p.96
See more: kitaev-anyons p.99
Convention: the category is written in coordinates: an object is a finite family of labels, for the direct sum of the simple objects with these labels, and a morphism is a matrix of scalars. -/
@[instance_reducible]
noncomputable def FSymbolSystem.daggerCategory {S : Type u} [Fintype S] [DecidableEq S]
    (T : FSymbolSystem ℂ S) : TensorCat.DaggerCategory T.MatrixCat where
  dagger :=
    { toFun := fun f => ⟨f.1.conjTranspose, FusionMat.conjTranspose_mem f.2⟩
      map_add' := fun f g => Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
      map_smul' := fun c f => Subtype.ext (Matrix.conjTranspose_smul c f.1) }
  dagger_comp := FusionMat.adjoint_comp
  dagger_dagger := FusionMat.adjoint_adjoint

end Published3
