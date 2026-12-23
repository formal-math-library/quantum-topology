import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# Adjoints in the pointed category of a group

* `Published3.vecGDagger ω`: the adjoints of the morphisms of `Vec_G^ω` over the complex numbers.
-/

universe v

namespace Published3

open TensorCat

/-- The **standard unitary structure** of the category `Vec_G^ω` over the complex numbers. An object
is a finite direct sum of the simple objects `δ_g`, and its summands `δ_g` are an orthonormal basis
of a Hilbert space, for each `g`. A morphism consists of linear maps of these spaces, and its
adjoint of the adjoint maps, so it has the conjugate transpose as its matrix. For an abelian group
and an abelian 3-cocycle `(ω, c)` with values of absolute value `1` this makes `Vec_G^ω`, with the
braiding `c`, a unitary braided fusion category.

See more: kitaev-anyons p.96
Convention: the objects are given by orthonormal bases. -/
@[instance_reducible]
noncomputable def vecGDagger {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ) :
    TensorCat.DaggerCategory (VecG ℂ ω) :=
  VecG.instDaggerCategory

end Published3
