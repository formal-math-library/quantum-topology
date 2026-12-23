/-
The symmetrised multiplicity modules of a labelled tetrahedron.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJVertices

/-!
# Symmetrised multiplicity modules

Identifying the multiplicity modules of the linear orders of the three ends at a vertex along the
cyclic isomorphisms gives one module that depends on the cyclic order alone.

## Main definitions

* `CategoryTheory.PivotalCategoryB.TetrahedralLabelling.symmetrizedMultiplicitySpace`: the
  symmetrised multiplicity module of a vertex.
-/

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

open MonoidalCategory StringDiagram

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]

/-- The symmetrised multiplicity module `H(f)`, `f` being the labelling of the three ends at the
vertex `a` of a labelled tetrahedron: the submodule of the families with one vector in the
multiplicity module of each of the three linear orders of the ends at `a` that are compatible with
their cyclic order, corresponding under the cyclic isomorphisms. A family is determined by any one
of its vectors.

See more: gpt-modified-6j-symbols p.5
See more: gpt-modified-6j-symbols p.6
Convention: the three identified modules are replaced by their common limit, the compatible families; a linear order is named by an even permutation `τ` with `τ 0 = a`, whose first end goes to `τ 1`. -/
noncomputable def symmetrizedMultiplicitySpace (k : Type w) [CommRing k] [Linear k C]
    [MonoidalLinear k C] (L : TetrahedralLabelling C) (a : Fin 4) :
    Submodule k (∀ τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = a}, L.multiplicitySpace τ.1) :=
  ⨅ τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = a},
    LinearMap.eqLocus (LinearMap.proj ⟨τ.1 * turn, (turn_mul_apply_zero τ.1).trans τ.2⟩)
      ((L.cyclicLinearMap τ.1).comp (LinearMap.proj τ))

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling
