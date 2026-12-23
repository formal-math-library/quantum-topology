/-
Simplicial collapses and collapses of polyhedra.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation

/-!
# Collapses

An elementary simplicial collapse removes from a complex a simplex together with a free face of
it.  A polyhedron collapses onto a subpolyhedron when some triangulation of the pair does so in
finitely many elementary collapses.

## Main definitions

* `Geometry.SimplicialComplex.IsElementaryCollapse`: the elementary simplicial collapses.
* `Geometry.SimplicialComplex.PolyhedronCollapses`: collapses of polyhedra.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `L` is obtained from `K` by an elementary simplicial collapse: `K` has a simplex `σ` and a face
`τ` of `σ` of codimension one, `σ` and `τ` itself are the only simplices of `K` containing `τ`, and
`L` consists of the other simplices of `K`.

See more: cmmn-complexity-non-orientable p.3 -/
def IsElementaryCollapse (K L : SimplicialComplex ℝ E) : Prop :=
  ∃ σ τ : Finset E, σ ∈ K.faces ∧ τ ∈ K.faces ∧ τ ⊆ σ ∧ σ.card = τ.card + 1 ∧
    (∀ s ∈ K.faces, τ ⊆ s → s = τ ∨ s = σ) ∧ L.faces = K.faces \ {σ, τ}

/-- The polyhedron `P` collapses onto `Q`: `P` has a finite triangulation which passes, by
finitely many elementary simplicial collapses, to a subcomplex with polyhedron `Q`.

Convention: polyhedra are subsets of a real vector space and are triangulated there by geometric complexes; no collapse at all is allowed, so a compact polyhedron collapses onto itself.

See more: cmmn-complexity-non-orientable p.3 -/
def PolyhedronCollapses (P Q : Set E) : Prop :=
  ∃ S L : SimplicialComplex ℝ E, S.faces.Finite ∧ S.space = P ∧ L.space = Q ∧
    Relation.ReflTransGen IsElementaryCollapse S L

end Geometry.SimplicialComplex
