import Canon.Surface.IdealTriangulation.Moves
import Mathlib.Logic.Relation

/-!
# Chains of moves between ideal triangulations

Two ideal triangulations of one surface are compared by joining them through finitely many moves:
diagonal exchanges, and isotopies combined with a new numbering of the edges.  Often all the
triangulations on the way have to lie in a given class, for example in the class of those that a
given curve meets in a simple way.

A triangulation also comes with a numbering of its faces and, in each face, with a numbering of
the three sides that follows their cyclic order.  The finer relations of this file keep track of
these.

## Main definitions

* `Published3.IdealTriangulation.IsMoveChain P T T'`: finitely many moves lead from `T` to `T'`
  through the class `P`.
* `Published3.IdealTriangulation.IsFaceIsotopic T T' σ τ`: the triangulations agree up to isotopy,
  the edges being renumbered by `σ`, the faces by `τ` and the sides of each face cyclically.
* `Published3.IdealTriangulation.IsFaceMoveChain P T T'`: the chains of moves in which the
  isotopies are of this finer kind.
-/

namespace Published3

namespace IdealTriangulation

variable {S F F' E E' : Type*} [TopologicalSpace S]

/-- Two ideal triangulations `T` and `T'` of a surface are *isotopic with their faces*, the edge
`e` of `T` corresponding to the edge `σ e` of `T'` and the face `f` of `T` to the face `τ f` of
`T'`: some homeomorphism of the surface that is isotopic to the identity carries each edge and
each face of `T` onto the corresponding one of `T'`, and the numberings of the three sides of
corresponding faces differ by a cyclic shift, the side `k` of `f` being the side `k + r` of `τ f`
for some `r`.

See more: hiatt-quantum-traces p.3
See more: bonahon-wong-quantum-traces p.6
Convention: the source numbers the edges, the faces and the sides of a face in their cyclic order; here the same triangulation with other numberings of this kind counts as isotopic, the new numbers of edges and faces being data; sides are compared by the edges on which they lie. -/
def IsFaceIsotopic (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E')
    (σ : E ≃ E') (τ : F ≃ F') : Prop :=
  ∃ h : S ≃ₜ S, Homeomorph.IsotopicB (Homeomorph.refl S) h ∧
    (∀ e, h '' T.edgeSet e = T'.edgeSet (σ e)) ∧ (∀ f, h '' T.faceSet f = T'.faceSet (τ f)) ∧
    ∀ f, ∃ r, ∀ k, T'.side (τ f) (k + r) = σ (T.side f k)

variable [DecidableEq F]

/-- The ideal triangulation `T'` is a diagonal exchange of `T` at some edge. -/
def IsExchange (T T' : Surface.IdealTriangulation S F E) : Prop :=
  ∃ f₁ k₁ f₂ k₂, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂

/-- The ideal triangulations `T` and `T'` of a surface are joined by a *chain of moves* in the
class `P`: there is a finite sequence of ideal triangulations from `T` to `T'`, all of them in
`P`, in which each one arises from the one before by a diagonal exchange, or is isotopic to it up
to a permutation of the numbers of the edges.  The sequence may consist of `T` alone.

See more: hiatt-quantum-traces p.13
See more: hiatt-quantum-traces p.15
Convention: triangulations are subsets of the surface, not isotopy classes, so an isotopy, with any renumbering of the edges, is a move of its own, on p.15 too, where the source names exchanges alone; `P` consists of all ideal triangulations on p.13 and of the α-simple ones on p.15. -/
def IsMoveChain (P : Set (Surface.IdealTriangulation S F E))
    (T T' : Surface.IdealTriangulation S F E) : Prop :=
  T ∈ P ∧ Relation.ReflTransGen
    (fun T₁ T₂ => T₂ ∈ P ∧ (IsExchange T₁ T₂ ∨ ∃ σ, T₁.IsIsotopic T₂ σ)) T T'

/-- The ideal triangulations `T` and `T'` of a surface are joined by a *chain of moves with faces*
in the class `P`: there is a finite sequence of ideal triangulations from `T` to `T'`, all of them
in `P`, in which each one arises from the one before by a diagonal exchange, or is isotopic to it
with its faces (`Published3.IdealTriangulation.IsFaceIsotopic`) for some permutations of the
numbers of the edges and of the faces.  The sequence may consist of `T` alone.

See more: hiatt-quantum-traces p.13
See more: hiatt-quantum-traces p.15
Convention: as for `Published3.IdealTriangulation.IsMoveChain`, renumberings being allowed for p.15 too, with the cyclic order of the sides of each face kept along each isotopy. -/
def IsFaceMoveChain (P : Set (Surface.IdealTriangulation S F E))
    (T T' : Surface.IdealTriangulation S F E) : Prop :=
  T ∈ P ∧ Relation.ReflTransGen
    (fun T₁ T₂ => T₂ ∈ P ∧ (IsExchange T₁ T₂ ∨ ∃ σ τ, IsFaceIsotopic T₁ T₂ σ τ)) T T'

end IdealTriangulation

end Published3
