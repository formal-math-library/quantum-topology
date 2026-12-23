import Canon.Lemmas.Links2.DouglasReutter.Halves
import Canon.Published2.DouglasReutter.RelativeStateSum

/-!
# Invariance of the state sum under a bistellar move

A bistellar move of dimension four exchanges some facets of the 5-simplex for the others.  The state
sum does not change when the two parts, which have the same boundary, have the same state sum with
boundary.

## Main definitions

* `Published2.DouglasReutter.IsMoveInvariant`: this equality of state sums.
-/

namespace Published2.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open Geometry.SimplicialComplex
open _root_.DouglasReutter

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- The state sum is *invariant under the bistellar move* that exchanges the facets of the 5-simplex
`0 < 1 < ⋯ < 5` opposite to the vertices in `A`, the complex `I`, for the other facets, the complex
`J`: for every choice of representatives and all labels on the common boundary of `I` and `J`,

`Z_C(I) = Z_C(J)`,

where `I` has the orientation that the order of the vertices induces on the boundary of the
5-simplex and `J` has the opposite one.

That this holds for a spherical prefusion 2-category is a theorem of the source, in three cases, and
not part of this definition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.85
Convention: the two linear maps are compared on all vectors at the boundary tetrahedra; `A` is any set of vertices, the moves being those with one to five elements. -/
def IsMoveInvariant (A : Finset (Fin 6)) : Prop :=
  ∀ (ω : Representatives M (Fin 6))
    (Γ₀ : State M (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ))
    (x : ∀ κ, Γ₀.AssocSpace true κ) (y : ∀ κ, Γ₀.AssocSpace false κ),
    relativeStateSum h S ω
        ((stdSimplexBoundary.orientation 4).restrict (faces_onFinsupp_omittingFaces_subset A))
        (isBoundaryPair_omittingFaces A rfl) Γ₀ x y =
      relativeStateSum h S ω
        ((stdSimplexBoundary.orientation 4).restrict
          (faces_onFinsupp_omittingFaces_subset Aᶜ)).reverse
        (isBoundaryPair_omittingFaces Aᶜ (by rw [compl_compl, inf_comm])) Γ₀ x y

end Published2.DouglasReutter
