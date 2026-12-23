import Canon.Lemmas.Links2.LocalSystem.Cover
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of morphisms to a local system

Let `L` be a local system with values in a category `C`, given by compatible isomorphisms on a
directed open cover of a space `X`. For an object `c` of `C` the morphisms from `c` to the stalks of
`L` are the stalks of a locally constant sheaf of sets `Hom(c, L)`.

## Main definitions

* `Published2.LocalSystem.homSheaf`: the sheaf of sets `Hom(c, L)`.
-/

open CategoryTheory TopologicalSpace Opposite Published2.LocalSystem.Cover

universe u v w

noncomputable section

namespace Published2.LocalSystem

variable {J : Type w} [Category* J] {X : TopCat.{v}} {C : Type u} [Category.{v} C]
  (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)]

/-- The sheaf of sets `Hom(c, L)` for an object `c` of `C` and a local system `L` on a directed open
cover of `X`. A section over an open set `V` is a family of morphisms from `c` to the stalks of `L`
at the points of `V` which, near each point, comes from one morphism from `c` to the value of `L`
on a member of the cover.

See more: standard textbooks -/
def homSheaf (c : C) : TopCat.Sheaf (Type v) X :=
  TopCat.subsheafToTypes <| TopCat.PrelocalPredicate.sheafify
    (T := fun x : X => c ⟶ stalk U L x)
    { pred := fun {V} s => ∃ (j : J) (f : c ⟶ L.obj (op j)) (h : V ≤ U.obj j),
        ∀ x : V, s x = f ≫ toStalk U L j x (h x.2)
      res := by
        rintro V W i s ⟨j, f, h, hs⟩
        exact ⟨j, f, i.le.trans h, fun x => hs (i x)⟩ }

end Published2.LocalSystem
