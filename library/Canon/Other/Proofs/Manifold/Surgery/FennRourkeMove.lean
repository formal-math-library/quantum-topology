import Canon.Other.Proofs.Manifold.Surgery.FullTwist
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# Fenn–Rourke moves

Surgery on an unknot with framing `±1` gives back the three-sphere, with the other components
of the link given a full twist of the opposite handedness where they pass through the disc
bounded by the unknot. The move is defined by this operation on framed links.
-/

noncomputable section

namespace Canon

namespace SpatialFramedLink

/-- In standard position: the horizontal unit circle with framing `ε = ±1` is deleted and
everything else is given `-ε` full twists in the cylinder over the disc that it bounds. -/
def IsUnitCircleSurgery (A B : SpatialFramedLink) : Prop :=
  ∃ (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧
    Set.range (A.curve (e none)) = horizontalUnitCircle ∧
    A.framingNumber (e none) = ε ∧
    ∀ k t, A.curve (e (some k)) t ∉ twistWall ∧
      B.curve k t = fullTwist (-ε) (A.curve (e (some k)) t) ∧
      B.framing k t =
        fderiv ℝ (fullTwist (-ε)) (A.curve (e (some k)) t) (A.framing (e (some k)) t)

/-- Surgery on an unknotted component of framing `±1`, which leads from a link in the sphere to
one with a component fewer.

-/
def IsUnknotSurgery (L L' : SpatialFramedLink) : Prop :=
  ∃ A B : SpatialFramedLink, L.IsIsotopicUnoriented A ∧ IsUnitCircleSurgery A B ∧
    B.IsIsotopicUnoriented L'

/-- A Fenn–Rourke move: surgery on an unknotted component of framing `±1` or the inverse
operation, which inserts such a component.
-/
def IsFennRourkeMove (L L' : SpatialFramedLink) : Prop :=
  L.IsUnknotSurgery L' ∨ L'.IsUnknotSurgery L

/-- Fenn–Rourke equivalence: a finite chain of Fenn–Rourke moves and isotopies of framed links
joins the two links.
-/
def IsFennRourkeEquivalent (L L' : SpatialFramedLink) : Prop :=
  Relation.EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ A.IsFennRourkeMove B) L L'

end SpatialFramedLink
end Canon
