/-
Tracing the points of a Ricci flow with surgery back in time.
-/
import Canon.Published5.RicciSurgery.SurgeryFlow

/-!
# Points that survive the surgeries

* `Published5.RicciSurgery.SurgeryFlow.Point F`: the points of all manifolds of the Ricci flow with
  surgery `F`.
* `Published5.RicciSurgery.SurgeryFlow.IsAncestor F p q`: the surgeries carry the point `p` over to
  the point `q`.
-/

universe u

namespace Published5.RicciSurgery.SurgeryFlow

variable (F : SurgeryFlow.{u})

/-- The points of the manifolds of a Ricci flow with surgery. -/
abbrev Point : Type u := Σ i, F.carrier i

/-- The point `p` of one of the manifolds of a Ricci flow with surgery survives the next surgeries
and is carried over to the point `q` of a later manifold. Each point is an ancestor of itself.

See more: Kleiner, Lott (2008), Notes on Perelman's papers, 68 -/
inductive IsAncestor : F.Point → F.Point → Prop
  /-- A point that meets no surgery stays where it is. -/
  | refl (p : F.Point) : IsAncestor p p
  /-- A surgery carries the points over that are kept. -/
  | next {p : F.Point} {i : Fin F.card} {x : F.kept i} :
      IsAncestor p ⟨i.castSucc, x⟩ → IsAncestor p ⟨i.succ, F.next i x⟩

end Published5.RicciSurgery.SurgeryFlow
