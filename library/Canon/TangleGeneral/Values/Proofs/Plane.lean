import Canon.CobordismGeneral.Values.Proofs.Targets.FixFirst
import Canon.HigherCat.Adjoints
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Planes of a target

Caps and cancelling pairs are read in two adjacent directions, the earlier ones fixed at `⦋1⦌`.
A plane is a diagram in two directions which is a Segal space, constant behind a zero, complete in
the second direction only: the first direction may be a delooping direction, in which a monoidal
target is not complete.

## Main definitions

* `TangleGeneral.Values.IsPlane Y`: the planes.
* `TangleGeneral.Values.planeIndex j`: the last two of `j + 2` directions, the others at `⦋1⦌`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- A plane: an injectively fibrant Segal space in two directions, constant behind a zero and
complete in the second direction. -/
structure IsPlane (Y : Local.Diagram 2) : Prop where
  /-- The diagram is injectively fibrant. -/
  fibrant : Canon.IsInjectivelyFibrant Y
  /-- It is a Segal space in both directions, constant behind a zero. -/
  segal : IsNFoldSegal Y
  /-- It is complete in the second direction. -/
  complete : SatisfiesCSS Y 1

/-- The last two of `j + 2` directions, the others fixed at `⦋1⦌`. -/
def planeIndex : (j : ℕ) → (Fin 2 → SimplexCategory) ⥤ (Fin (j + 2) → SimplexCategory)
  | 0 => 𝟭 _
  | j + 1 => planeIndex j ⋙ CobordismGeneral.Values.consIndex ⦋1⦌ (j + 2)

/-- A target read in its last two directions. -/
abbrev plane (j : ℕ) (C : Local.Diagram (j + 2)) : Local.Diagram 2 :=
  (planeIndex j).op ⋙ C

end TangleGeneral.Values
