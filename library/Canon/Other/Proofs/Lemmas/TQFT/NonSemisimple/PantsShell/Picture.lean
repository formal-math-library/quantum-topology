import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsPlanarReading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Net

/-!
# Pants of opposite degrees with their cap, seen in the shell

The composite of pants of degrees `l`, `-l` and a ball backwards lies in the shell between the
radii `2 - √3` and `2 + √3` with radial collars; its graph is the net with the arc outside.

## Main definitions

* `Canon.PantsShell.IsShellPicture`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (slot slots label colour leftCentre rightCentre)
open DecoratedSurface (gradingSphere)
open Canon.Manifold

/-- The shell between the images of the two small spheres. -/
def shellRegion : Set (EuclideanSpace ℝ (Fin 3)) := {y | ‖y‖ ∈ Icc (2 - √3) (2 + √3)}

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- `R` lies planar in the shell by `ι`, its two spheres where the changed coordinates put the two
small spheres, with radial collars, and its graph is the net with the arc outside, each arc with
its colour and direction. -/
structure IsShellPicture
    (R : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (DecoratedSurface.empty r))
    (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)) : Prop where
  isPlanarIn : R.IsPlanarIn shellRegion ι
  hasAdaptedInCollar : R.HasAdaptedInCollar
  inFace_left : ∀ x, ι (R.bordism.inFace (Sum.inl x)) = toShell (leftCentre + Subtype.val x)
  inFace_right : ∀ x, ι (R.bordism.inFace (Sum.inr x)) = toShell (rightCentre + Subtype.val x)
  inCollar_left : ∀ x, ∀ᶠ p in nhds (x, 0), ι (R.bordism.inCollar (Sum.inl p.1, p.2)) =
    RadialCollar.radius (1 / 4) 1 (halfLineCoord p.2) •
      toShell (leftCentre + Subtype.val p.1)
  inCollar_right : ∀ x, ∀ᶠ p in nhds (x, 0), ι (R.bordism.inCollar (Sum.inr p.1, p.2)) =
    RadialCollar.radius (-1 / 4) 1 (halfLineCoord p.2) •
      toShell (rightCentre + Subtype.val p.1)
  image_eq : ι '' R.graph.image = slicePoint '' (shellSquare '' Icc 0 1 ∪
    (⋃ i, shellArc (slot l (-l) i) '' Icc 0 1) ∪ shellCap '' Icc 0 1)
  coupons_eq : R.graph.couponsAlong ι =
    {(label l (-l) r, fun p ↦ slicePoint (shellSquare p.1))}
  strands : ∀ q ∈ R.graph.strandsAlong (𝓡 3) ι univ,
    (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (shellArc (slot l (-l) i) t) ∧
      q.1 = colour l (-l) r (slot l (-l) i) ∧
      slicePoint (deriv (shellArc (slot l (-l) i)) t) ∈ q.2.2) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (shellCap t) ∧
      q.1 = colour l (-l) r 0 ∧ slicePoint (deriv shellCap t) ∈ q.2.2

end Canon.PantsShell

end
