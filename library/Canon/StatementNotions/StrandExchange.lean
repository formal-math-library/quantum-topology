/-
The cobordism behind the exchange of two parallels of opposite directions.
-/
import Canon.Lasagna.Cable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The exchange of two parallels of opposite directions

The `gl₂` homology of a cable of a framed link carries an action of the permutations of all
parallels of a component.  Parallels of one direction are exchanged by braids.  For two parallels of
opposite directions a braid would turn the directions round; their exchange is `s = id - ⌣ ∘ ⌢`,
where `⌣ ∘ ⌢` is the cobordism of the cable to itself in which an annulus caps the two parallels off
and another one bears them anew.  This file defines that cobordism.

## Main definitions

* `StatementNotions.IsCapCup T i E`: `E` is the cobordism `⌣ ∘ ⌢` of the last two parallels of
  opposite directions of the `i`-th component.
-/

open scoped Manifold
open Lasagna Metric

noncomputable section

namespace StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The radius of the annulus that caps a pair of parallels off: it is `1/2` at the two parallels
and `5/8` in the middle, below the radii of the annulus that bears them anew. -/
def cappedRadius (s : ℝ) : ℝ := 1 / 2 + Real.sin (Real.pi * s) / 8

/-- The arc in the disc from one new parallel of the `i`-th component to the other.  It stands still
near its ends, so that an annulus over it meets the spheres at right angles. -/
def pairArc (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (s : ℝ) : ℂ :=
  bornArc k i (Real.smoothTransition (3 * s - 1))

/-- The annulus over the arc between the new parallels of the `i`-th component, at the radii `r`. -/
def pairAnnulus (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (r : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    x = r s • (T i (t, pairArc k i s) : EuclideanSpace ℝ (Fin 4))}

/-- The field of this annulus: the scaled images of the vector `I` of the disc. -/
def pairAnnulusField (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (r : ℝ → ℝ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {x | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    x = radialField (r s) (T.parallelField (pairArc k i s) Complex.I i t)}

/-- The diagram `E` is the cobordism **`⌣ ∘ ⌢`** of the cable `L(k⁺ + eᵢ, k⁻ + eᵢ)` to itself: an
annulus caps off the last two parallels of opposite directions of the `i`-th component, another
annulus bears them anew, and the other parallels stay.  On the `gl₂` homology of the cable the two
parallels are exchanged by `id - ⌣ ∘ ⌢`.

See more: sullivan-zhang-kirby-belts-categorified p.26
See more: sullivan-zhang-kirby-belts-categorified p.27
Convention: the page's belts `k`, `k + 1` are here the last parallels of either direction; the cobordism is drawn in the shell `1/2 ≤ ρ ≤ 1`, inner sphere first, both annuli over one arc in the upper half disc, off the other parallels, and is framed by the constant field of the disc. -/
def IsCapCup (T : Knot.Tube L) {k : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
    (E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))) : Prop :=
  IsHalfBall (E.ball ()) ∧
    E.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
      (pairAnnulus T k i cappedRadius ∪ pairAnnulus T k i bornRadius) ∧
    E.surface.normal = strandCylinderField T (fun (a : Strand k) _ => a.point) ∪
      (pairAnnulusField T k i cappedRadius ∪ pairAnnulusField T k i bornRadius)

end StatementNotions

end
