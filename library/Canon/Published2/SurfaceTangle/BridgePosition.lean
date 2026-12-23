/-
Vertically framed tangles of a surface, and their bridge position for a sweep of the surface.
-/
import Canon.Published2.SurfaceTangle
import Canon.Published2.SurfaceTangle.StrandShadow
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Bridge position

A surface is swept by the level lines of a real function, as a strip is swept from one side to the
other.  A vertically framed tangle of the surface is in bridge position when the level has only
generic maxima and minima along its strands, at different levels.  Between two levels that enclose
none of them the strands run across, and at most one of them turns back where there is one.

## Main definitions

* `Published2.SurfaceTangle.IsVerticallyFramed T`: the framing of the tangle `T` is vertical.
* `Published2.SurfaceTangle.IsInBridgePosition f T`: the tangle `T` is in bridge position for the
  sweep `f`.
-/

open scoped Manifold ContDiff

open Set

namespace Published2.SurfaceTangle

section Bands

variable {S : Type*} {n m : ℕ}

/-- The bands `c i` and `a j` in the thickened surface `S × ℝ` stand vertically: each segment across
a band lies over one point of the surface. -/
def IsVertical (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  (∀ i, ∀ t, ∀ s ∈ Icc (-1 : ℝ) 1, (c i (t, s)).1 = (c i (t, 0)).1) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j (t, 0)).1

/-- The level, for the sweep `f` of the surface, of the point of the strand `κ` at the time `t`. -/
noncomputable def level (f : S → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (κ : Fin n ⊕ Fin m) (t : ℝ) : ℝ :=
  f (strandShadow c a κ t)

/-- The turning points: the pairs of a strand and a time at which the level is stationary along the
strand. -/
def turningPoints (f : S → ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Set ((Fin n ⊕ Fin m) × ℝ) :=
  {p | p.2 ∈ Skein.coreDomain n m p.1 ∧ derivWithin (level f c a p.1) (Icc 0 1) p.2 = 0}

end Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The tangle `T` of the surface `S` is *vertically framed*: at every point of it the framing runs
parallel to the factor `ℝ` of the thickened surface `S × ℝ`.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11
Convention: a framed tangle is given by bands, and the framing is vertical when the segments across the bands are; the direction of such a segment may be reversed on a closed band, and is upwards on a band with ends. -/
def IsVerticallyFramed (T : SurfaceTangle I S L) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L),
    IsPresentation I c a ∧ T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a σ) ∧ IsVertical c a

/-- The vertically framed tangle `T` of the surface `S` is in *bridge position* for the sweep
`f : S → ℝ`: as the level of `f` changes, the strands turn back only at maxima and minima of the
level that are generic, and no two of them have the same level.  A maximum or minimum is generic
when it is non-degenerate and is neither at an end of a strand nor at a critical point of `f`.

See more: bonahon-wong-quantum-traces p.18
Convention: in the source the surface is a strip, swept from one side to the other; here the sweep is any smooth function. Crossings of the projection are allowed. -/
def IsInBridgePosition (f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯) (T : SurfaceTangle I S L) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L),
    IsPresentation I c a ∧ T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a σ) ∧ IsVertical c a ∧
    (∀ p ∈ turningPoints f c a,
      derivWithin (derivWithin (level f c a p.1) (Icc 0 1)) (Icc 0 1) p.2 ≠ 0 ∧
        strandShadow c a p.1 p.2 ∉ I.boundary S ∧
        mfderiv I 𝓘(ℝ, ℝ) f (strandShadow c a p.1 p.2) ≠ 0) ∧
    InjOn (fun p => level f c a p.1 p.2) (turningPoints f c a)

end Published2.SurfaceTangle
