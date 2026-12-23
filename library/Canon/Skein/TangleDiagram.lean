/-
Stated tangles in diagram position.
-/
import Canon.Skein.BoundaryTangle

/-!
# Tangles in diagram position

A tangle of a thickened surface `S × ℝ` is drawn on `S` by its diagram: the tangle is moved until
its framing is vertical everywhere and its projection to `S` is an immersed system of curves
whose only singular points are transversal double points away from the boundary, and one
records, at every double point, which of the two strands is the upper one.  Here a diagram is
given by such a tangle itself: the bands of the tangle stand vertically over the curves of the
diagram, the upper strand at a double point is the higher one, and the ends on a boundary edge
are ordered by their heights.

## Main definitions

* `Skein.IsDiagramPosition I X c a`: the bands `c i` and `a j` of a tangle stand vertically over
  their shadows in `S`, and the shadows are in general position.
* `Skein.StatedTangle.IsInDiagramPosition T`: the stated tangle `T` has such bands.
* `Skein.StatedTangle.doublePoints T`: the points of the surface over which two strands of `T`
  pass, one above the other.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section Param

variable {n m : ℕ}

/-- The *shadows of the cores* of the bands `c i` and `a j` in the thickened surface `S × ℝ`:
the curves of the surface `S` under the middle lines of the bands.  The `i`-th annulus gives the
closed curve `t ↦ (c i (t, 0)).1`, of period `1`, and the `j`-th rectangle gives the arc
`t ↦ (a j (t, 0)).1`, `t ∈ [0, 1]`. -/
def coreShadow (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Fin n ⊕ Fin m → ℝ → S :=
  Sum.elim (fun i t => (c i (t, 0)).1) fun j t => (a j (t, 0)).1

/-- The parameters that run once through the cores of `n` annuli and `m` rectangles: the
half-open interval `[0, 1)` for an annulus, whose core is a closed curve of period `1`, and the
interval `[0, 1]` for a rectangle. -/
def coreDomain (n m : ℕ) : Fin n ⊕ Fin m → Set ℝ :=
  Sum.elim (fun _ => Ico 0 1) fun _ => Icc 0 1

/-- The velocity at the parameter `t` of the shadow of the core of the band with index `κ`: the
derivative of the curve `Skein.coreShadow c a κ` of the surface at `t`, taken within the
interval `[0, 1]`, as a vector of the model space of the surface. -/
def coreVelocity (I : ModelWithCorners ℝ E H) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (κ : Fin n ⊕ Fin m) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ, ℝ) I (coreShadow c a κ) (Icc 0 1) t (1 : ℝ)

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) parametrise a boundary tangle with end locus
`X` of the thickened surface `S × ℝ` that stands in *diagram position*: its framing is vertical
everywhere and it is in general position with respect to the projection to `S`.

* The maps parametrise a boundary tangle with end locus `X` (`Skein.IsTangleParam`).
* Every band stands vertically over the shadow of its core: the points `c i (t, s)`,
  `-1 ≤ s ≤ 1`, lie over one point of `S`, and so do the points `a j (t, s)`.
* The shadows of the cores are immersed curves: their velocity vanishes nowhere.
* Only finitely many points of `S` are *double points*, the common shadow of two different
  points of the cores.
* At a double point the two branches cross transversally, that is, their velocities are
  linearly independent; the double point is not on the boundary of `S`; and no third point of
  the cores lies over it.

The band that is higher over a double point is the upper strand of the crossing, and the ends
of the bands over one boundary edge are ordered by their heights. -/
def IsDiagramPosition (I : ModelWithCorners ℝ E H) (X : Set S) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsTangleParam I X c a ∧
  (∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, (c i (t, s)).1 = (c i (t, 0)).1) ∧
  (∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) ∧
  (∀ κ, ∀ t ∈ coreDomain n m κ, coreVelocity I c a κ t ≠ 0) ∧
  {z : S | ∃ κ κ', ∃ t ∈ coreDomain n m κ, ∃ t' ∈ coreDomain n m κ',
    (κ, t) ≠ (κ', t') ∧ coreShadow c a κ t = z ∧ coreShadow c a κ' t' = z}.Finite ∧
  ∀ κ κ', ∀ t ∈ coreDomain n m κ, ∀ t' ∈ coreDomain n m κ', (κ, t) ≠ (κ', t') →
    coreShadow c a κ t = coreShadow c a κ' t' →
      coreShadow c a κ t ∉ I.boundary S ∧
      LinearIndependent ℝ ![coreVelocity I c a κ t, coreVelocity I c a κ' t'] ∧
      ∀ κ'', ∀ t'' ∈ coreDomain n m κ'', coreShadow c a κ'' t'' = coreShadow c a κ t →
        (κ'', t'') = (κ, t) ∨ (κ'', t'') = (κ', t')

end Param

variable {X : Set S} {L : Type*}

/-- The stated boundary tangle `T` of the thickened surface `S × ℝ` stands in *diagram
position*: it is the vertically framed tangle of a tangle diagram of `S`.  That is, `T` is
swept out by bands that stand vertically over their shadows in `S`, and the shadows are immersed
curves in general position: they have finitely many double points, all transversal and away from
the boundary of `S`, and no triple points (`Skein.IsDiagramPosition`).  The diagram is the
union of the shadows, with the higher band as the upper strand at each double point, and with
the ends on each boundary edge ordered by their heights. -/
def StatedTangle.IsInDiagramPosition (T : StatedTangle I X L) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L),
    IsDiagramPosition I X c a ∧ T.1 = (bandSystemSet c a, bandEnds a σ)

/-- The *double points* of the diagram of the stated boundary tangle `T`: the points `z` of the
surface over which two strands of `T` pass, one above the other.  That is, there are two points
of the bands of `T` over `z`, and between their heights a height at which the point over `z` is
not on the bands. -/
def StatedTangle.doublePoints (T : StatedTangle I X L) : Set S :=
  {z | ∃ h₁ h h₂ : ℝ, h₁ < h ∧ h < h₂ ∧ (z, h₁) ∈ T.1.1 ∧ (z, h) ∉ T.1.1 ∧ (z, h₂) ∈ T.1.1}

end Skein
