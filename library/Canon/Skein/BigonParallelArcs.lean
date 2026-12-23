/-
The bigon of the plane, with its monogon, its two boundary edges and the elements of its stated
skein algebra presented by parallel arcs.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.BigonDiscChart

/-!
# The bigon and its parallel arcs

Let `D` be the closed unit disc of the plane, and `v₁ = (0, -1)` and `v₂ = (0, 1)`.  The monogon
is `D` without `v₁`, and the bigon is `D` without `v₁` and `v₂`.  The boundary circle without the
two points consists of two open arcs: the left edge, where the first coordinate is negative, and
the right edge, where it is positive.

The library computes the stated skein algebra of the bigon on the strip `[0, 1] × ℝ` with the
orientation of the plane (`Skein.Bigon.orientation`).  The chart
`(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` is a homeomorphism from the strip onto the
bigon; the horizontal segment of the strip at the level `y` goes to the horizontal chord of the
disc at the level `y / √(1 + y²)`, which runs from the left edge to the right edge.

For two lists `η` and `μ` of `k` signs, the element `α_{η, μ}` of the stated skein algebra of the
bigon is presented by `k` parallel arcs from the left edge to the right edge.  Its states on the
left edge are the entries of `η` and its states on the right edge are the entries of `μ`, both
read in increasing order of the heights of the ends.

## Main definitions

* `Skein.monogon`, `Skein.Bigon.parallelArcs.bigon`: the monogon and the bigon, as subsets of
  the plane.
* `Skein.Bigon.parallelArcs.leftEdge`, `Skein.Bigon.parallelArcs.rightEdge`: the two boundary
  edges of the bigon.
* `Skein.Bigon.parallelArcs.chart`: the homeomorphism from the strip onto the bigon.
* `Skein.Bigon.parallelArcs.bands k`, `Skein.Bigon.parallelArcs.ends η μ`: the points and the
  stated ends of `k` parallel arcs.
* `Skein.Bigon.parallelArcs.tangle η μ`: the stated tangle of `k` parallel arcs.
* `Skein.Bigon.parallelArcs R r η μ`: its class `α_{η, μ}` in the stated skein algebra of the
  bigon.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

/-- The *monogon* `M = D \ {v₁}`: the closed unit disc `D` of the plane, where `x² + y² ≤ 1`,
without the point `v₁ = (0, -1)` of its boundary circle.

See more: costantino-le-stated-skein p.19
Convention: the monogon is the subset of the plane `ℝ × ℝ`, a surface with the topology and the orientation that the plane gives it. -/
def monogon : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} \ {(0, -1)}

namespace Bigon

/-- The bigon `B = D \ {v₁, v₂}`: the monogon without the point `v₂ = (0, 1)`, that is, the
closed unit disc without the two points `v₁ = (0, -1)` and `v₂ = (0, 1)` of its boundary
circle. -/
def parallelArcs.bigon : Set (ℝ × ℝ) :=
  monogon \ {(0, 1)}

/-- A point of the plane lies in the bigon exactly when it lies in the closed unit disc and is
neither `v₁ = (0, -1)` nor `v₂ = (0, 1)`. -/
theorem parallelArcs.mem_bigon_iff {p : ℝ × ℝ} :
    p ∈ parallelArcs.bigon ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ p ≠ (0, -1) ∧ p ≠ (0, 1) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- The left edge `e_l` of the bigon: the open arc of the boundary circle on which the first
coordinate is negative. -/
def parallelArcs.leftEdge : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p.1 < 0}

/-- The right edge `e_r` of the bigon: the open arc of the boundary circle on which the first
coordinate is positive. -/
def parallelArcs.rightEdge : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 < p.1}

/-- The chart of the bigon: the homeomorphism
`(x, y) ↦ ((2 x - 1) / √(1 + y²), y / √(1 + y²))` from the strip `[0, 1] × ℝ` onto the bigon,
with inverse `(u, v) ↦ ((u / √(1 - v²) + 1) / 2, v / √(1 - v²))`.  It sends the line over `0`
onto the left edge, the line over `1` onto the right edge, and the horizontal segment at the
level `y` onto the horizontal chord of the disc at the level `y / √(1 + y²)`, which increases
with `y`. -/
def parallelArcs.chart : Icc (0 : ℝ) 1 × ℝ ≃ₜ parallelArcs.bigon where
  toFun p := ⟨((2 * p.1 - 1) / √(1 + p.2 ^ 2), p.2 / √(1 + p.2 ^ 2)),
    parallelArcs.mem_bigon_iff.2 (Disc.map_mem p)⟩
  invFun q := (⟨(q.1.1 / √(1 - q.1.2 ^ 2) + 1) / 2,
    Disc.symm_mem (parallelArcs.mem_bigon_iff.1 q.2)⟩, q.1.2 / √(1 - q.1.2 ^ 2))
  left_inv p := Prod.ext (Subtype.ext (Disc.symm_map_fst p)) (Disc.symm_map_snd p)
  right_inv q := Subtype.ext (Prod.ext (Disc.map_symm_fst (parallelArcs.mem_bigon_iff.1 q.2))
    (Disc.map_symm_snd (parallelArcs.mem_bigon_iff.1 q.2)))
  continuous_toFun := Disc.continuous_map.subtype_mk _
  continuous_invFun :=
    ((Disc.continuous_symm_fst fun _ => parallelArcs.mem_bigon_iff.1).subtype_mk _).prodMk
      (Disc.continuous_symm_snd fun _ => parallelArcs.mem_bigon_iff.1)

/-- The points of `k` parallel arcs in the thickened bigon, the bigon being the strip
`[0, 1] × ℝ` through the chart `Skein.Bigon.parallelArcs.chart`.  The `j`-th arc from below,
`j < k`, runs over the horizontal segment `[0, 1] × {j}` of the strip, whose image in the disc
is the horizontal chord at the level `j / √(1 + j²)`; it is a band around the height `j` of
half-width `1 / 4`, with vertical framing. -/
def parallelArcs.bands (k : ℕ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4}

/-- The ends with the state `l` of the `k` parallel arcs with the states `η` on the left edge
and `μ` on the right edge: the points of the `j`-th band that lie over the left edge of the
bigon, if `η j = l`, and those that lie over the right edge, if `μ j = l`. -/
def parallelArcs.ends {k : ℕ} (η μ : Fin k → ℤˣ) (l : ℤˣ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | ∃ j : Fin k, q.1.2 = (j : ℕ) ∧ |q.2 - (j : ℕ)| ≤ 1 / 4 ∧
    ((parallelArcs.chart q.1 : ℝ × ℝ) ∈ parallelArcs.leftEdge ∧ η j = l ∨
      (parallelArcs.chart q.1 : ℝ × ℝ) ∈ parallelArcs.rightEdge ∧ μ j = l)}

/-- The parallel arcs with their ends are a stated tangle in the thickened strip. -/
theorem parallelArcs.isStatedTangle {k : ℕ} (η μ : Fin k → ℤˣ) :
    IsStatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ
      (parallelArcs.bands k) (parallelArcs.ends η μ) :=
  isStatedTangle_of_ends η μ _ fun _ q => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => or_congr (and_congr_left fun _ => Disc.map_mem_left_iff q.1)
      (and_congr_left fun _ => Disc.map_mem_right_iff q.1)

/-- The stated tangle of `k` parallel arcs from the left edge to the right edge of the thickened
bigon in which a higher arc ends higher on both edges: the bands
`Skein.Bigon.parallelArcs.bands k`, the `j`-th from below around the height `j`, with the ends
`Skein.Bigon.parallelArcs.ends η μ`, so that the end of the `j`-th arc over the left edge has
the state `η j` and its end over the right edge has the state `μ j`. -/
def parallelArcs.tangle {k : ℕ} (η μ : Fin k → ℤˣ) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ :=
  ⟨(parallelArcs.bands k, parallelArcs.ends η μ), parallelArcs.isStatedTangle η μ⟩

/-- **The bigon and the elements `α_{η, μ}` of its stated skein algebra.**  The bigon is the
closed unit disc of the plane without the points `v₁ = (0, -1)` and `v₂ = (0, 1)` of its boundary
circle (`Skein.Bigon.parallelArcs.bigon`; the disc without `v₁` alone is the monogon,
`Skein.monogon`), and its two boundary edges are the open arcs of the circle with negative and
with positive first coordinate (`Skein.Bigon.parallelArcs.leftEdge`,
`Skein.Bigon.parallelArcs.rightEdge`).  For two lists `η` and `μ` of `k` signs, `α_{η, μ}` is the
class in the stated skein algebra of the bigon of the stated tangle of `k` mutually parallel
arcs, each running from the left edge to the right edge, in which the ends on the left edge
carry the states `η 0, …, η (k - 1)` and the ends on the right edge carry the states
`μ 0, …, μ (k - 1)`, both in increasing order of the heights.  So the `j`-th arc from below has
the state `η j` on the left and the state `μ j` on the right, and a higher arc ends higher on
both edges.  With no arc the element is the unit.  The stated skein algebra of the bigon is that
of the strip `Icc 0 1 × ℝ`, which the chart carries onto the bigon; the arcs are the horizontal
segments of the strip at the levels `0, …, k - 1`; `R` is any commutative ring.

See more: costantino-le-stated-skein p.19
See more: costantino-le-stated-skein p.4
Convention: the bigon is the strip `Icc 0 1 × ℝ` with the plane's orientation, by the chart `Skein.Bigon.parallelArcs.chart`, which sends the lines over `0` and `1` onto the left and right edges; the `j`-th arc lies at the height `j`, so heights increase upwards on both edges; `r` is the square root of `q`. -/
def parallelArcs (R : Type*) [CommRing R] (r : Rˣ) {k : ℕ} (η μ : Fin k → ℤˣ) :
    StatedSkein orientation R r :=
  StatedSkein.mk orientation R r (parallelArcs.tangle η μ)

end Bigon

end Skein
