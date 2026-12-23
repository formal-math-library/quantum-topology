/-
The generators `α^{ij}` of the stated skein algebra of the bigon.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.BigonDiscChart

/-!
# The generators `α^{ij}` of the stated skein algebra of the bigon

The bigon is a closed disc with two boundary arcs.  The library computes its stated skein
algebra on the strip `[0, 1] × ℝ` with the orientation of the plane
(`Skein.Bigon.orientation`): the left boundary arc is the line over `0` and the right boundary
arc is the line over `1`.

For two states `i` and `j`, the element `α^{ij}` of the stated skein algebra of the bigon is the
class of the stated tangle of one arc that runs from the left boundary arc to the right one, with
the state `i` at its left end and the state `j` at its right end.

## Main definitions

* `Skein.Bigon.alpha.band`, `Skein.Bigon.alpha.ends i j`: the points and the stated ends of the
  arc.
* `Skein.Bigon.alpha.tangle i j`: the stated tangle of the arc.
* `Skein.Bigon.alpha R r i j`: its class `α^{ij}` in the stated skein algebra of the bigon.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The points of the arc `α` in the thickened bigon: the arc runs over the horizontal segment
`[0, 1] × {0}` of the strip, from the line over `0` to the line over `1`, at the height `0`; it
is a band around this height of half-width `1 / 4`, with vertical framing. -/
def alpha.band : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | q.1.2 = 0 ∧ |q.2| ≤ 1 / 4}

/-- The ends with the state `l` of the arc `α` with the state `i` on the left boundary arc and
the state `j` on the right one: the points of the band that lie over the line over `0`, if
`i = l`, and those that lie over the line over `1`, if `j = l`. -/
def alpha.ends (i j l : ℤˣ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | q.1.2 = 0 ∧ |q.2| ≤ 1 / 4 ∧ ((q.1.1 : ℝ) = 0 ∧ i = l ∨ (q.1.1 : ℝ) = 1 ∧ j = l)}

/-- The arc with its two ends is a stated tangle in the thickened strip. -/
theorem alpha.isStatedTangle (i j : ℤˣ) :
    IsStatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ
      alpha.band (alpha.ends i j) := by
  have hb : alpha.band = {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ |
      ∃ k : Fin 1, q.1.2 = (k : ℕ) ∧ |q.2 - (k : ℕ)| ≤ 1 / 4} := by
    ext q
    simp [alpha.band]
  rw [hb]
  refine isStatedTangle_of_ends ![i] ![j] _ fun l q => ?_
  simp [alpha.ends]

/-- The stated tangle of one arc from the left boundary arc to the right boundary arc of the
thickened bigon: the band `Skein.Bigon.alpha.band` with the ends `Skein.Bigon.alpha.ends i j`,
so that its end over the left boundary arc has the state `i` and its end over the right boundary
arc has the state `j`. -/
def alpha.tangle (i j : ℤˣ) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ :=
  ⟨(alpha.band, alpha.ends i j), alpha.isStatedTangle i j⟩

/-- **The generators `α^{ij}` of the stated skein algebra of the bigon.**  For two states `i` and
`j`, `α^{ij}` is the class in the stated skein algebra of the bigon of the stated tangle of one
arc `α` that runs from the left boundary arc to the right boundary arc, with the state `i` at its
end on the left boundary arc and the state `j` at its end on the right boundary arc.  The arc
lies at one height over a segment of the bigon, so its diagram has no crossing, and it has the
vertical framing.  The four elements `α^{++}`, `α^{+-}`, `α^{-+}`, `α^{--}` generate the
algebra.

See more: korinman-stated-skein-survey p.7
Convention: the bigon is the strip `Icc 0 1 × ℝ` with the plane's orientation, its left and right boundary arcs the lines over `0` and `1`; the arc is the segment from `(0, 0)` to `(1, 0)` at the height `0` of the line of heights; the states `+`, `-` are the units `1`, `-1` of `ℤ`; the unit `r` is `A^{1/2}`. -/
def alpha (R : Type*) [CommRing R] (r : Rˣ) (i j : ℤˣ) : StatedSkein orientation R r :=
  StatedSkein.mk orientation R r (alpha.tangle i j)

end Bigon

end Skein
