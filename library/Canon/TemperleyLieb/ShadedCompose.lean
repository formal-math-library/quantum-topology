/-
Composition of Temperley–Lieb diagrams with two loop values: the closed loops that appear when
two diagrams are stacked are of two kinds, according to the shading of the region that they
enclose, and each kind has its own value.
-/
import Canon.TemperleyLieb.Compose

namespace TemperleyLiebB

/-- One step of stacking that tells two kinds of closed loops apart: the points `y.1.1` and
`y.1.2` are joined; if they were the two ends of one arc, a closed loop appears, and it is
counted in the first count when the mark `y.2` is `true` and in the second count otherwise. -/
def shadedJoinStep {W : Type*} [DecidableEq W] (s : (W → W) × ℕ × ℕ) (y : (W × W) × Bool) :
    (W → W) × ℕ × ℕ :=
  (splice s.1 y.1.1 y.1.2,
    if s.1 y.1.1 = y.1.2 then (if y.2 then (s.2.1 + 1, s.2.2) else (s.2.1, s.2.2 + 1)) else s.2)

variable {l m p : ℕ}

/-- The numbers of closed loops of the first and of the second kind that appear when `b` is
stacked on top of `a`. The middle points are joined in turn from the left, as in `stack`. A loop
appears when the last of its middle points is joined; if this is the middle point `j`, counted
from `0`, the loop is of the first kind when `j` is odd and of the second kind when `j` is even.
With the regions of the strip shaded alternately, the region just inside the loop at its last
middle point lies between the middle points `j - 1` and `j`; so the loops of the first kind are
those around a region shaded like the region between the first two points of a row. -/
def Diagram.shadedLoops (a : Diagram l m) (b : Diagram m p) : ℕ × ℕ :=
  (((List.finRange m).map fun j : Fin m =>
      ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), decide (Odd (j : ℕ)))).foldl shadedJoinStep
    (Sum.map a.1 b.1, 0, 0)).2

variable {k : Type*} [CommRing k]

/-- Composition of formal linear combinations of diagrams with two loop values, as a bilinear
map: on two diagrams `a`, `b` it is the diagram obtained by stacking `b` on top of `a`, with
each closed loop of the first kind replaced by a factor `δ₁` and each closed loop of the second
kind by a factor `δ₂`. -/
noncomputable def shadedCompose (δ₁ δ₂ : k) :
    (Diagram l m →₀ k) →ₗ[k] (Diagram m p →₀ k) →ₗ[k] (Diagram l p →₀ k) :=
  Finsupp.lift _ k _ fun a => Finsupp.lift _ k _ fun b =>
    Finsupp.single (a.comp b) (δ₁ ^ (a.shadedLoops b).1 * δ₂ ^ (a.shadedLoops b).2)

end TemperleyLiebB
