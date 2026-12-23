/-
Discs whose boundary meets a link diagram in four points.
-/
import Canon.Published3.LinkDiagram.Region

/-!
# Discs that cut a link diagram in four points

A simple closed curve on the sphere that crosses a link diagram in four points, away from the
crossings, cuts the diagram into two tangles with four ends, one on each side of the curve.  These
are the curves along which a diagram is mutated.

## Main definitions

* `Published3.LinkDiagram.FourPointDisc D`: the discs bounded by such curves.
* `FourPointDisc.compl`: the disc on the other side of the curve.
* `FourPointDisc.insideWrithe`: the writhe of the part of the diagram in the disc.
-/

namespace Published3.LinkDiagram

open Diagram

/-- A disc on the sphere of the link diagram `D` whose boundary **meets the diagram in exactly four
points**: the boundary is a simple closed curve that crosses arcs of `D` transversally in four
points and passes through no crossing.  The part of `D` in the disc is a tangle with four ends.

The disc is recorded by the set `inside` of the crossings in it and by the four points, numbered
counterclockwise around the disc.  The arc through the point number `k`, followed out of the disc
there, comes from the crossing that it leaves at the dart `exit k`.  An arc may be met more than
once.

See more: purcell-hyperbolic-knot-theory p.258
See more: wehrli-mutation-invariance-khovanov p.2
Convention: the four points lie on one piece of the diagram; the code does not record where other pieces and circles without crossings lie, so each of them is drawn on one side of the curve. -/
structure FourPointDisc (D : PD) where
  /-- The crossings in the disc. -/
  inside : Finset D.Crossing
  /-- The dart at which the arc that leaves the disc at the given point has left its crossing. -/
  exit : ZMod 4 → D.Dart
  /-- Following an arc from `d` to its other end, one leaves the disc at the points whose dart is
  `d` and enters it at those whose dart is the other end; so the numbers of these points tell on
  which side of the curve each end lies. -/
  balanced : ∀ d : D.Dart,
    (if (D.edge d).1 ∈ inside then 1 else 0) + (Finset.univ.filter fun k => exit k = d).card =
      (if d.1 ∈ inside then 1 else 0) + (Finset.univ.filter fun k => exit k = D.edge d).card
  /-- From each point to the next one the curve runs through one region of the diagram, on the left
  of the arc that leaves the disc at the first of them and on the right of the other one. -/
  region : ∀ k, regionAt D (D.edge (exit k)) = regionAt D (exit (k + 1))

namespace FourPointDisc

variable {D : PD}

/-- The **complementary disc**, on the other side of the same curve.  On the sphere this is again a
disc whose boundary meets the diagram in four points; the arcs that run out of the one disc run into
the other.

See more: wehrli-mutation-invariance-khovanov p.2
Convention: the points are numbered counterclockwise around the disc in question, so their order is reversed; the point number `0` stays. -/
def compl (C : FourPointDisc D) : FourPointDisc D where
  inside := C.insideᶜ
  exit k := D.edge (C.exit (-k))
  balanced d := by
    have h : ∀ e : D.Dart, (Finset.univ.filter fun k => D.edge (C.exit (-k)) = e).card =
        (Finset.univ.filter fun k => C.exit k = D.edge e).card := fun e =>
      Finset.card_equiv (Equiv.neg _) fun k => by
        simpa using ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
    have h₁ := C.balanced d
    rw [h, h, D.edge_edge]
    simp only [Finset.mem_compl]
    split_ifs at h₁ ⊢ <;> omega
  region k := by
    rw [D.edge_edge, ← sub_add_cancel (-k) 1, ← C.region, neg_add']

/-- The **writhe of the part of the diagram in the disc**: the sum of the signs of the crossings in
the disc.  It is the writhe of the tangle that the diagram has in the disc.

See more: habiro-bottom-tangles p.72 -/
def insideWrithe (C : FourPointDisc D) (o : D.Orientation) : ℤ :=
  ∑ c ∈ C.inside, D.sign o c

end FourPointDisc

end Published3.LinkDiagram
