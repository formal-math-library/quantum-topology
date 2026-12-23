import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Diagrams of probes

The sliced diagrams that occur in the pictures of probes: a band of a low and a high strand
encircled by a loop, the same band cut, and a vertex whose ports join a coupon of low strands to one
of high strands. They have no crossings but those of the loop and no extrema: coupons stand for
these.

## Main definitions

* `Canon.Skein.BandBoxes`, `Canon.Skein.bandDiagram`: the band with the loop.
* `Canon.Skein.cutDiagram`: the band cut.
* `Canon.Skein.PortBox`, `Canon.Skein.vertexDiagram`: a vertex between its ports.
-/

noncomputable section

namespace Canon.Skein

open SlicedTangle (Slice)

universe u v

variable {κ : Type u} (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)

/-- What the coupons of a band with a loop carry, for the low colour `x`, the high colour `y` and
the colour `w` of the loop. -/
structure BandBoxes (x y w : κ) where
  /-- On the low strand, below the loop. -/
  low : Coupon [(x, true)] [(x, true)]
  /-- On the high strand, below the loop. -/
  high : Coupon [(y, false)] [(y, false)]
  /-- At the bottom of the loop. -/
  bottom : Coupon [] [(w, true), (w, false)]
  /-- On the loop. -/
  middle : Coupon [(w, true)] [(w, true)]
  /-- At the top of the loop. -/
  top : Coupon [(w, true), (w, false)] []
  /-- On the low strand, above the loop. -/
  lowAbove : Coupon [(x, true)] [(x, true)]
  /-- On the high strand, above the loop. -/
  highAbove : Coupon [(y, false)] [(y, false)]

/-- What the coupons at a port of a cut band and of its vertex carry: at an end leaving the vertex
a coupon turning the low strand, one passing the high strand and the end of the band, at an end
entering it the end of the band, one passing the low strand and one turning the high strand. -/
inductive PortBox
  /-- A port at which the edge leaves. -/
  | outgoing (x y : κ) (turn : Coupon [] [(x, false), (x, true)])
      (pass : Coupon [(y, false)] [(y, false)]) (band : Coupon [(x, true), (y, false)] [])
  /-- A port at which the edge arrives. -/
  | incoming (x y : κ) (band : Coupon [] [(x, true), (y, false)])
      (pass : Coupon [(x, true)] [(x, true)]) (turn : Coupon [(y, false), (y, true)] [])

variable {Coupon}

namespace PortBox

/-- The end at the coupon of the low strands. -/
def lowEnd : PortBox Coupon → TangleEnd κ
  | .outgoing x _ _ _ _ => (x, false)
  | .incoming x _ _ _ _ => (x, true)

/-- The end at the coupon of the high strands. -/
def highEnd : PortBox Coupon → TangleEnd κ
  | .outgoing _ y _ _ _ => (y, false)
  | .incoming _ y _ _ _ => (y, true)

/-- The three slices of a port, between the given strands. -/
def slices : PortBox Coupon → List (TangleEnd κ) → List (TangleEnd κ) → List (Slice κ Coupon)
  | .outgoing x y turn pass band, L, R =>
    [⟨L, .coupon turn, (y, false) :: R⟩, ⟨L ++ [(x, false), (x, true)], .coupon pass, R⟩,
      ⟨L ++ [(x, false)], .coupon band, R⟩]
  | .incoming x y band pass turn, L, R =>
    [⟨L, .coupon band, (y, true) :: R⟩, ⟨L, .coupon pass, (y, false) :: (y, true) :: R⟩,
      ⟨L ++ [(x, true)], .coupon turn, R⟩]

/-- The slices of a port lead from its high end to its low end. -/
theorem isPath_slices (p : PortBox Coupon) (L R : List (TangleEnd κ)) :
    SlicedTangle.IsPath (L ++ p.highEnd :: R) (p.slices L R) (L ++ p.lowEnd :: R) := by
  cases p <;> simp [slices, lowEnd, highEnd, SlicedTangle.IsPath, Slice.src, Slice.tgt,
    SlicedTangle.Generator.src, SlicedTangle.Generator.tgt]

end PortBox

/-- The slices of the ports of a vertex, from left to right, after the strands `L`. -/
def vertexSlices : List (TangleEnd κ) → List (PortBox Coupon) → List (Slice κ Coupon)
  | _, [] => []
  | L, p :: ps => p.slices L (ps.map PortBox.highEnd) ++ vertexSlices (L ++ [p.lowEnd]) ps

/-- The slices of the ports lead from the high ends to the low ends. -/
theorem isPath_vertexSlices (L : List (TangleEnd κ)) (ps : List (PortBox Coupon)) :
    SlicedTangle.IsPath (L ++ ps.map PortBox.highEnd) (vertexSlices L ps)
      (L ++ ps.map PortBox.lowEnd) := by
  induction ps generalizing L with
  | nil => rfl
  | cons p ps ih =>
    refine SlicedTangle.IsPath.append (t := L ++ p.lowEnd :: ps.map PortBox.highEnd)
      (p.isPath_slices L _) ?_
    simpa [vertexSlices] using ih (L ++ [p.lowEnd])

/-- A vertex: the coupon of the high strands, the ports from left to right, the coupon of the low
strands. -/
def vertexDiagram (ps : List (PortBox Coupon)) (high : Coupon [] (ps.map PortBox.highEnd))
    (low : Coupon (ps.map PortBox.lowEnd) []) : SlicedTangle κ Coupon [] [] where
  slices := ⟨[], .coupon high, []⟩ :: (vertexSlices [] ps ++ [⟨[], .coupon low, []⟩])
  isPath := ⟨rfl, SlicedTangle.IsPath.append (t := ps.map PortBox.lowEnd)
    (by simpa [Slice.tgt, SlicedTangle.Generator.tgt] using isPath_vertexSlices [] ps)
    ⟨by simp [Slice.src, SlicedTangle.Generator.src],
      by simp [SlicedTangle.IsPath, Slice.tgt, SlicedTangle.Generator.tgt]⟩⟩

/-- A band of two strands with a coupon on each, then a loop around both, behind them on its way
up to the left and in front on its way back, then again a coupon on each strand. -/
def bandDiagram {x y w : κ} (B : BandBoxes Coupon x y w) :
    SlicedTangle κ Coupon [(x, true), (y, false)] [(x, true), (y, false)] where
  slices :=
    [⟨[], .coupon B.low, [(y, false)]⟩, ⟨[(x, true)], .coupon B.high, []⟩,
      ⟨[(x, true), (y, false)], .coupon B.bottom, []⟩,
      ⟨[(x, true)], .crossing (y, false) (w, true) true, [(w, false)]⟩,
      ⟨[], .crossing (x, true) (w, true) true, [(y, false), (w, false)]⟩,
      ⟨[], .coupon B.middle, [(x, true), (y, false), (w, false)]⟩,
      ⟨[], .crossing (w, true) (x, true) true, [(y, false), (w, false)]⟩,
      ⟨[(x, true)], .crossing (w, true) (y, false) true, [(w, false)]⟩,
      ⟨[(x, true), (y, false)], .coupon B.top, []⟩,
      ⟨[], .coupon B.lowAbove, [(y, false)]⟩, ⟨[(x, true)], .coupon B.highAbove, []⟩]
  isPath := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A band cut by two coupons. -/
def cutDiagram {x y : κ} (close : Coupon [(x, true), (y, false)] [])
    (start : Coupon [] [(x, true), (y, false)]) :
    SlicedTangle κ Coupon [(x, true), (y, false)] [(x, true), (y, false)] where
  slices := [⟨[], .coupon close, []⟩, ⟨[], .coupon start, []⟩]
  isPath := ⟨rfl, rfl, rfl⟩

end Canon.Skein

end
