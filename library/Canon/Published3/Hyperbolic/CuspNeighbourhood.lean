import Canon.Hyperbolic.Cusp

/-!
# Horoball neighbourhoods of a cusp

A cusp of a complete hyperbolic 3-manifold has a neighbourhood covered by a horoball. The horoballs
about the same point inside this one give a family of smaller and smaller neighbourhoods of the
cusp, with one real parameter, the height.

## Main definition

* `Published3.Hyperbolic.cuspNeighbourhood`: the open neighbourhood of height `T` of a cusp of a
  complete hyperbolic 3-manifold.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The open horoball neighbourhood of height `T` of a rank two cusp of the complete hyperbolic
3-manifold `X`. The coordinate `g` of hyperbolic 3-space puts the cusp at infinity, and the closed
horoball of height one of this coordinate covers a neighbourhood of the cusp. The neighbourhood of
height `T` is the image in `X` of the points of hyperbolic 3-space that lie above the horizontal
plane at height `T` in the coordinate `g`.

See more: thurston-gt3m-notes p.114 ; purcell-hyperbolic-knot-theory p.304
Convention: the points on the plane itself are left out; the horoball of height `T` is embedded, up to the translations that keep the cusp, for `T ≥ 1`, and for smaller `T` the set is still the image of the horoball. -/
def cuspNeighbourhood {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} (_hg : S.IsCuspHoroball g) (T : ℝ) : Set X :=
  S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t})

end Published3.Hyperbolic
