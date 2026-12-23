/-
The two ends of an arc in a surface with marked points.
-/
import Canon.Skein.MulticurveStrand

/-!
# Ends of an arc

Let `Σ` be a surface with a set `M` of marked points, and let `x : C → Σ` be an arc in `(Σ, M)`:
an immersion of a compact interval `C` which sends the two end points of `C`, and no other
point, to marked points. Near a point `p` of `Σ` the arc looks like finitely many short pieces
through `p`, its strands near `p`. An end of the arc is its strand at one of its two end points:
the piece of the arc which a small disc about the image of that end point cuts out around that
end point. The arc has two ends, one for each end point of `C`, also when both end points go to
the same marked point.

## Main definitions

* `Skein.MulticurveStrand.IsArcEnd I M J x e i D K`: the set `K` of parameters of the arc `x` is
  its end with the label `i`, for the labelling `e` of the two end points of `C`, cut out by the
  small disc `D`.
-/

open scoped Manifold ContDiff

namespace Skein.MulticurveStrand

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- An **end** of an arc in the surface `Σ` with the set `M` of marked points: the end with the
label `i`, cut out by the closed coordinate disc `D`.

The arc is a curve `x : C → Σ` on a compact connected Hausdorff one-dimensional manifold `C`
with exactly two boundary points: an immersion which sends the two end points of `C`, and no
other point, to marked points. The two end points of `C` are labelled by a bijection `e` from
the two-element set of labels onto the boundary of `C`; the labelling is arbitrary, and the end
with the label `i` is the end at the end point `e i`.

The disc `D` is a closed coordinate disc about the point `x (e i)` of `Σ`, small as for
strands: a piece of the arc which `D` cuts out around a point over `x (e i)` has no other point
over `x (e i)`. The set `K ⊆ C` is the end with the label `i` when it is the strand of the arc
near `x (e i)` which contains the end point `e i`: the connected component of `e i` in
`x ⁻¹' D`. The end is the arc restricted to `K`. The end of the source is the germ of the arc
at `e i`, and the pair of `D` and `K` represents it: a smaller disc about `x (e i)` cuts out
exactly one end with the same label, inside the given one, and a larger disc a longer one.
Ends cut out by disjoint discs are disjoint. When the two end points go to the same marked
point, the arc has two strands near it, and these are its two ends.

See more: muller-skein-cluster-marked-surfaces p.22
See more: muller-skein-cluster-marked-surfaces p.22
Convention: an end is given by its set `K` of parameters in `C`, for a small closed coordinate disc `D` as for strands; the source's labels `1`, `2` are `0`, `1` in `Fin 2`, attached to the two end points of `C` by the arbitrary bijection `e`. No end is cut out by a set which is not such a disc. -/
def IsArcEnd [T2Space F] [IsManifold I ∞ F] (M : Set F) {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {C : Type*}
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H' C]
    [IsManifold J ∞ C] (x : C → F) (e : Fin 2 ≃ J.boundary C) (i : Fin 2) (D : Set F)
    (K : Set C) : Prop :=
  (e i : C) ∈ K ∧ IsStrand I M (fun _ : Unit => J) (fun _ : Unit => x) (x (e i)) D () K

end Skein.MulticurveStrand
