/-
Reversing the orientation of annuli of a coloured ribbon graph.
-/
import Canon.Lemmas.Links2.RibbonGraph.Annuli

/-!
# Reversing annuli of a coloured ribbon graph

The closed components of a coloured ribbon graph are its annuli; a ribbon graph without coupons is a
framed link with coloured components.  Each annulus can be run in the other direction, as a
component of an oriented framed link.

## Main definitions

* `Published2.RibbonGraph.reverseAnnuli S T`: the ribbon graph `T` with the orientation of the
  annuli in `S` reversed.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published2.RibbonGraph

open Classical in
/-- The ribbon graph obtained from the coloured ribbon graph `T` in an oriented 3-manifold by
**reversing the orientation of the annuli in `S`**.

An annulus is given by the set of the points of its core, so that `reverseAnnuli {K} T` reverses the
one component `K` of a framed link `T`, whatever the colours of the other components are.  The
points, the colours, the framings and the coupons of the graph stay.  Along an annulus in `S` the
tangent vectors, which give the direction of the core, change their sign.  The other annuli and the
ribbons that end on coupons keep their directions.

See more: blanchet-hecke-algebras-modular p.12
Convention: the components of a ribbon graph are not numbered, so that any set of them can be chosen, where the source takes the first component of a framed link; members of `S` that are no annuli of `T` have no effect; the framing vector stays, and the second normal vector, which completes it to an oriented frame, changes its sign. -/
def reverseAnnuli {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} (S : Set (Set M)) (T : InManifold C o) :
    InManifold C o where
  carrier := T.carrier
  strands := (fun z => if z.1 ∈ ⋃₀ (annuli T ∩ S) then ⟨z.1, -z.2.1, z.2.2⟩ else z) '' T.strands
  coupons := T.coupons
  exists_drawing := exists_drawing_reverse S T

end Published2.RibbonGraph
