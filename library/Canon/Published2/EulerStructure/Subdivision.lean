/-
The spider of a cellular subdivision that a spider gives rise to (Turaev).
-/
import Canon.Published2.CellularSubdivision
import Canon.Published2.EulerStructure.Spider

/-!
# Subdividing a spider

A spider in a CW complex `X`, with feet in the open cells of `X`, represents a combinatorial Euler
structure of `X`.  For a cellular subdivision of `X` its legs are continued inside the cells of `X`
to the cells of the subdivision.  The new spider represents the image of the Euler structure under
the canonical map from the Euler structures of `X` to those of the subdivision.

## Main definitions

* `Published2.EulerStructure.cellSegment`: the segment between two points of an open cell.
* `Published2.EulerStructure.Spider.subdivide`: the spider of the subdivision.
-/

open Topology Topology.CWComplex Metric

namespace Published2.EulerStructure

variable {X : Type*} [TopologicalSpace X]

/-- The segment in an open cell of a CW complex between two points of the cell: the path whose image
under the inverse of the characteristic map is the straight segment in the open unit ball. -/
noncomputable def cellSegment (cw : CWComplex (Set.univ : Set X)) (c : Σ n, cw.cell n)
    (x y : cw.map c.1 c.2 '' ball 0 1) : Path (x : X) (y : X) where
  toFun t := cw.map c.1 c.2 (AffineMap.lineMap ((cw.map c.1 c.2).symm x) ((cw.map c.1 c.2).symm y)
    (t : ℝ))
  continuous_toFun := by
    have h (z : cw.map c.1 c.2 '' ball 0 1) :
        (cw.map c.1 c.2).symm z ∈ ball (0 : Fin c.1 → ℝ) 1 := by
      obtain ⟨_, v, hv, rfl⟩ := z
      exact ((cw.map c.1 c.2).left_inv (cw.source_eq c.1 c.2 ▸ hv)).symm ▸ hv
    exact (cw.continuousOn c.1 c.2).comp_continuous (by fun_prop) fun t =>
      ball_subset_closedBall ((convex_ball _ _).lineMap_mem (h x) (h y) t.2)
  source' := by
    obtain ⟨_, v, hv, rfl⟩ := x
    simp [(cw.map c.1 c.2).left_inv (cw.source_eq c.1 c.2 ▸ hv)]
  target' := by
    obtain ⟨_, v, hv, rfl⟩ := y
    simp [(cw.map c.1 c.2).left_inv (cw.source_eq c.1 c.2 ▸ hv)]

/-- The **subdivision of a spider**.  Let `cw'` be a cellular subdivision of the CW structure `cw`
of the space `X`, and let `s` be a spider in `X` with a leg to each open cell of `cw`.  The
subdivided spider has the same body.  Its foot in a cell `c'` of `cw'` is the centre of this cell,
and its leg there is the leg of `s` to the cell `c` of `cw` that contains `c'`, continued from the
foot of `s` by the segment in `c` to the centre of `c'`.

See more: turaev-surgery-formula-torsions-sw p.14 ; turaev-surgery-formula-torsions-sw p.15
Convention: page 14 names the canonical map from the Euler structures of a complex to those of a subdivision without defining it; this is that map on spiders, by Turaev's paper on Euler structures and Reidemeister-type torsions. -/
noncomputable def Spider.subdivide {cw' cw : CWComplex (Set.univ : Set X)}
    (h : IsSubdivision cw' cw) (s : Spider fun c : Σ n, cw.cell n => cw.map c.1 c.2 '' ball 0 1) :
    Spider fun c' : Σ n, cw'.cell n => cw'.map c'.1 c'.2 '' ball 0 1 where
  body := s.body
  foot c' := ⟨cw'.map c'.1 c'.2 0, 0, mem_ball_self one_pos, rfl⟩
  leg c' := (s.leg (CellularSubdivision.carrier h c')).trans
    (cellSegment cw _ (s.foot _) ⟨cw'.map c'.1 c'.2 0,
      image_ball_subset_subdivisionParent cw' cw h c' ⟨0, mem_ball_self one_pos, rfl⟩⟩)

end Published2.EulerStructure
