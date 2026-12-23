import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Canon.Published3.Surface.FlagSurface

/-!
# Surfaces in a gluing of polyhedra as surfaces given by flags

A surface that meets every polyhedron of a gluing in discs is glued from these discs.  This file
gives it as a surface with flags, so that one can speak of its Euler characteristic and its genus.

## Main definitions

* `Published3.PolyhedralGluing.Surface.toFlagSurface`: the surface, decomposed into discs.
-/

namespace Published3.PolyhedralGluing.Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

open scoped Classical in
/-- The switches between the flags of a surface: see
`Published3.PolyhedralGluing.Surface.toFlagSurface`. -/
noncomputable def flagSwitch (S : G.Surface) : Fin 3 → Crossing S.count → Crossing S.count
  | 0, p => S.arc p
  | 1, p => p.reverse G.flip S.count_flip
  | 2, p => if G.glue p.1 = p.1 then p else p.reverse G.glue S.count_glue

private theorem reverse_involutive {S : G.Surface} {f : D → D} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, S.count (f d) = S.count d) :
    Function.Involutive fun p : Crossing S.count => p.reverse f hc := fun p => by
  refine Crossing.ext_val (hf _) ?_
  have := p.2.2
  simp only [Crossing.reverse, Fin.val_cast, Fin.val_rev, hc]
  omega

private theorem flagSwitch_involutive (S : G.Surface) : ∀ k, Function.Involutive (S.flagSwitch k)
  | 0 => S.arc_arc
  | 1 => reverse_involutive G.flip_flip S.count_flip
  | 2 => fun p => by
    by_cases h : G.glue p.1 = p.1
    · simp [flagSwitch, h]
    · have hp : S.flagSwitch 2 p = p.reverse G.glue S.count_glue := if_neg h
      rw [hp]
      exact (if_neg fun e => h (G.glue.injective e)).trans
        (reverse_involutive G.glue_glue S.count_glue p)

/-- A surface in the manifold of a gluing of polyhedra as a **surface given by flags**.  It is glued
from the discs in which it meets the polyhedra.  A side of such a disc is an arc in a face, and a
corner of it lies on an edge.  So a flag is a crossing `p` of the surface with a side of a face: it
stands for the arc that starts at `p`, with this end.

* `switch 0` passes to the other end of the arc.
* `switch 1` passes to the other face at the same edge of the polyhedron.
* `switch 2` passes to the face to which the face of `p` is glued, if there is one.

See more: standard notion (W. Haken, Theorie der Normalflächen, 1961) -/
noncomputable def toFlagSurface (S : G.Surface) : FlagSurface (Crossing S.count) where
  switch k := (S.flagSwitch_involutive k).toPerm
  switch_switch := S.flagSwitch_involutive
  switch_comm p := by
    by_cases h : G.glue p.1 = p.1
    · have h' : G.glue (S.arc p).1 = (S.arc p).1 := by_contra fun h' =>
        G.glue_ne_of_sameCycle (S.sameCycle_arc p).symm h' h
      simp [flagSwitch, h, h']
    · simp [flagSwitch, h, G.glue_ne_of_sameCycle (S.sameCycle_arc p) h, S.arc_glue p h]
  switch_zero_ne := S.arc_ne
  switch_one_ne p h := G.flip_ne p.1 (congrArg Sigma.fst h)
  switch_two_ne p he := by
    by_cases h : G.glue p.1 = p.1
    · exact S.arc_ne p (by simpa [flagSwitch, h] using he.symm)
    · have he' : p.reverse G.glue S.count_glue = S.arc p := by simpa [flagSwitch, h] using he
      have := S.sameCycle_arc p
      rw [← he'] at this
      exact G.not_sameCycle_glue p.1 h this

end Published3.PolyhedralGluing.Surface
