/-
Complete hyperbolic 3-manifolds truncated at some of their cusps.
-/
import Canon.Hyperbolic.CompactCore

/-!
# Truncation at some of the cusps

A complete hyperbolic 3-manifold with a system of horoball neighbourhoods of its cusps is truncated
at a set of cusps by deleting the neighbourhoods of these cusps. The other cusps stay in the
manifold.

## Main definitions

* `Published2.Cusp.truncationAt S hg F`: the truncation at the cusps in the set `F`.
-/

open Hyperbolic

namespace Published2.Cusp

/-- The truncation of the complete hyperbolic manifold `X`, with structure `S`, at the cusps in the
set `F`, for a system `g` of disjoint embedded horoball neighbourhoods of all the cusps: the points
of `X` outside the open neighbourhoods of the cusps in `F`. It is a 3-manifold whose boundary is the
union of the horospherical tori of these cusps, and it contains the other cusps. For the set of all
the cusps it is the compact core `S.truncation hg`.

See more: thurston-gt3m-notes p.116
Convention: the source truncates every end, here only the ends in `F` are truncated; the open horoball neighbourhoods are deleted, so that the bounding tori belong to the truncation. -/
def truncationAt {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
    {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : B.IsHoroballSystem g) (F : Set (Fin k)) : Set X :=
  (⋃ i ∈ F, S.horoballNeighbourhood hg i)ᶜ

end Published2.Cusp
