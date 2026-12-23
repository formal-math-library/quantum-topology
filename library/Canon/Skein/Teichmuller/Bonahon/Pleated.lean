/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Hyperbolic.TeichmullerSpace
import Canon.Topology.Isotopy

/-!
# The Teichmüller space of complete hyperbolic metrics

A hyperbolic metric on a surface `S`, a metric of constant curvature `-1`, is a hyperbolic
structure `Hyperbolic.ManifoldStructure 2 S`: an atlas of charts into the hyperbolic plane whose
changes of charts are isometries. The metric is complete when `S` is a complete space for the
distance of the structure, the infimum of the lengths of paths. This file defines the Teichmüller
space `T(S)` of the isotopy classes of these metrics on a surface of finite type, with punctures,
where the closed surfaces of `Hyperbolic.TeichmullerSpace` are marked by homotopy equivalences.

## Main definitions

* `CompleteTeichmullerSpace S`: the complete hyperbolic structures of dimension 2 on `S`, two of
  them identified when an isometry between them is isotopic to the identity of `S`.
* `CompleteTeichmullerSpace.mk s hs`: the class of a complete hyperbolic structure.
-/

universe u

/-- **The Teichmüller space** `T(S)`: the set of isotopy classes of complete hyperbolic metrics on
the surface `S`. Two complete hyperbolic structures `s` and `t` on `S` are identified when a
homeomorphism `h` of `S` that is isotopic to the identity is an isometry from `s` to `t`, that is,
when `s` is the pullback of `t` by `h`.

See more: bonahon-liu-quantum-teichmuller-representations p.2; bonahon-liu-quantum-teichmuller-representations p.2
Convention: curvature `-1` metrics by atlases into the hyperbolic plane, complete for the path distance; diffeomorphisms and isotopies topological (isometries are then smooth in charts); any space `S` (source: genus `g`, `p ≥ 1` punctures, `2g - 2 + p > 0`), `T(S)` empty without such a structure of dimension 2. -/
def CompleteTeichmullerSpace (S : Type u) [TopologicalSpace S] : Type u :=
  Quot fun s t : {s : Hyperbolic.ManifoldStructure 2 S // CompleteSpace s.Metrized} =>
    ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ s.1.IsIsometry t.1 h

/-- The point of the Teichmüller space given by a complete hyperbolic structure on the surface. -/
def CompleteTeichmullerSpace.mk {S : Type u} [TopologicalSpace S]
    (s : Hyperbolic.ManifoldStructure 2 S) (hs : CompleteSpace s.Metrized) :
    CompleteTeichmullerSpace S :=
  Quot.mk _ ⟨s, hs⟩
