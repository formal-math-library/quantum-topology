/-
Bigons between two curves on a surface.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Bigons

Two curves on a surface that cross more often than they have to bound a bigon: an embedded disc
whose boundary consists of an arc of the one curve and an arc of the other.

## Main definitions

* `Published2.Bigon.IsBigon A B D`: the disc `D` is a bigon between the curves `A` and `B`.
* `Published2.Bigon.FormBigon A B`: some bigon between the curves `A` and `B` has its interior off
  both curves.

The closed disc is the unit disc of `ℂ`; its boundary circle consists of the upper half circle and
the lower half circle, two arcs with the common ends `1` and `-1`.
-/

open Topology

namespace Published2.Bigon

variable {X : Type*} [TopologicalSpace X]

/-- The subset `D` of the surface `X` is a *bigon*, or digon, between the curves `A` and `B`: an
embedded closed disc whose boundary circle is the union of an arc that lies in `A` and an arc that
lies in `B`.  The two arcs have common ends, the corners of the bigon, which are points of both
curves.

See more: frohman-kb-structure p.5
See more: bigelow-braid-groups-linear p.9
Convention: the interior of the disc may meet the curves; stated for any two subsets of a space, which need be neither transverse nor one-dimensional. -/
def IsBigon (A B D : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ Set.range f = D ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (0 ≤ (z : ℂ).im → f z ∈ A) ∧ ((z : ℂ).im ≤ 0 → f z ∈ B)

/-- The curves `A` and `B` on the surface `X` *form a bigon*: there is an embedded closed disc with
interior in the complement of the two curves, whose boundary circle is the union of an arc of `A`
and an arc of `B` that meet in their ends only.  So the points of the disc on `A` are those of the
first arc, and the points on `B` those of the second.

See more: hpw-slim-unicorns-uniform p.2
Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 6.3.7; Massuyeau,
Lectures on mapping class groups, braid groups and formality, Lemma 1.11; Friedl, Algebraic topology
I-VI
Convention: the first arc meets `B` at the two corners only, and the second one meets `A` there only, which is automatic for transverse curves. -/
def FormBigon (A B : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1,
      (f z ∈ A ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im) ∧ (f z ∈ B ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0)

end Published2.Bigon
