/-
The invariants of the morphisms of 2Cob^ext.
-/
import Canon.Bordism.OpenClosed.WordCategory
import Canon.Published3.OpenClosed.Invariants
import Canon.Surface.BorderedGenus

/-!
# The invariants of an open-closed cobordism

An open-closed cobordism between two sequences of circles and intervals is a surface. Its black
boundary consists of the circles and intervals of the source and of the target; the rest of its
boundary is free. This file says when a cobordism has given genera, window numbers and a given open
boundary permutation.

* `Published3.OpenClosedInvariants.connected`: the invariants of a connected surface.
* `Published3.OpenClosed.IsBoundaryPermutation`, `Published3.OpenClosed.windows`: the open boundary
  permutation and the windows of a cobordism.
* `Published3.OpenClosed.HasInvariants`: a cobordism has given invariants.
* `Published3.OpenClosed.HomHasInvariants`: the same for a morphism of `2Cob^ext`.
-/

open CompactOrientedCurve

noncomputable section

namespace Published3

/-- The **invariants of a connected open-closed surface** whose black boundary has the circles `C`
and the intervals `I`: its open boundary permutation `σ`, its number `k` of windows and its genus
`g`. The normal form of a connected cobordism depends on these only.

See more: lauda-pfeiffer-open-closed-strings p.17 ; lauda-pfeiffer-open-closed-strings p.26 -/
def OpenClosedInvariants.connected (C : Type*) {I : Type*} [Finite C] [Finite I] (σ : Equiv.Perm I)
    (k g : ℕ) : OpenClosedInvariants C I where
  Component := Unit
  circleComponent _ := ()
  intervalComponent _ := ()
  next := σ
  intervalComponent_next _ := rfl
  windows _ := k
  genus _ := g

namespace OpenClosed

/-- The circles of a sequence: the places of its entries `0`. -/
abbrev Circles (v : OpenClosedWord) : Type := {i : Fin v.seq.length // v.seq.get i = 0}

/-- The intervals of a sequence: the places of its entries `1`. -/
abbrev Intervals (v : OpenClosedWord) : Type := {i : Fin v.seq.length // v.seq.get i = 1}

/-- The point `x` of the circle at the place `i` of a sequence. -/
def circlePoint : ∀ (l : List (Fin 2)) (i : Fin l.length), l.get i = 0 → circle.carrier →
    (ofSeq l).carrier
  | 0 :: _, ⟨0, _⟩, _, x => Sum.inl x
  | 1 :: _, ⟨0, _⟩, hi, _ => absurd hi (by simp)
  | _ :: l, ⟨i + 1, h⟩, hi, x => Sum.inr (circlePoint l ⟨i, Nat.lt_of_succ_lt_succ h⟩ hi x)

/-- The point `x` of the interval at the place `i` of a sequence. -/
def intervalPoint : ∀ (l : List (Fin 2)) (i : Fin l.length), l.get i = 1 → interval.carrier →
    (ofSeq l).carrier
  | 1 :: _, ⟨0, _⟩, _, x => Sum.inl x
  | 0 :: _, ⟨0, _⟩, hi, _ => absurd hi (by simp)
  | _ :: l, ⟨i + 1, h⟩, hi, x => Sum.inr (intervalPoint l ⟨i, Nat.lt_of_succ_lt_succ h⟩ hi x)

variable {v w : OpenClosedWord} (W : OpenClosedBordism v.toCurve w.toCurve)

/-- The circles of the black boundary of a cobordism: those of its source and those of its target.
-/
def circleMap : Circles v ⊕ Circles w → circle.carrier → W.carrier
  | Sum.inl i, x => W.inEnd (circlePoint v.seq i.1 i.2 x)
  | Sum.inr j, x => W.outEnd (circlePoint w.seq j.1 j.2 x)

/-- The intervals of the black boundary of a cobordism, those of its source and those of its target.
Each is run through in the direction which the orientation of the surface gives to its boundary:
this is the direction of the interval for the target, and the opposite one for the source. -/
def intervalMap : Intervals v ⊕ Intervals w → unitInterval → W.carrier
  | Sum.inl i, t => W.inEnd (intervalPoint v.seq i.1 i.2 (unitInterval.symm t))
  | Sum.inr j, t => W.outEnd (intervalPoint w.seq j.1 j.2 t)

/-- `σ` is the **open boundary permutation** of the cobordism `W`: in the direction of the boundary,
the end of an interval `i` and the beginning of the interval `σ i` are joined by an arc of the free
boundary.

See more: lauda-pfeiffer-open-closed-strings p.17 -/
def IsBoundaryPermutation (σ : Equiv.Perm (Intervals v ⊕ Intervals w)) : Prop :=
  ∀ i, intervalMap W (σ i) 0 ∈ connectedComponentIn W.freeBoundary (intervalMap W i 1)

/-- The **windows** of a cobordism: the components of its free boundary which are circles.

See more: lauda-pfeiffer-open-closed-strings p.17 -/
def windows : Set (Set W.carrier) :=
  {C | (∃ p ∈ W.freeBoundary, C = connectedComponentIn W.freeBoundary p) ∧ Nonempty (C ≃ₜ Circle)}

/-- The cobordism `W` **has the invariants** `S`: its open boundary permutation is the one of `S`,
and a bijection between its components and those of `S` respects the components of the circles and
intervals of the black boundary, the numbers of windows and the genera.

See more: lauda-pfeiffer-open-closed-strings p.17 ; lauda-pfeiffer-open-closed-strings p.26
Convention: the circles and intervals of the source come before those of the target; the invariants of a surface that is not connected are those of its components. -/
def HasInvariants
    (S : OpenClosedInvariants (Circles v ⊕ Circles w) (Intervals v ⊕ Intervals w)) : Prop :=
  IsBoundaryPermutation W S.next ∧
    ∃ e : ConnectedComponents W.carrier ≃ S.Component,
      (∀ i x, e (.mk (circleMap W i x)) = S.circleComponent i) ∧
      (∀ i t, e (.mk (intervalMap W i t)) = S.intervalComponent i) ∧
      ∀ p, {C ∈ windows W | C ⊆ connectedComponent p}.ncard = S.windows (e (.mk p)) ∧
        Surface.borderedGenus (connectedComponent p) = S.genus (e (.mk p))

/-- The morphism `f` of `2Cob^ext`, a class of cobordisms, **has the invariants** `S`: one of the
cobordisms of the class has them, and hence all.

See more: lauda-pfeiffer-open-closed-strings p.17 -/
def HomHasInvariants (f : v ⟶ w)
    (S : OpenClosedInvariants (Circles v ⊕ Circles w) (Intervals v ⊕ Intervals w)) : Prop :=
  ∃ W : OpenClosedBordism v.toCurve w.toCurve,
    OpenClosedWord.forget.map f = OpenClosedBordism.Hom.mk W ∧ HasInvariants W S

end OpenClosed

end Published3
