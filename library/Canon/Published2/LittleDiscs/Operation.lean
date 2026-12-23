/-
The operations of the little discs operad with several discs at the target, with or without frames.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Disk

/-!
# The space of operations of the little discs operad

An operation of the little discs operad, in the form that has several discs at its target, places
round discs into unit discs: every disc of the source is either forgotten or embedded in one of the
discs of the target, and the images do not overlap.  A disc is embedded by a dilation and a
translation; in the framed little discs operad it is turned before by an element of a group `G` of
rotations.

## Main definition

* `Published2.LittleDiscs.Operation E G S T`: the space of operations from the discs indexed by `S`
  to the discs indexed by `T`.
-/

namespace Published2.LittleDiscs

open Operad

/-- The space of *operations of the little discs operad* of `E`, with frames in `G`, from the discs
indexed by `S` to the discs indexed by `T`; these are the morphisms of its category of operators.

An operation sends every `s` in `S` to the base point `none` or to an element of `T` together with
an embedding `v ↦ a (g v) + b` of the unit ball of `E` in itself, given by a little disc, with the
radius `a` and the centre `b`, and a frame `g` in the group `G`, which acts on `E` by linear
isometries.  Two discs that are embedded in the same disc have disjoint interiors.

For the trivial group this is the little discs operad, for the rotations of `ℝ^n` the *framed little
discs operad*.

See more: lurie-ha p.932
See more: loday-vallette-algebraic-operads p.136
See more: loday-vallette-algebraic-operads p.449
Convention: `S` and `T` are any index sets, in the sources finite ones; the frame is stored as an element of `G`, so that the operad is the semidirect product of the little discs with `G`. -/
@[ext]
structure Operation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G S T : Type*) where
  /-- Where a disc of the source goes: to the base point `none`, or to a disc of the target, in
  which it is embedded by a little disc and a frame. -/
  slot : S → Option (T × LittleDisk E × G)
  /-- Two discs in the same disc of the target do not overlap. -/
  apart : ∀ s s' t d d', s ≠ s' → slot s = some (t, d) → slot s' = some (t, d') → d.1.Apart d'.1

namespace Operation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G S T : Type*}

/-- The space of operations is the disjoint union, over the maps of the index sets, of the spaces of
the discs and frames; in particular the topology of `T` plays no part. -/
instance [TopologicalSpace G] : TopologicalSpace (Operation E G S T) :=
  .induced (fun c s => (c.slot s).elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩ :
    Operation E G S T → S → Unit ⊕ (Σ _ : T, LittleDisk E × G)) inferInstance

end Operation

end Published2.LittleDiscs
