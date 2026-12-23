/-
Composites of Ptolemy maps along sequences of flips.
-/
import Canon.Teichmuller.IdealArc
import Mathlib.Logic.Relation

/-!
# Composites of Ptolemy maps

## Main definitions

* `Teichmuller.IsotopyClass.IsPtolemyComposite a b`: a finite sequence of Ptolemy moves leads
  from the weighted triangulation `a` to `b`.
-/

noncomputable section

namespace Teichmuller.IsotopyClass

universe u

variable {S : Type u} [TopologicalSpace S]

/-- `b` is the image of `a` under a composite of Ptolemy maps along a finite, possibly empty,
sequence of flips.  On weighted ideal triangulations these are the composites of the source; a
weighting of another family of classes has only itself as a composite.

See more: kashaev-quantization-teichmuller p.4
Convention: one relation between weighted families of classes, the restriction to ideal triangulations dropped: off them it is the identity alone, a default outside the source's domain; on them the empty sequence is the identity; that all sequences between two give one map is a theorem, not a part of it. -/
def IsPtolemyComposite (a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) : Prop :=
  Relation.ReflTransGen IsPtolemyMove a b

end Teichmuller.IsotopyClass

end
