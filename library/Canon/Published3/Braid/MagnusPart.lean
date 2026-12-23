/-
The Magnus expansion of pure braids, degree by degree.
-/
import Canon.Algebra.AugmentationIdeal
import Canon.Braid.Magnus
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The degree-`n` part of the Magnus expansion of pure braids

Let `J` be the augmentation ideal of the group algebra of the pure braid group on `m` strands.  The
Magnus expansion turns an element of `J ^ n` into a series of horizontal chord diagrams that begins
with the diagrams with `n` chords.  These first terms are the degree-`n` part.

## Main definitions

* `Published3.magnusPart R m n`: the degree-`n` part, a linear map from `J ^ n` to the horizontal
  chord diagrams with `n` chords on `m` strands.
-/

namespace Published3

open Braid ChordDiagram MonoidAlgebra

/-- The **degree-`n` part of the Magnus expansion** of pure braids on `m` strands.  It is defined on
the `n`-th power `J ^ n` of the augmentation ideal of the group algebra of the pure braid group,
which is spanned by the singular pure braids with `n` double points.  A combination `∑ a β` of pure
braids goes to the combination `∑ a M_n(β)`, where `M_n(β)` are the terms with `n` chords in the
Magnus expansion of `β`.

See more: cdm-vassiliev-book p.356
See more: cdm-vassiliev-book p.364
Convention: this is the map `M_k` of p.356, written there for free groups, formed with the Magnus expansion of pure braids of p.364; coefficients lie in any commutative ring `R`, not only in the integers. -/
noncomputable def magnusPart (R : Type*) [CommRing R] (m n : ℕ) :
    ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R) →ₗ[R]
      ↥(HorizontalAlgebra.gradedPart R m n) :=
  Finsupp.linearCombination R
      (fun β => (⟨GradedCompletion.component _ n (magnus R m β),
        GradedCompletion.component_mem n _⟩ : ↥(HorizontalAlgebra.gradedPart R m n))) ∘ₗ
    (coeffLinearEquiv R).toLinearMap ∘ₗ Submodule.subtype _

end Published3
