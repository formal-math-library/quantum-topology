import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.CrossingFree
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap

/-!
# Embedded diagrams span the stated tangles with regular shadows

The spanning sets of the algebra of Bonahon and Wong map onto spanning sets of the stated skein
algebra.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.mk_mem_span_embeddedClasses`
* `Canon.Skein.StatedSkeinAlgebra.mk_mem_span_loopFreeClasses`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.StatedSkeinAlgebra

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {R : Type*} [CommRing R]

/-- What is spanned in the algebra of Bonahon and Wong is spanned in the stated skein algebra. -/
theorem mk_mem_span_of_bw {o : ManifoldOrientation (𝓡∂ 2) F} {u : Rˣ} {α : StatedTangle F}
    {s : Set (StatedTangle F)} {t : Set (StatedSkeinAlgebra o u)}
    (h : BWStatedSkein.mk o (u ^ 2) α ∈ Submodule.span R (BWStatedSkein.mk o (u ^ 2) '' s))
    (ht : mk o u '' s ⊆ t) : mk o u α ∈ Submodule.span R t := by
  have h' := Submodule.apply_mem_span_image_of_mem_span
    ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (ofBWStatedSkein o u).toLinearMap) h
  rw [image_image] at h'
  exact Submodule.span_mono ht h'

/-- The classes of the embedded diagrams with given signed ends. -/
def embeddedClasses (o : ManifoldOrientation (𝓡∂ 2) F) (u : Rˣ)
    (E : Set ((F × ℝ) × ℤˣ)) : Set (StatedSkeinAlgebra o u) :=
  {x | ∃ β : StatedTangle F,
    β.toTangle.IsEmbeddedDiagram ∧ β.statedEnds = E ∧ x = mk o u β}

/-- A stated tangle with regular shadow is a combination of embedded diagrams with its signed
ends. -/
theorem mk_mem_span_embeddedClasses [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) (u : Rˣ)
    {α : StatedTangle F} (hα : α.toTangle.IsRegular) :
    mk o u α ∈ Submodule.span R (embeddedClasses o u α.statedEnds) :=
  mk_mem_span_of_bw (s := {β | β.toTangle.IsEmbeddedDiagram ∧ β.statedEnds = α.statedEnds})
    (Submodule.span_mono (by rintro _ ⟨β, hd, hE, rfl⟩; exact ⟨β, ⟨hd, hE⟩, rfl⟩)
      (BWStatedSkein.mk_mem_span_embeddedClasses o (u ^ 2) hα))
    (by rintro _ ⟨β, ⟨hd, hE⟩, rfl⟩; exact ⟨β, hd, hE, rfl⟩)

end Surface

variable {S : MarkedSurface} {R : Type*} [CommRing R] (u : Rˣ)

/-- The classes of the embedded diagrams without trivial loops with given signed ends. -/
def loopFreeClasses (E : Set ((S.punctured × ℝ) × ℤˣ)) :
    Set (StatedSkeinAlgebra S.puncturedOrientation u) :=
  {x | ∃ β : StatedTangle S.punctured, β.toTangle.IsEmbeddedDiagram ∧
    (∀ i, ¬β.toTangle.IsTrivialLoop i) ∧ β.statedEnds = E ∧
      x = mk S.puncturedOrientation u β}

/-- What is spanned by loop-free diagrams in the algebra of Bonahon and Wong is spanned by them in
the stated skein algebra. -/
theorem mk_mem_span_loopFreeClasses_of_bw {α : StatedTangle S.punctured}
    {E : Set ((S.punctured × ℝ) × ℤˣ)}
    (h : BWStatedSkein.mk S.puncturedOrientation (u ^ 2) α ∈
      Submodule.span R (BWStatedSkein.loopFreeClasses (u ^ 2) E)) :
    mk S.puncturedOrientation u α ∈ Submodule.span R (loopFreeClasses u E) :=
  mk_mem_span_of_bw (s := {β | β.toTangle.IsEmbeddedDiagram ∧
      (∀ i, ¬β.toTangle.IsTrivialLoop i) ∧ β.statedEnds = E})
    (Submodule.span_mono (by rintro _ ⟨β, hd, hl, hE, rfl⟩; exact ⟨β, ⟨hd, hl, hE⟩, rfl⟩) h)
    (by rintro _ ⟨β, ⟨hd, hl, hE⟩, rfl⟩; exact ⟨β, hd, hl, hE, rfl⟩)

/-- An embedded diagram is a combination of embedded diagrams without trivial loops with its
signed ends. -/
theorem mk_mem_span_loopFreeClasses_of_isEmbeddedDiagram {α : StatedTangle S.punctured}
    (hd : α.toTangle.IsEmbeddedDiagram) :
    mk S.puncturedOrientation u α ∈ Submodule.span R (loopFreeClasses u α.statedEnds) :=
  mk_mem_span_loopFreeClasses_of_bw u
    (BWStatedSkein.mk_mem_span_loopFreeClasses_of_isEmbeddedDiagram (u ^ 2) hd)

/-- A stated tangle with regular shadow is a combination of embedded diagrams without trivial
loops with its signed ends. -/
theorem mk_mem_span_loopFreeClasses {α : StatedTangle S.punctured} (hα : α.toTangle.IsRegular) :
    mk S.puncturedOrientation u α ∈ Submodule.span R (loopFreeClasses u α.statedEnds) :=
  mk_mem_span_loopFreeClasses_of_bw u (BWStatedSkein.mk_mem_span_loopFreeClasses (u ^ 2) hα)

end Canon.Skein.StatedSkeinAlgebra

end
