import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Simple invariants of stated tangles

Isotopic stated tangles have equally many components and equal signs at corresponding ends. A
function of the classes gives a linear form on their combinations.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

lemma IsIsotopic.exists_endEquiv {α β : StatedTangle F} (h : α.IsIsotopic β) :
    ∃ f : α.End ≃ β.End, ∀ p, β.state (f p) = α.state p := by
  induction h with
  | refl => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f.symm, fun p => by rw [← hf (f.symm p), f.apply_symm_apply]⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨f, hf⟩ := ih₁
    obtain ⟨g, hg⟩ := ih₂
    exact ⟨f.trans g, fun p => (hg (f p)).trans (hf p)⟩
  | rel α β h =>
    obtain ⟨e, r, -, hs⟩ := h
    refine ⟨Equiv.ofBijective (fun p : α.End => ((e p.1, xor (r p.1) p.2) : β.End))
      ⟨fun p q hpq => ?_, fun q => ⟨(e.symm q.1, xor (r (e.symm q.1)) q.2), ?_⟩⟩,
      fun p => hs p.1 p.2⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      have h1' := e.injective h1
      refine Prod.ext h1' ?_
      simp only [h1'] at h2
      cases hb : r q.1 <;> simp_all
    · simp

lemma IsIsotopic.numLoops_eq {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.numLoops = β.numLoops := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel α β h =>
    obtain ⟨e, r, ⟨e', -⟩, -⟩ := h
    exact Fin.equiv_iff_eq.1 ⟨e'⟩

/-- There are neither loops nor arcs. -/
def IsEmptyTangle (α : StatedTangle F) : Prop := α.numLoops = 0 ∧ α.numArcs = 0

lemma IsIsotopic.isEmptyTangle_iff {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.IsEmptyTangle ↔ β.IsEmptyTangle := by
  obtain ⟨f, -⟩ := h.exists_endEquiv
  have hn : α.numArcs = β.numArcs := by
    simpa using Fintype.card_congr f
  simp only [IsEmptyTangle, h.numLoops_eq, hn]

lemma not_isEmptyTangle_of_mem_support {α : StatedTangle F} {x : FramedPoint F}
    (h : x ∈ α.support) : ¬α.IsEmptyTangle := by
  rintro ⟨hl, ha⟩
  simp only [Tangle.support, mem_union, mem_iUnion] at h
  rcases h with ⟨i, -⟩ | ⟨i, -⟩ <;> exact absurd i.isLt (by omega)

end StatedTangle

variable {R : Type*} [CommRing R]

/-- The linear form on combinations of classes with the given value at every class. -/
def classWeight (g : TangleClass F → R) : MonoidAlgebra R (TangleClass F) →ₗ[R] R where
  toFun x := Finsupp.linearCombination R g x.coeff
  map_add' x y := by simp
  map_smul' r x := by simp

lemma classWeight_single (g : TangleClass F → R) (α : TangleClass F) :
    classWeight g (MonoidAlgebra.single α 1) = g α := by
  simp [classWeight, MonoidAlgebra.coeff_single]

open scoped Classical in
/-- The indicator of an isotopy invariant property, as a function of classes. -/
def classIndicator (P : StatedTangle F → Prop) (hP : ∀ α β, α.IsIsotopic β → (P α ↔ P β)) :
    TangleClass F → R :=
  Quotient.lift (fun α => if P α then 1 else 0) fun α β h => if_congr (hP α β h) rfl rfl

lemma classIndicator_of_pos {P : StatedTangle F → Prop}
    {hP : ∀ α β, α.IsIsotopic β → (P α ↔ P β)} {α : StatedTangle F} (h : P α) :
    classIndicator (R := R) P hP (TangleClass.mk α) = 1 := by
  classical
  exact if_pos h

lemma classIndicator_of_neg {P : StatedTangle F → Prop}
    {hP : ∀ α β, α.IsIsotopic β → (P α ↔ P β)} {α : StatedTangle F} (h : ¬P α) :
    classIndicator (R := R) P hP (TangleClass.mk α) = 0 := by
  classical
  exact if_neg h

end Canon.Skein

end
