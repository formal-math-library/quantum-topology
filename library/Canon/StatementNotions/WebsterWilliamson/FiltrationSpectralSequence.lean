/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/SpectralObject/HasSpectralSequence.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
-/
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence

/-!
# The spectral sequence of a filtered object of a triangulated category

A filtration of an object of a triangulated category is given by all quotients `W j / W i` of its
steps, with functorial distinguished triangles. This is a spectral object. A homological functor
sends it to a spectral object of an abelian category, and so to a spectral sequence.

## Main definitions

* `CategoryTheory.Triangulated.SpectralObject.quotient`, `graded`: the quotient `W j / W i` of two
  steps, and the graded piece `W i / W (i - 1)`.
* `CategoryTheory.Abelian.SpectralObject.coreE₁`: the indices of the spectral sequence of an
  increasing filtration, with the first page `E₁ ^ (p, q) = H ^ (p + q) (W (-p) / W (-p - 1))`.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows

noncomputable section

namespace CategoryTheory

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

namespace Triangulated.SpectralObject

/-- The quotient `W j / W i` of two steps of a filtration. -/
def quotient {ι : Type*} [Preorder ι] (W : SpectralObject C ι) {i j : ι} (h : i ≤ j) : C :=
  W.ω₁.obj (mk₁ (homOfLE h))

/-- The graded piece `W i / W (i - 1)` of a filtration. -/
def graded (W : SpectralObject C EInt) (i : ℤ) : C :=
  W.quotient (WithBotTop.coe_le_coe.2 (sub_one_lt i).le)

end Triangulated.SpectralObject

namespace Abelian.SpectralObject

/-- The indices of the spectral sequence of an increasing filtration `W`. On the page `r` the object at
`(p, q)` is the homology of the sequence
`H ^ (n - 1) (W (-p + r - 1) / W (-p)) → H ^ n (W (-p) / W (-p - 1)) → H ^ (n + 1) (W (-p - 1) / W (-p - r))`
with `n = p + q`. -/
def coreE₁ : SpectralSequenceDataCore EInt (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq _ := (-pq.1 - r : ℤ)
  i₁ pq := (-pq.1 - 1 : ℤ)
  i₂ pq := (-pq.1 : ℤ)
  i₃ r pq _ := (-pq.1 + r - 1 : ℤ)
  le₀₁ r pq hr := by simp; lia
  le₁₂ pq := by simp
  le₂₃ r pq hr := by simp; lia
  hc := by rintro r pq _ rfl _; dsimp; lia
  hc₀₂ := by rintro r pq _ rfl _; exact congrArg WithBotTop.coe (by dsimp; lia)
  hc₁₃ := by rintro r pq _ rfl _; exact congrArg WithBotTop.coe (by dsimp; lia)
  antitone_i₀ r r' pq hr hrr' := by simp; lia
  monotone_i₃ r r' pq hr hrr' := by simp; lia
  i₀_prev := by rintro r r' pq _ rfl _ _; exact congrArg WithBotTop.coe (by dsimp; lia)
  i₃_next := by rintro r r' pq _ rfl _ _; exact congrArg WithBotTop.coe (by dsimp; lia)

instance (X : Abelian.SpectralObject A EInt) : X.HasSpectralSequence coreE₁ where
  isZero_H_obj_mk₁_i₀_le _ _ _ h _ _ _ _ := (h _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq h _ _ _ _ := (h (pq - (r, 1 - r)) (by simp)).elim

end Abelian.SpectralObject

end CategoryTheory
