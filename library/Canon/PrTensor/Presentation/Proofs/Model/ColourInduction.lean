import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Splitting off the largest point of a subset

How the parts of a splitting of a finite set of colours meet and regroup; the inductions over level
diagrams remove one colour at a time.
-/

namespace BraidedDualizability.TensModel

open Canon

variable {m : ℕ} {T T' U U' V W W' TU UV : Fin m → Bool}

namespace IsColourSum

/-- A point of the first part lies in the whole. -/
theorem apply_left (s : IsColourSum T U W) {x : Fin m} (h : T x = true) : W x = true := by
  rw [(s x).2, h, Bool.true_or]

/-- A point of the second part lies in the whole. -/
theorem apply_right (s : IsColourSum T U W) {x : Fin m} (h : U x = true) : W x = true :=
  s.symm.apply_left h

/-- A point outside the whole lies outside both parts. -/
theorem apply_eq_false (s : IsColourSum T U W) {x : Fin m} (h : W x = false) :
    T x = false ∧ U x = false := by
  rwa [(s x).2, Bool.or_eq_false_iff] at h

/-- The two parts share no point. -/
theorem apply_disjoint (s : IsColourSum T U W) {x : Fin m} (h : T x = true) : U x = false := by
  simpa [h] using (s x).1

/-- A point of the whole lies in one of the parts. -/
theorem apply_or (s : IsColourSum T U W) {x : Fin m} (h : W x = true) :
    T x = true ∨ U x = true := by
  simpa [(s x).2] using h

/-- The complement in a splitting is determined. -/
theorem right_unique (s : IsColourSum T U W) (s' : IsColourSum T U' W) : U = U' :=
  funext fun x ↦ by
    obtain ⟨a, b⟩ := s x
    obtain ⟨a', b'⟩ := s' x
    revert a b a' b'
    cases T x <;> cases U x <;> cases U' x <;> cases W x <;> simp

/-- The union in a splitting is determined. -/
theorem total_unique (s : IsColourSum T U W) (s' : IsColourSum T U W') : W = W' :=
  funext fun x ↦ (s x).2.trans (s' x).2.symm

/-- A colour split in three regroups around its middle part. -/
theorem exists_middle (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W) :
    ∃ TV, IsColourSum T V TV ∧ IsColourSum U TV W := by
  refine ⟨fun x ↦ T x || V x, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  · obtain ⟨a, b⟩ := h₁ x
    obtain ⟨c, d⟩ := h₂ x
    cases hT : T x <;> cases hU : U x <;> cases hV : V x <;> simp_all

/-- A colour split in three regroups from the left. -/
theorem exists_right (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W) :
    ∃ UV, IsColourSum U V UV ∧ IsColourSum T UV W := by
  refine ⟨fun x ↦ U x || V x, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  · obtain ⟨a, b⟩ := h₁ x
    obtain ⟨c, d⟩ := h₂ x
    cases hT : T x <;> cases hU : U x <;> cases hV : V x <;> simp_all

/-- A subset split off from a part is split off from the whole. -/
theorem exists_left (h₁ : IsColourSum T T' U) (h₂ : IsColourSum U V W) :
    ∃ W', IsColourSum T' V W' ∧ IsColourSum T W' W :=
  h₁.exists_right h₂

/-- The first part of the complement regroups with a part split off. -/
theorem exists_left' (h₁ : IsColourSum V TU W) (h₂ : IsColourSum T U TU) :
    ∃ VT, IsColourSum V T VT ∧ IsColourSum VT U W := by
  refine ⟨fun x ↦ V x || T x, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  · obtain ⟨a, b⟩ := h₁ x
    obtain ⟨c, d⟩ := h₂ x
    cases hT : T x <;> cases hU : U x <;> cases hV : V x <;> simp_all

end IsColourSum

variable (single : Fin m → Fin m → Bool)

/-- Subsets given by their one point. -/
def IsSingleColour : Prop := ∀ a x, single a x = true ↔ x = a

variable {single} (hs : IsSingleColour single)
include hs

/-- The subset of a point holds it. -/
theorem IsSingleColour.apply_self (a : Fin m) : single a a = true := (hs a a).2 rfl

/-- Different points give different subsets. -/
theorem IsSingleColour.injective : Function.Injective single := fun a b e ↦
  (hs b a).1 ((congrFun e a).symm.trans (hs.apply_self a))

/-- The subset of a point is not empty. -/
theorem IsSingleColour.not_isColourEmpty (a : Fin m) : ¬ IsColourEmpty (single a) := fun e ↦
  Bool.noConfusion ((hs.apply_self a).symm.trans (e a))

/-- A point of a subset splits off. -/
theorem IsSingleColour.exists_rest {S : Fin m → Bool} {a : Fin m} (h : S a = true) :
    ∃ S', IsColourSum (single a) S' S ∧ S' a = false := by
  refine ⟨fun x ↦ S x && !single a x, fun x ↦ ?_, by simp [hs.apply_self]⟩
  cases e : single a x
  · simp [e]
  · obtain rfl := (hs a x).1 e
    simp [h, e]

end BraidedDualizability.TensModel
