/-
Tests for the quarter turn of a half-translation structure.
-/
import Canon.Published2.HalfTranslation.QuarterTurn
import Canon.Published2.HalfTranslation.Leaf.Sanity

/-!
# Tests for the quarter turn

The quarter turn exchanges the horizontal and the vertical segments, and a second one gives the
natural parameters back.
-/

namespace Published2.HalfTranslation.QuarterTurnSanity

open Filter Set Complex
open Links.HalfTranslation (plane)
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The horizontal segments of the turned structure are the vertical ones of the first. -/
theorem isHorizontal_rotate_iff (F : FlatStructure X) {J : Set ℝ} {γ : ℝ → X} :
    F.rotate.IsHorizontal J γ ↔ F.IsVertical J γ := by
  constructor
  · intro h t ht
    obtain ⟨_, ⟨e, he, rfl⟩, σ, c, h⟩ := h t ht
    refine ⟨e, he, -σ, -I * c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    have hs : I * e (γ s) = ((σ : ℤ) : ℂ) * s + c := hs.2
    push_cast
    linear_combination -I * hs + e (γ s) * I_mul_I
  · intro h t ht
    obtain ⟨e, he, σ, c, h⟩ := h t ht
    refine ⟨_, mem_image_of_mem _ he, -σ, I * c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    show I * e (γ s) = _
    rw [hs.2]
    push_cast
    linear_combination ((σ : ℤ) : ℂ) * s * I_mul_I

/-- The vertical segments of the turned structure are the horizontal ones of the first. -/
theorem isVertical_rotate_iff (F : FlatStructure X) {J : Set ℝ} {γ : ℝ → X} :
    F.rotate.IsVertical J γ ↔ F.IsHorizontal J γ := by
  constructor
  · intro h t ht
    obtain ⟨_, ⟨e, he, rfl⟩, σ, c, h⟩ := h t ht
    refine ⟨e, he, σ, -I * c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    have hs : I * e (γ s) = ((σ : ℤ) : ℂ) * (s * I) + c := hs.2
    linear_combination -I * hs + (e (γ s) - ((σ : ℤ) : ℂ) * s) * I_mul_I
  · intro h t ht
    obtain ⟨e, he, σ, c, h⟩ := h t ht
    refine ⟨_, mem_image_of_mem _ he, σ, I * c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    show I * e (γ s) = _
    rw [hs.2]
    ring

/-- After two quarter turns the natural parameters are those of the first structure. -/
theorem isNaturalParameter_rotate_rotate (F : FlatStructure X) {D : Set ℂ} {f : ℂ → X} :
    F.rotate.rotate.IsNaturalParameter D f ↔ F.IsNaturalParameter D f := by
  constructor
  · intro h t ht
    obtain ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, σ, c, h⟩ := h t ht
    refine ⟨e, he, -σ, -c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    have hs : I * (I * e (f s)) = ((σ : ℤ) : ℂ) * s + c := hs.2
    push_cast
    linear_combination -hs + e (f s) * I_mul_I
  · intro h t ht
    obtain ⟨e, he, σ, c, h⟩ := h t ht
    refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ he), -σ, -c, h.mono fun s hs => ⟨hs.1, ?_⟩⟩
    show I * (I * e (f s)) = _
    rw [hs.2]
    push_cast
    linear_combination (((σ : ℤ) : ℂ) * s + c) * I_mul_I

/-- A stretch by `c` is a stretch of the turned structure by `c⁻¹`. -/
theorem isStretch_rotate_iff (F : FlatStructure X) {φ : X ≃ₜ X} {c : ℝ} :
    F.rotate.IsStretch φ c ↔ F.IsStretch φ c⁻¹ := by
  refine and_congr Iff.rfl ⟨fun h e he e' he' x hx hx' => ?_, ?_⟩
  · obtain ⟨σ, b, h⟩ := h _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ he') x hx hx'
    refine ⟨σ, -I * b, h.mono fun w hw => ?_⟩
    have hw : I * e' (φ w) = ((σ : ℤ) : ℂ) * ⟨c * (I * e w).re, c⁻¹ * (I * e w).im⟩ + b := hw
    have h1 : (⟨c⁻¹ * (e w).re, c⁻¹⁻¹ * (e w).im⟩ : ℂ) =
        -I * ⟨c * (I * e w).re, c⁻¹ * (I * e w).im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h1]
    linear_combination -I * hw + e' (φ w) * I_mul_I
  · rintro h _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
    obtain ⟨σ, b, h⟩ := h e he e' he' x hx hx'
    refine ⟨σ, I * b, h.mono fun w hw => ?_⟩
    show I * e' (φ w) = ((σ : ℤ) : ℂ) * ⟨c * (I * e w).re, c⁻¹ * (I * e w).im⟩ + _
    have h1 : (⟨c * (I * e w).re, c⁻¹ * (I * e w).im⟩ : ℂ) =
        I * ⟨c⁻¹ * (e w).re, c⁻¹⁻¹ * (e w).im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h1, hw]
    ring

/-- The horizontal lines of the plane are not horizontal after a quarter turn. -/
theorem not_isHorizontal_rotate_plane :
    ¬ plane.rotate.IsHorizontal univ fun s : ℝ => (s : ℂ) := fun h => by
  obtain ⟨σ, c, h⟩ := LeafSanity.exists_eq_of_isVertical isPreconnected_univ isOpen_univ.preperfect
    ((isHorizontal_rotate_iff _).1 h)
  have h0 := congrArg Complex.re (h 0 (mem_univ _))
  have h1 := congrArg Complex.re (h 1 (mem_univ _))
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h0 h1 <;> linarith

end Published2.HalfTranslation.QuarterTurnSanity
