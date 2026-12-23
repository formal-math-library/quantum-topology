import Canon.Published2.Handle.Cocore
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests of the cocore of a handle

* The cocore of the standard 2-handle of dimension four is the disc of the last two coordinates.
* The cocore of an embedded handle meets its core in one point, the centre, and it meets the
  attaching region `Sⁱ⁻¹ × Bᵈ⁻ⁱ` nowhere.
-/

namespace Published2.Handle.CocoreTest

open Metric Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {φ : E × F → X} {r : ℝ}

/-- The cocore is the image of the second ball. -/
theorem cocore_eq_image : cocore φ r = (fun y => φ (0, y)) '' closedBall 0 r := by
  ext x
  constructor
  · rintro ⟨⟨a, y⟩, ⟨rfl, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(0, y), ⟨rfl, hy⟩, rfl⟩

/-- The cocore of the standard 2-handle of dimension four. -/
theorem cocore_id (x y : EuclideanSpace ℝ (Fin 2)) :
    (x, y) ∈ cocore (id : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _) 1 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
  rw [cocore, image_id, mem_prod, mem_singleton_iff, mem_closedBall_zero_iff,
    EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨h, hy⟩
    have h' : x = 0 := h
    exact ⟨by simp [h'], by simp [h'], hy⟩
  · rintro ⟨h0, h1, hy⟩
    refine ⟨?_, hy⟩
    change x = 0
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- The cocore of an embedded handle meets the core in the centre alone. -/
theorem core_inter_cocore (hφ : Function.Injective φ) {s : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    φ '' (closedBall 0 s ×ˢ {0}) ∩ cocore φ r = {φ (0, 0)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩, ⟨⟨a', b'⟩, ⟨ha', _⟩, h⟩⟩
    have hb0 : b = 0 := hb
    have ha0 : a' = 0 := ha'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hφ h)
    simp_all
  · rintro _ rfl
    exact ⟨⟨(0, 0), ⟨mem_closedBall_self hs, rfl⟩, rfl⟩,
      ⟨(0, 0), ⟨rfl, mem_closedBall_self hr⟩, rfl⟩⟩

/-- The cocore of an embedded handle does not meet the attaching region. -/
theorem disjoint_attaching_cocore (hφ : Function.Injective φ) {s : ℝ} (hs : 0 < s) :
    Disjoint (φ '' (sphere 0 s ×ˢ closedBall 0 r)) (cocore φ r) := by
  rw [cocore, disjoint_image_iff hφ]
  refine disjoint_left.2 ?_
  rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨ha', _⟩
  have h0 : a = 0 := ha'
  have h1 : ‖a‖ = s := mem_sphere_zero_iff_norm.1 ha
  rw [h0, norm_zero] at h1
  exact hs.ne h1

end Published2.Handle.CocoreTest
