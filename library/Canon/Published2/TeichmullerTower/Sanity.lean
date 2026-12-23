/-
Tests for the levels of the Teichmüller tower.
-/
import Canon.Published2.TeichmullerTower
import Canon.Surface.Basic.Sanity

/-!
# Tests for the Teichmüller tower

The surfaces of the first levels: the sphere with three punctures stands at level zero, the sphere
with four punctures and the torus with one at level one, the sphere with five and the torus with two
at level two, the closed surface of genus two at level three.  The plane and the torus are not
stable and stand at no level.
-/

namespace Published2.TeichmullerTowerSanity

open Published2.TeichmullerTower Surface

variable {S : Type*} [TopologicalSpace S]

/-- Property. The level of a surface can be read from its genus and the number of its punctures. -/
theorem hasLevelLE_iff {g n k : ℕ} (h : IsOfType S g 0 n) :
    HasLevelLE S k ↔ 2 < 2 * g + n ∧ 3 * g + n ≤ k + 3 := by
  constructor
  · rintro ⟨g', n', h1, h2, h'⟩
    obtain ⟨rfl, -, rfl⟩ := h.type_unique h'
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g, n, h1, h2, h⟩

/-- Value. The bottom of the tower is the sphere with three punctures. -/
theorem hasLevelLE_zero : HasLevelLE S 0 ↔ IsOfType S 0 0 3 := by
  constructor
  · rintro ⟨g, n, h1, h2, h⟩
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    exact h
  · intro h
    exact ⟨0, 3, by norm_num, by norm_num, h⟩

/-- Value. Up to level one there are three types of surfaces. -/
theorem hasLevelLE_one :
    HasLevelLE S 1 ↔ IsOfType S 0 0 3 ∨ IsOfType S 0 0 4 ∨ IsOfType S 1 0 1 := by
  constructor
  · rintro ⟨g, n, h1, h2, h⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (g = 0 ∧ n = 3) ∨ (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1) := by omega
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]
  · rintro (h | h | h)
    exacts [⟨0, 3, by norm_num, by norm_num, h⟩, ⟨0, 4, by norm_num, by norm_num, h⟩,
      ⟨1, 1, by norm_num, by norm_num, h⟩]

/-- Value. At level two the sphere with five punctures and the torus with two are added. -/
theorem hasLevelLE_two :
    HasLevelLE S 2 ↔ HasLevelLE S 1 ∨ IsOfType S 0 0 5 ∨ IsOfType S 1 0 2 := by
  constructor
  · rintro ⟨g, n, h1, h2, h⟩
    obtain h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        3 * g + n ≤ 4 ∨ (g = 0 ∧ n = 5) ∨ (g = 1 ∧ n = 2) := by omega
    exacts [.inl ⟨g, n, h1, h3, h⟩, .inr (.inl h), .inr (.inr h)]
  · rintro (⟨g, n, h1, h2, h⟩ | h | h)
    exacts [⟨g, n, h1, h2.trans (by norm_num), h⟩, ⟨0, 5, by norm_num, by norm_num, h⟩,
      ⟨1, 2, by norm_num, by norm_num, h⟩]

/-- Example. The sphere with three punctures stands at level zero. -/
theorem hasLevelLE_punctured_sphere {V : Finset (standard 0)} (hV : V.card = 3) :
    HasLevelLE {x : standard 0 // x ∉ V} 0 := by
  have h := (isOfType_standard_iff.2 rfl : IsOfType (standard 0) 0 0 0).compl_finset_of_closed V
  rw [hV] at h
  exact hasLevelLE_zero.2 h

/-- Example. The torus with one puncture stands at level one and not below. -/
theorem hasLevelLE_punctured_torus (x : Circle × Circle) (k : ℕ) :
    HasLevelLE {y : Circle × Circle // y ≠ x} k ↔ 1 ≤ k := by
  rw [hasLevelLE_iff (BasicSanity.isOfType_punctured_torus x)]
  omega

/-- Example. The closed surface of genus two stands at level three and not below. -/
theorem hasLevelLE_standard_two (k : ℕ) : HasLevelLE (standard 2) k ↔ 3 ≤ k := by
  rw [hasLevelLE_iff (isOfType_standard_iff.2 rfl)]
  omega

/-- Non-example. The torus without punctures is not stable and stands at no level. -/
theorem not_hasLevelLE_torus (k : ℕ) : ¬ HasLevelLE (Circle × Circle) k := by
  rw [hasLevelLE_iff BasicSanity.isOfType_torus]
  omega

/-- Non-example. The plane, a sphere with one puncture, is not stable and stands at no level. -/
theorem not_hasLevelLE_plane (k : ℕ) : ¬ HasLevelLE (EuclideanSpace ℝ (Fin 2)) k := by
  rw [hasLevelLE_iff BasicSanity.isOfType_plane]
  omega

end Published2.TeichmullerTowerSanity
