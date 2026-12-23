/-
Tests for the Euler characteristic of the base of a Seifert fibration.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Descent
import Canon.Published3.Seifert.BaseCharacteristic

/-!
# Tests for the Euler characteristic of the base

* The bases without cone points: the sphere, the projective plane, the torus and the Klein bottle.
* The spheres with three cone points of the orders `2, 3, 5`, of the orders `2, 3, 6` and of the
  orders `2, 3, 7` are spherical, flat and hyperbolic.
* The Euler characteristic does not depend on the order of the exceptional fibres.
* The condition on the invariants in terms of the numbers `α_i` and `β_i`; the fundamental group of
  the base orbifold is infinite, and there are three exceptional fibres at least when it is a
  sphere.
-/

namespace Published3.Seifert.BaseCharacteristicTest

open NormalSurfaces.SeifertClass

/-- The Euler characteristic as a sum over the pairs. -/
theorem baseCharacteristic_eq (I : Manifold3.SeifertSymbol) :
    baseCharacteristic I = 2 - (if I.orientableBase then 2 else 1) * I.genus +
      (I.pairs.map fun p => (p.1 : ℚ)⁻¹ - 1).sum := by
  have h : ∑ i, (((I.pairs.toList.get i).1 : ℚ)⁻¹ - 1) =
      (I.pairs.map fun p => (p.1 : ℚ)⁻¹ - 1).sum := by
    conv_rhs => rw [← I.pairs.coe_toList]
    exact Fin.sum_univ_fun_getElem I.pairs.toList fun p => (p.1 : ℚ)⁻¹ - 1
  rw [baseCharacteristic, orbifoldEulerChar, h]
  cases I.orientableBase <;> simp

/-- The surfaces without cone points. -/
theorem baseCharacteristic_surface (b : ℤ) (g : ℕ) :
    baseCharacteristic ⟨b, true, g, 0⟩ = 2 - 2 * g ∧
      baseCharacteristic ⟨b, false, g, 0⟩ = 2 - g := by
  simp [baseCharacteristic_eq]

/-- The base of the Poincaré sphere is spherical. -/
theorem baseCharacteristic_two_three_five (b : ℤ) :
    baseCharacteristic ⟨b, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ = 1 / 30 := by
  simp [baseCharacteristic_eq]
  norm_num

/-- The sphere with cone points of the orders `2, 3, 6` is flat. -/
theorem baseCharacteristic_two_three_six (b : ℤ) :
    baseCharacteristic ⟨b, true, 0, {(2, 1), (3, 1), (6, 1)}⟩ = 0 := by
  simp [baseCharacteristic_eq]
  norm_num

/-- The sphere with cone points of the orders `2, 3, 7` is hyperbolic. -/
theorem baseCharacteristic_two_three_seven (b : ℤ) :
    baseCharacteristic ⟨b, true, 0, {(2, 1), (3, 1), (7, 1)}⟩ = -1 / 42 := by
  simp [baseCharacteristic_eq]
  norm_num

/-- The invariants over the sphere with cone points of the orders `2, 3, 6`. -/
theorem hasAsphericalBase_two_three_six (b : ℤ) :
    HasAsphericalBase ⟨b, true, 0, {(2, 1), (3, 1), (6, 1)}⟩ := by
  refine ⟨fun x hx => ?_, by simp, (baseCharacteristic_two_three_six b).le⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, isCoprime_one_right⟩

/-- The invariants of the Poincaré sphere do not satisfy the condition. -/
theorem not_hasAsphericalBase_two_three_five (b : ℤ) :
    ¬ HasAsphericalBase ⟨b, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ := fun h => by
  have := h.2.2
  rw [baseCharacteristic_two_three_five] at this
  norm_num at this

/-- Invariants that are not normalised do not satisfy the condition. -/
theorem not_hasAsphericalBase_of_not_normalised (b : ℤ) :
    ¬ HasAsphericalBase ⟨b, true, 1, {(2, 3)}⟩ := fun h => by
  have := (h.1 (2, 3) (by simp)).2.1
  norm_num at this

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The pairs can be taken in any order. -/
theorem baseCharacteristic_pairs (b : ℤ) :
    baseCharacteristic ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩ =
      orbifoldEulerChar ε g 0 α := by
  rw [baseCharacteristic_eq, Multiset.map_map, orbifoldEulerChar]
  change _ + ∑ i, ((α i : ℚ)⁻¹ - 1) = _
  cases ε <;> simp

/-- The condition in terms of the numbers `α_i` and `β_i`. -/
theorem hasAsphericalBase_iff (b : ℤ) :
    HasAsphericalBase ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩ ↔
      LowDimensionalTopology.ClosedFibred.IsAdmissible ε g α β ∧ ∀ i, IsCoprime (α i : ℤ) (β i) := by
  have hsum : baseCharacteristic ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩ ≤ 0 ↔
      ∑ i, (α i : ℚ)⁻¹ + 2 ≤ genCount ε g r := by
    have h1 : ((Finset.univ.val.map fun i => (α i, β i)).map fun p : ℕ × ℤ =>
        (p.1 : ℚ)⁻¹ - 1).sum = ∑ i, (α i : ℚ)⁻¹ - r := by
      rw [Multiset.map_map]
      change ∑ i, ((α i : ℚ)⁻¹ - 1) = _
      simp
    rw [baseCharacteristic_eq, h1]
    cases ε <;> simp [genCount] <;> constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := fun i => h1 (α i, β i) (Multiset.mem_map_of_mem (fun i => (α i, β i))
      (Finset.mem_univ_val i))
    exact ⟨⟨fun i => ⟨(h4 i).1, (h4 i).2.1⟩, h2, hsum.1 h3⟩, fun i => (h4 i).2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, h1.crosscap, hsum.2 h1.char_le⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
      (show x ∈ Finset.univ.val.map fun i => (α i, β i) from hx)
    exact ⟨(h1.range i).1, (h1.range i).2, h2 i⟩

/-- The fundamental group of the base orbifold is infinite. -/
theorem infinite_orbifoldGroup {b : ℤ}
    (h : HasAsphericalBase ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩) :
    Infinite (NormalSurfaces.SeifertClass.OrbifoldGroup ε g α) :=
  ((hasAsphericalBase_iff b).1 h).1.infinite

/-- Over the sphere there are at least three exceptional fibres. -/
theorem three_le_of_sphere {b : ℤ}
    (h : HasAsphericalBase ⟨b, true, 0, Finset.univ.val.map fun i => (α i, β i)⟩) : 3 ≤ r :=
  ((hasAsphericalBase_iff b).1 h).1.three_le_of_sphere rfl rfl

end Published3.Seifert.BaseCharacteristicTest
