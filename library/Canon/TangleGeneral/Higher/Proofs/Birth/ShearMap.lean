import Canon.TangleGeneral.Higher.Proofs.ShearLabel

/-!
# Shears along two vectors

A linear map which fixes `e`, keeps the component along `f` and moves the vectors without one along
`e` alone is injective, and these maps are closed under composition and form an affine space.  The
shears between graphs of functions are such maps, so their straight blends are injective, as
deformations of labels need.

## Main definitions

* `TangleGeneral.Higher.IsShearMap e f B`: such maps.

## Main results

* `TangleGeneral.Higher.IsShearMap.eq_zero`: **they are injective.**
* `TangleGeneral.Higher.IsShearMap.comp`, `IsShearMap.blend`: composites and blends.
* `TangleGeneral.Higher.isShearMap_graphShear`: the shears between planes.
-/

open scoped InnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A shear along two vectors**: it fixes the first, keeps the component along the second, and
moves vectors without such a component along the first alone. -/
structure IsShearMap (e f : E) (B : E →L[ℝ] E) : Prop where
  /-- The first vector is fixed. -/
  apply_self : B e = e
  /-- The component along the second stays. -/
  inner_apply : ∀ y, ⟪f, B y⟫_ℝ = ⟪f, y⟫_ℝ
  /-- Vectors without this component move along the first. -/
  over : ∀ y, ⟪f, y⟫_ℝ = 0 → ∃ c : ℝ, B y = y + c • e

namespace IsShearMap

variable {e f : E} {A B : E →L[ℝ] E}

/-- **Shears are injective.** -/
theorem eq_zero (h : IsShearMap e f B) {y : E} (hy : B y = 0) : y = 0 := by
  obtain ⟨c, hc⟩ := h.over y (by rw [← h.inner_apply, hy, inner_zero_right])
  have hy' : y = -(c • e) := eq_neg_of_add_eq_zero_left (hc.symm.trans hy)
  have h0 : c • e = 0 := by simpa [hy', h.apply_self] using hy
  simp [hy', h0]

/-- Composites of shears are shears. -/
theorem comp (hA : IsShearMap e f A) (hB : IsShearMap e f B) : IsShearMap e f (A.comp B) where
  apply_self := by simp [hA.apply_self, hB.apply_self]
  inner_apply y := by simp [hA.inner_apply, hB.inner_apply]
  over y hy := by
    obtain ⟨c, hc⟩ := hA.over y hy
    obtain ⟨c', hc'⟩ := hB.over y hy
    exact ⟨c + c', by simp [hc', hc, hA.apply_self, add_smul, add_assoc]⟩

/-- So are straight blends. -/
theorem blend (hA : IsShearMap e f A) (hB : IsShearMap e f B) (a : ℝ) :
    IsShearMap e f ((1 - a) • A + a • B) where
  apply_self := by simp [hA.apply_self, hB.apply_self, ← add_smul]
  inner_apply y := by
    simp [inner_add_right, inner_smul_right, hA.inner_apply, hB.inner_apply]
    ring
  over y hy := by
    obtain ⟨c, hc⟩ := hA.over y hy
    obtain ⟨c', hc'⟩ := hB.over y hy
    exact ⟨(1 - a) * c + a * c', by
      simp only [add_apply, smul_apply, hc, hc']
      module⟩

end IsShearMap

variable {e f : E}

/-- A shift along `e` by a functional which vanishes on it is a shear. -/
theorem isShearMap_one_add_smulRight (hfe : ⟪f, e⟫_ℝ = 0) {β : StrongDual ℝ E} (hβ : β e = 0) :
    IsShearMap e f (1 + β.smulRight e) where
  apply_self := by simp [hβ]
  inner_apply y := by simp [inner_add_right, inner_smul_right, hfe]
  over y _ := ⟨β y, by simp⟩

/-- **The shears between planes are shears.** -/
theorem isShearMap_graphShear {P Q : E →L[ℝ] E} (he : ‖e‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
    (hf : ⟪f, graphLift e f P⟫_ℝ = ⟪f, graphLift e f Q⟫_ℝ) (σ : ℝ) :
    IsShearMap e f (graphShear e f P Q σ) where
  apply_self := by
    simp [graphShear_apply, graphShift_apply, inner_sub_left, real_inner_comm e f, hef,
      real_inner_comm e (graphSlope e P), real_inner_comm e (graphSlope e Q),
      inner_graphSlope he]
  inner_apply y := by
    simp [graphShear_apply, graphShift_apply, inner_add_right, inner_smul_right, inner_sub_right,
      hf, real_inner_comm e f, hef]
  over y hy := ⟨σ * ⟪graphSlope e Q - graphSlope e P, y⟫_ℝ, by
    simp [graphShear_apply, graphShift_apply, hy, mul_smul]⟩

end TangleGeneral.Higher

end
