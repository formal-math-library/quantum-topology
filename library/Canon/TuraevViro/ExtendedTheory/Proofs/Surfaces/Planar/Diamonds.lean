/-
Thin diamonds about straight segments in the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Diamonds about segments

The half diamond of width `δ` on one side of a segment is the triangle on the segment whose apex
lies over the middle.

## Main definitions

* `TuraevViro.Surfaces.halfBound`, `TuraevViro.Surfaces.halfDiamond`,
  `TuraevViro.Surfaces.openDiamond`

## Main results

* `TuraevViro.Surfaces.boundary_halfDiamond`: the boundary of a half diamond.
* `TuraevViro.Surfaces.frontier_openDiamond_subset`: the frontier of the open diamond.
-/

open Set Filter Complex
open scoped Topology

noncomputable section

namespace TuraevViro.Surfaces

/-- The first coordinate along the segment from `A` to `B`. -/
def chordRe (A B : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  (reLm.comp (LinearMap.mulRight ℝ (B - A)⁻¹)).toAffineMap.comp
    (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ A)

/-- The coordinate across the segment from `A` to `B`. -/
def chordIm (A B : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  (imLm.comp (LinearMap.mulRight ℝ (B - A)⁻¹)).toAffineMap.comp
    (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ A)

theorem chordRe_apply (A B z : ℂ) : chordRe A B z = ((z - A) / (B - A)).re := by
  simp [chordRe, div_eq_mul_inv]

theorem chordIm_apply (A B z : ℂ) : chordIm A B z = ((z - A) / (B - A)).im := by
  simp [chordIm, div_eq_mul_inv]

/-- The sign of a side. -/
def sideSign (h : Bool) : ℝ := if h then 1 else -1

/-- The three functionals that cut out a half diamond. -/
def halfBound (A B : ℂ) (δ : ℝ) (h : Bool) : Fin 3 → ℂ →ᵃ[ℝ] ℝ :=
  ![sideSign h • chordIm A B, δ • chordRe A B - sideSign h • chordIm A B,
    AffineMap.const ℝ ℂ δ - δ • chordRe A B - sideSign h • chordIm A B]

/-- The closed half diamond. -/
def halfDiamond (A B : ℂ) (δ : ℝ) (h : Bool) : Set ℂ := {z | ∀ k, 0 ≤ halfBound A B δ h k z}

/-- The open diamond. -/
def openDiamond (A B : ℂ) (δ : ℝ) : Set ℂ :=
  {z | |chordIm A B z| < δ * chordRe A B z ∧ |chordIm A B z| < δ - δ * chordRe A B z}

/-- The point with coordinates `u` along and `v` across. -/
def chordPoint (A B : ℂ) (u v : ℝ) : ℂ := A + (u + v * I) * (B - A)

/-- The apex of a half diamond. -/
def apex (A B : ℂ) (δ : ℝ) (h : Bool) : ℂ := chordPoint A B (1 / 2) (sideSign h * δ / 2)

/-- The cone point of a half diamond. -/
def centre (A B : ℂ) (δ : ℝ) (h : Bool) : ℂ := chordPoint A B (1 / 2) (sideSign h * δ / 4)

variable {A B : ℂ} {δ : ℝ} {h : Bool}

theorem mem_halfDiamond_iff {z : ℂ} : z ∈ halfDiamond A B δ h ↔
    0 ≤ sideSign h * chordIm A B z ∧ sideSign h * chordIm A B z ≤ δ * chordRe A B z ∧
      sideSign h * chordIm A B z ≤ δ - δ * chordRe A B z := by
  show (∀ k, 0 ≤ halfBound A B δ h k z) ↔ _
  simp only [Fin.forall_fin_succ, halfBound, Fin.forall_fin_zero, and_true]
  simp

theorem sideSign_mul_self (h : Bool) : sideSign h * sideSign h = 1 := by
  cases h <;> simp [sideSign]

theorem abs_sideSign (h : Bool) : |sideSign h| = 1 := by
  cases h <;> simp [sideSign]

section

variable (hne : A ≠ B)
include hne

theorem chordRe_chordPoint (u v : ℝ) : chordRe A B (chordPoint A B u v) = u := by
  have : B - A ≠ 0 := sub_ne_zero.2 hne.symm
  simp [chordRe_apply, chordPoint, this]

theorem chordIm_chordPoint (u v : ℝ) : chordIm A B (chordPoint A B u v) = v := by
  have : B - A ≠ 0 := sub_ne_zero.2 hne.symm
  simp [chordIm_apply, chordPoint, this]

theorem chordPoint_chord (z : ℂ) : chordPoint A B (chordRe A B z) (chordIm A B z) = z := by
  have : B - A ≠ 0 := sub_ne_zero.2 hne.symm
  rw [chordRe_apply, chordIm_apply, chordPoint, re_add_im, div_mul_cancel₀ _ this,
    add_sub_cancel]

omit hne in
theorem lineMap_chordPoint (u v u' v' t : ℝ) :
    AffineMap.lineMap (chordPoint A B u v) (chordPoint A B u' v') t =
      chordPoint A B ((1 - t) * u + t * u') ((1 - t) * v + t * v') := by
  simp only [AffineMap.lineMap_apply_module, chordPoint, Complex.real_smul]
  push_cast
  ring

omit hne in
theorem chordPoint_zero : chordPoint A B 0 0 = A := by simp [chordPoint]

omit hne in
theorem chordPoint_one : chordPoint A B 1 0 = B := by simp [chordPoint]

theorem eq_chordPoint_iff {z : ℂ} {u v : ℝ} :
    z = chordPoint A B u v ↔ chordRe A B z = u ∧ chordIm A B z = v := by
  constructor
  · rintro rfl
    exact ⟨chordRe_chordPoint hne u v, chordIm_chordPoint hne u v⟩
  · rintro ⟨rfl, rfl⟩
    exact (chordPoint_chord hne z).symm

/-- The segment in its coordinates. -/
theorem mem_segment_iff {z : ℂ} :
    z ∈ segment ℝ A B ↔ chordIm A B z = 0 ∧ chordRe A B z ∈ Icc (0 : ℝ) 1 := by
  rw [show segment ℝ A B = segment ℝ (chordPoint A B 0 0) (chordPoint A B 1 0) by
    rw [chordPoint_zero, chordPoint_one], segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [lineMap_chordPoint, chordRe_chordPoint hne, chordIm_chordPoint hne]
    simpa using ht
  · rintro ⟨hv, hu⟩
    refine ⟨chordRe A B z, hu, ?_⟩
    rw [lineMap_chordPoint, eq_comm, eq_chordPoint_iff hne]
    constructor <;> simp [hv]

variable (hδ : 0 < δ)
include hδ

theorem segment_subset_halfDiamond : segment ℝ A B ⊆ halfDiamond A B δ h := fun z hz => by
  obtain ⟨hv, hu0, hu1⟩ := (mem_segment_iff hne).1 hz
  refine mem_halfDiamond_iff.2 ⟨?_, ?_, ?_⟩ <;> rw [hv, mul_zero] <;> nlinarith

/-- The side from the first end to the apex. -/
theorem mem_segment_apex_iff {z : ℂ} : z ∈ segment ℝ A (apex A B δ h) ↔
    z ∈ halfDiamond A B δ h ∧ sideSign h * chordIm A B z = δ * chordRe A B z := by
  conv_lhs => arg 1; arg 2; rw [← chordPoint_zero (A := A) (B := B)]
  rw [apex, segment_eq_image_lineMap, mem_halfDiamond_iff]
  have hs := sideSign_mul_self h
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [lineMap_chordPoint, chordRe_chordPoint hne, chordIm_chordPoint hne]
    have e : sideSign h * ((1 - t) * 0 + t * (sideSign h * δ / 2)) = t * δ / 2 := by
      linear_combination (t * δ / 2) * hs
    rw [e]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · rintro ⟨⟨h0, -, h2⟩, he⟩
    refine ⟨2 * chordRe A B z, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [lineMap_chordPoint, eq_comm, eq_chordPoint_iff hne]
    refine ⟨by ring, ?_⟩
    linear_combination sideSign h * he - chordIm A B z * hs

/-- The side from the apex to the second end. -/
theorem mem_apex_segment_iff {z : ℂ} : z ∈ segment ℝ (apex A B δ h) B ↔
    z ∈ halfDiamond A B δ h ∧ sideSign h * chordIm A B z = δ - δ * chordRe A B z := by
  conv_lhs => arg 1; arg 3; rw [← chordPoint_one (A := A) (B := B)]
  rw [apex, segment_eq_image_lineMap, mem_halfDiamond_iff]
  have hs := sideSign_mul_self h
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [lineMap_chordPoint, chordRe_chordPoint hne, chordIm_chordPoint hne]
    have e : sideSign h * ((1 - t) * (sideSign h * δ / 2) + t * 0) = (1 - t) * δ / 2 := by
      linear_combination ((1 - t) * δ / 2) * hs
    rw [e]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · rintro ⟨⟨h0, h1, -⟩, he⟩
    refine ⟨2 * chordRe A B z - 1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [lineMap_chordPoint, eq_comm, eq_chordPoint_iff hne]
    refine ⟨by ring, ?_⟩
    linear_combination sideSign h * he - chordIm A B z * hs

/-- The boundary of a half diamond. -/
theorem boundary_halfDiamond :
    {z | (∀ k, 0 ≤ halfBound A B δ h k z) ∧ ∃ k, halfBound A B δ h k z = 0} =
      segment ℝ A B ∪ (segment ℝ A (apex A B δ h) ∪ segment ℝ (apex A B δ h) B) := by
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_segment_apex_iff hne hδ, mem_apex_segment_iff hne hδ]
  constructor
  · rintro ⟨hz, k, hk⟩
    have hz' := mem_halfDiamond_iff.1 (show z ∈ halfDiamond A B δ h from hz)
    fin_cases k <;> simp [halfBound] at hk
    · have hv : chordIm A B z = 0 := hk.resolve_left fun e => by
        simpa [e] using sideSign_mul_self h
      rw [hv, mul_zero] at hz'
      exact Or.inl ((mem_segment_iff hne).2 ⟨hv, by nlinarith, by nlinarith⟩)
    · exact Or.inr (Or.inl ⟨hz, by linarith⟩)
    · exact Or.inr (Or.inr ⟨hz, by linarith⟩)
  · rintro (hz | ⟨hz, he⟩ | ⟨hz, he⟩)
    · exact ⟨segment_subset_halfDiamond hne hδ hz, 0,
        by simp [halfBound, ((mem_segment_iff hne).1 hz).1]⟩
    · exact ⟨hz, 1, by simp [halfBound]; linarith⟩
    · exact ⟨hz, 2, by simp [halfBound]; linarith⟩

theorem halfBound_centre_pos (k : Fin 3) : 0 < halfBound A B δ h k (centre A B δ h) := by
  have e : sideSign h * (sideSign h * δ / 4) = δ / 4 := by
    linear_combination (δ / 4) * sideSign_mul_self h
  fin_cases k <;>
    simp [halfBound, centre, chordRe_chordPoint hne, chordIm_chordPoint hne, e] <;> linarith

theorem eq_centre_of_halfBound_le {z : ℂ}
    (hz : ∀ k, halfBound A B δ h k (centre A B δ h) ≤ halfBound A B δ h k z) :
    z = centre A B δ h := by
  have e : sideSign h * (sideSign h * δ / 4) = δ / 4 := by
    linear_combination (δ / 4) * sideSign_mul_self h
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  simp [halfBound, centre, chordRe_chordPoint hne, chordIm_chordPoint hne, e] at h0 h1 h2
  rw [centre, eq_chordPoint_iff hne]
  refine ⟨by nlinarith, ?_⟩
  have hh : sideSign h * chordIm A B z = δ / 4 := by linarith
  linear_combination sideSign h * hh - chordIm A B z * sideSign_mul_self h

theorem centre_notMem_segment : centre A B δ h ∉ segment ℝ A B := fun hc => by
  have := ((mem_segment_iff hne).1 hc).1
  rw [centre, chordIm_chordPoint hne] at this
  cases h <;> simp [sideSign, hδ.ne'] at this

omit hne hδ in
theorem isOpen_openDiamond : IsOpen (openDiamond A B δ) :=
  have h₁ : Continuous (chordRe A B) := (chordRe A B).continuous_of_finiteDimensional
  have h₂ : Continuous (chordIm A B) := (chordIm A B).continuous_of_finiteDimensional
  (isOpen_lt h₂.abs (continuous_const.mul h₁)).and
    (isOpen_lt h₂.abs (continuous_const.sub (continuous_const.mul h₁)))

omit hδ in
/-- A segment lies in the open diamond, its ends excepted. -/
theorem mem_openDiamond_of_segment (hδ : 0 < δ) {z : ℂ} (hz : z ∈ segment ℝ A B) (hA : z ≠ A)
    (hB : z ≠ B) : z ∈ openDiamond A B δ := by
  obtain ⟨hv, hu0, hu1⟩ := (mem_segment_iff hne).1 hz
  have h0 : chordRe A B z ≠ 0 := fun e => hA ((eq_chordPoint_iff hne).2 ⟨e, hv⟩ ▸ chordPoint_zero)
  have h1 : chordRe A B z ≠ 1 := fun e => hB ((eq_chordPoint_iff hne).2 ⟨e, hv⟩ ▸ chordPoint_one)
  simp only [openDiamond, mem_ofPred_eq, hv, abs_zero]
  exact ⟨mul_pos hδ (hu0.lt_of_ne' h0), by nlinarith [hu1.lt_of_ne h1]⟩

omit hne hδ in
/-- The open diamond lies in the two halves. -/
theorem exists_mem_halfDiamond {z : ℂ}
    (hz : |chordIm A B z| ≤ δ * chordRe A B z ∧ |chordIm A B z| ≤ δ - δ * chordRe A B z) :
    ∃ h, z ∈ halfDiamond A B δ h := by
  rcases le_total 0 (chordIm A B z) with hv | hv
  · refine ⟨true, mem_halfDiamond_iff.2 ?_⟩
    rw [abs_of_nonneg hv] at hz
    simp [sideSign, hv, hz.1, hz.2]
  · refine ⟨false, mem_halfDiamond_iff.2 ?_⟩
    rw [abs_of_nonpos hv] at hz
    simp [sideSign, hv, hz.1, hz.2]

omit hne hδ in
theorem abs_chordIm_of_mem {z : ℂ} (hz : z ∈ halfDiamond A B δ h) :
    |chordIm A B z| = sideSign h * chordIm A B z := by
  conv_lhs => rw [← one_mul |chordIm A B z|, ← abs_sideSign h, ← abs_mul]
  exact abs_of_nonneg (mem_halfDiamond_iff.1 hz).1

/-- A half diamond outside the open diamond consists of its two free sides. -/
theorem halfDiamond_diff_openDiamond {z : ℂ} :
    z ∈ halfDiamond A B δ h ∧ z ∉ openDiamond A B δ ↔
      z ∈ segment ℝ A (apex A B δ h) ∪ segment ℝ (apex A B δ h) B := by
  simp only [mem_union, mem_segment_apex_iff hne hδ, mem_apex_segment_iff hne hδ]
  constructor
  · rintro ⟨hz, hno⟩
    obtain ⟨-, h1, h2⟩ := mem_halfDiamond_iff.1 hz
    by_contra hc
    simp only [not_or, not_and] at hc
    refine hno ?_
    simp only [openDiamond, mem_ofPred_eq, abs_chordIm_of_mem hz]
    exact ⟨h1.lt_of_ne (hc.1 hz), h2.lt_of_ne (hc.2 hz)⟩
  · rintro (⟨hz, he⟩ | ⟨hz, he⟩) <;> refine ⟨hz, fun hd => ?_⟩ <;>
      simp only [openDiamond, mem_ofPred_eq, abs_chordIm_of_mem hz] at hd
    exacts [hd.1.ne he, hd.2.ne he]

/-- The frontier of the open diamond consists of free sides. -/
theorem frontier_openDiamond_subset :
    frontier (openDiamond A B δ) ⊆
      ⋃ h, segment ℝ A (apex A B δ h) ∪ segment ℝ (apex A B δ h) B := by
  intro z hz
  rw [isOpen_openDiamond.frontier_eq] at hz
  have h₁ : Continuous (chordRe A B) := (chordRe A B).continuous_of_finiteDimensional
  have h₂ : Continuous (chordIm A B) := (chordIm A B).continuous_of_finiteDimensional
  have hle : z ∈ {z | |chordIm A B z| ≤ δ * chordRe A B z ∧
      |chordIm A B z| ≤ δ - δ * chordRe A B z} := by
    refine closure_minimal (fun w hw => ?_) ((isClosed_le h₂.abs (continuous_const.mul h₁)).and
      (isClosed_le h₂.abs (continuous_const.sub (continuous_const.mul h₁)))) hz.1
    exact ⟨hw.1.le, hw.2.le⟩
  obtain ⟨h, hh⟩ := exists_mem_halfDiamond hle
  exact mem_iUnion.2 ⟨h, (halfDiamond_diff_openDiamond hne hδ).1 ⟨hh, hz.2⟩⟩

omit hδ in
/-- The two halves meet in the segment. -/
theorem halfDiamond_inter_subset (hδ : 0 < δ) {z : ℂ} (hz : z ∈ halfDiamond A B δ h)
    (hz' : z ∈ halfDiamond A B δ (!h)) : z ∈ segment ℝ A B := by
  obtain ⟨a0, a1, a2⟩ := mem_halfDiamond_iff.1 hz
  obtain ⟨b0, b1, b2⟩ := mem_halfDiamond_iff.1 hz'
  have hv : chordIm A B z = 0 := by
    cases h <;> simp [sideSign] at a0 b0 <;> linarith
  rw [hv, mul_zero] at a1 a2
  exact (mem_segment_iff hne).2 ⟨hv, by nlinarith, by nlinarith⟩

end

end TuraevViro.Surfaces
