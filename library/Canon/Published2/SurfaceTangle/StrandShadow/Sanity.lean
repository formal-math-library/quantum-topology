/-
Tests for the shadows of the strands of a tangle.
-/
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Published2.SurfaceTangle
import Canon.Published2.SurfaceTangle.StrandShadow

/-!
# Tests for the shadows of the strands of a tangle

* A strand with ends starts and ends over the boundary of the surface and has no other point there;
  a closed strand gives a closed curve over the interior.
* The shadow of a tangle in diagram position consists of the shadows of its strands.
* Examples: an arc of the half-plane, and a flat annulus of the plane.
-/

namespace Published2.SurfaceTangle.StrandShadowSanity

open scoped Manifold ContDiff
open Skein Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The shadow of a closed strand is a closed curve of period `1`. -/
theorem periodic (h : IsPresentation I c a) (i : Fin n) :
    Function.Periodic (strandShadow c a (.inl i)) 1 := fun t =>
  congrArg Prod.fst (h.1.1.2.1 i t 0)

/-- The shadow of a closed strand avoids the boundary of the surface. -/
theorem closed_notMem_boundary (h : IsPresentation I c a) (i : Fin n) (t : ℝ) :
    strandShadow c a (.inl i) t ∉ I.boundary S := fun ht =>
  ModelWithCorners.disjoint_interior_boundary.ne_of_mem (h.1.1.2.2.2.2 i t 0 (by simp))
    (TangleStack.mem_boundary_prod_real_iff.2 ht) rfl

/-- The shadow of a strand with ends meets the boundary of the surface exactly at its two ends. -/
theorem arc_mem_boundary_iff (h : IsPresentation I c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    strandShadow c a (.inr j) t ∈ I.boundary S ↔ t = 0 ∨ t = 1 :=
  TangleStack.mem_boundary_prod_real_iff.symm.trans (h.1.2.2.2.2.1 j (t, 0) ⟨ht, by simp⟩)

/-- The shadow of a tangle in diagram position consists of the shadows of its strands. -/
theorem tangleShadow_eq_iUnion {L : Type*} {T : SurfaceTangle I S L} {σ : Fin m → Bool → L}
    (h : IsDiagramPosition I (I.boundary S) c a) (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) :
    Export.tangleShadow T = (⋃ i, range (strandShadow c a (.inl i))) ∪
      ⋃ j, strandShadow c a (.inr j) '' Icc 0 1 := by
  obtain ⟨-, hc, ha, -⟩ := h
  rw [Export.tangleShadow, hT, bandSystemSet, image_union, arcBandSet, image_iUnion]
  congr 1
  · ext x
    simp only [mem_image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨i, t, s, hs, rfl⟩, rfl⟩
      exact ⟨i, t, (hc i t s (abs_le.1 hs)).symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 0, by simp, rfl⟩, rfl⟩
  · refine iUnion_congr fun j => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, hp.1, (ha j p hp).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, ⟨(t, 0), ⟨ht, by simp⟩, rfl⟩, rfl⟩

/-- **An arc of the half-plane.**  The strand of the U-turn over the curve `t ↦ (t (1 - t), t)` has
this curve as its shadow. -/
theorem strandShadow_uTurn (η : ℝ → ℝ) (r : ℝ) (κ : Fin 0 ⊕ Fin 1) :
    strandShadow (S := EuclideanHalfSpace 2) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) η r) κ = arch id := by
  rcases κ with i | j
  · exact i.elim0
  · rfl

/-- **A flat annulus of the plane.**  The band of the points at distance from `1 / 2` to `3 / 2`
from the origin, at the height `0`, frames the unit circle, which is its shadow. -/
theorem strandShadow_flatAnnulus (κ : Fin 1 ⊕ Fin 0) (t : ℝ) :
    strandShadow (fun (_ : Fin 1) p => ((1 + p.2 / 2 : ℂ) * (Real.fourierChar p.1 : ℂ), (0 : ℝ)))
      (fun j : Fin 0 => j.elim0) κ t = Real.fourierChar t := by
  rcases κ with i | j
  · simp [strandShadow, coreShadow]
  · exact j.elim0

end Published2.SurfaceTangle.StrandShadowSanity
