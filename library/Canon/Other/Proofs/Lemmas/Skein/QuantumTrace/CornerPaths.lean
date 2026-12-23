import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Cusp
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Canon.Other.Proofs.Lemmas.Manifold.StdTriangle
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime

/-!
# Paths in the corners of an ideal triangle

A path in an ideal triangle that stays in the three corners of depth one quarter stays in one of
them, so boundary points on it are in the first half of the side that starts there or in the last
half of the side that ends there. The half of a side a point lies in is determined by the point.

## Main results

* `Canon.IdealTriangulation.exists_corner_of_path`
* `Canon.IdealTriangulation.eq_and_eq_of_face_sidePath_eq`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.IdealTriangulation

open Skein

variable {P : MarkedSurface} (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
include hP

/-- An unmarked point is under one point of the triangle at most. -/
lemma eq_of_face_eq_unmarked {f f' : Fin T.numFaces} {z z' : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangle) (hz' : z' ∈ stdTriangle) (hu : T.face f z ∉ P.marked)
    (h : T.face f z = T.face f' z') : f = f' ∧ z = z' := by
  obtain ⟨hF, hside⟩ := hP.numFaces_eq_one_and_side_injective T
  obtain rfl : f = f' := Fin.ext (by omega)
  refine ⟨rfl, ?_⟩
  rcases mem_stdTriangle_cases hz' with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact (T.eq_of_face_eq_interior hz hi h).2
  · obtain ⟨l, hl, e⟩ := T.exists_side_of_face_mem_inner hz
      (h.symm ▸ (T.face_side f k).mapsTo hk)
    obtain rfl := hside f e
    exact (T.face_side f l).injOn hl hk h
  · exact absurd (h ▸ T.face_vertex_mem_marked f n) hu

/-- A point inside a side is on no other side and at no other place of it. -/
theorem eq_and_eq_of_face_sidePath_eq {f f' : Fin T.numFaces} {m m' : Fin 3} {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (h : T.face f (sidePath m s) = T.face f' (sidePath m' s')) : f = f' ∧ m = m' ∧ s = s' := by
  have hm : sidePath m s ∈ stdTriangleSide m := sidePath_image m ▸ mem_image_of_mem _ hs
  have hm' : sidePath m' s' ∈ stdTriangleSide m' := sidePath_image m' ▸ mem_image_of_mem _ hs'
  have hu : T.face f (sidePath m s) ∉ P.marked := fun hu => by
    obtain ⟨t, ht, e⟩ := (T.face_side f m).mapsTo hm
    exact (T.edge _).notMem_marked t ht (e.symm ▸ hu)
  obtain ⟨rfl, e⟩ :=
      T.eq_of_face_eq_unmarked hP (sidePath_mem_stdTriangle m (Ioo_subset_Icc_self hs))
    (sidePath_mem_stdTriangle m' (Ioo_subset_Icc_self hs')) hu h
  obtain rfl : m = m' := by_contra fun hne =>
    (disjoint_stdTriangleSide hne).notMem_of_mem_left hm (e ▸ hm')
  refine ⟨rfl, rfl, ?_⟩
  simpa [stdTriangleCoord_sidePath] using congrArg (stdTriangleCoord (m + 1)) e

/-- The boundary points of a path that stays in the corners lie at one corner: in the first half
of the side that starts there or in the last half of the side that ends there. -/
theorem exists_corner_of_path {x : ℝ → P.punctured} (hx : ContinuousOn x (Icc 0 1))
    (hdeep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ f, ∀ z ∈ stdTriangle, T.face f z = x u →
      ∃ n, 3 / 4 < stdTriangleCoord n z) :
    ∃ f n, ∀ u ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (x u) → ∃ m, ∃ s ∈ Ioo (0 : ℝ) 1,
      T.face f (sidePath m s) = x u ∧ ((m = n ∧ s < 1 / 2) ∨ (m + 1 = n ∧ ¬s < 1 / 2)) := by
  obtain ⟨hF, -⟩ := hP.numFaces_eq_one_and_side_injective T
  set f : Fin T.numFaces := ⟨0, by omega⟩
  have hcov : ∀ u ∈ Icc (0 : ℝ) 1, ∃ n, ∃ z ∈ stdTriangle, T.face f z = x u ∧
      3 / 4 < stdTriangleCoord n z := fun u hu => by
    obtain ⟨f', z, hz, e⟩ := (T.mem_marked_or_exists_face (x u).1).resolve_left (x u).2
    obtain rfl : f' = f := Fin.ext (by omega)
    obtain ⟨n, hn⟩ := hdeep u hu f z hz e
    exact ⟨n, z, hz, e, hn⟩
  have hxv : ContinuousOn (fun u => (x u : P.carrier)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hx
  set C : Fin 3 → Set ℝ := fun n => Icc 0 1 ∩ (fun u => (x u : P.carrier)) ⁻¹'
    (T.face f '' (stdTriangle ∩ stdTriangleCoord n ⁻¹' Ici (3 / 4)))
  have hC : ∀ n, IsClosed (C n) := fun n => hxv.preimage_isClosed_of_isClosed isClosed_Icc
    ((isCompact_stdTriangle.inter_right (isClosed_Ici.preimage
      (continuous_stdTriangleCoord n))).image_of_continuousOn
        ((T.face_continuousOn f).mono inter_subset_left)).isClosed
  have hdisj : ∀ n n' u, u ∈ C n → u ∈ C n' → n = n' := by
    rintro n n' u ⟨-, z, ⟨hz, hn : (3 / 4 : ℝ) ≤ _⟩, e⟩ ⟨-, z', ⟨hz', hn' : (3 / 4 : ℝ) ≤ _⟩, e'⟩
    obtain ⟨-, rfl⟩ :=
        T.eq_of_face_eq_unmarked hP hz hz' ((show T.face f z = x u from e).symm ▸ (x u).2)
        (e.trans e'.symm)
    exact eq_of_half_lt_stdTriangleCoord hz (by linarith) (by linarith)
  obtain ⟨n₀, z₀, hz₀, e₀, hn₀⟩ := hcov 0 (by simp)
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ C n₀ := fun u hu => by
    by_contra hne
    obtain ⟨n, z, hz, e, hn⟩ := hcov u hu
    have hu' : u ∈ C n := ⟨hu, z, ⟨hz, hn.le⟩, e⟩
    obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (C n₀)
      (⋃ n ∈ ({n₀}ᶜ : Set (Fin 3)), C n) (hC n₀)
      ((toFinite _).isClosed_biUnion fun n _ => hC n)
      (fun v hv => by
        obtain ⟨n, z, hz, e, hn⟩ := hcov v hv
        by_cases h : n = n₀
        · exact .inl (h ▸ ⟨hv, z, ⟨hz, hn.le⟩, e⟩)
        · exact .inr (mem_biUnion h ⟨hv, z, ⟨hz, hn.le⟩, e⟩))
      ⟨0, by simp, by simp, z₀, ⟨hz₀, hn₀.le⟩, e₀⟩
      ⟨u, hu, mem_biUnion (fun h => hne (h ▸ hu')) hu'⟩
    obtain ⟨m, hm, hvm⟩ := mem_iUnion₂.1 hv'
    exact hm (hdisj m n₀ v hvm hv)
  refine ⟨f, n₀, fun u hu hb => ?_⟩
  obtain ⟨-, z, ⟨hz, hn : (3 / 4 : ℝ) ≤ _⟩, e⟩ := hall u hu
  replace e : T.face f z = x u := e
  rcases mem_stdTriangle_cases hz with hi | ⟨m, hm⟩ | ⟨j, rfl⟩
  · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb)
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (e ▸ T.face_mem_interior f hi))
  · rw [← sidePath_image] at hm
    obtain ⟨s, hs, rfl⟩ := hm
    refine ⟨m, s, hs, e, ?_⟩
    rw [stdTriangleCoord_sidePath] at hn
    split_ifs at hn with h₁ h₂
    · exact .inl ⟨h₁.symm, by linarith⟩
    · exact .inr ⟨h₂.symm, by linarith⟩
    · norm_num at hn
  · exact absurd (e ▸ T.face_vertex_mem_marked f j) (x u).2

end Canon.IdealTriangulation
