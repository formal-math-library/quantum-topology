/-
Tests for `Canon.Published2.TwoSidedSurface.PushOff`: push-offs of a two-sided surface.
-/
import Canon.Manifold3.Hierarchy.Sanity
import Canon.Published2.TwoSidedSurface.PushOff

/-!
# Tests for the push-offs of a two-sided surface

* In the whole manifold a push-off is homotopic to the surface, and in the complement of the surface
  the push-offs to the same side are homotopic to each other.
* At the levels `1` and `-1` the surface is pushed out of the open product neighbourhood
  `F × (-1, 1)`, so into the manifold cut along the surface.
* Example: a torus `T² × {1}` of the three-dimensional torus is pushed to the torus `T² × {z}`.
* The two sides differ: the two push-offs of a point of the line are not homotopic in the
  complement of the point.
-/

namespace Published2.TwoSidedSurfaceTests

open Set Topology TwoSidedSurface

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- Levels on the same side of the surface. -/
theorem pushOff_homotopic (C : f.Bicollar) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : 0 < s * t) :
    (pushOff C hs).Homotopic (pushOff C ht) := by
  have hu : ∀ u : unitInterval, (1 - (u : ℝ)) * s + u * t ≠ 0 := fun u h => by
    have h1 : ((1 - (u : ℝ)) * s + u * t) * s = 0 := by rw [h, zero_mul]
    have h2 : 0 < s * s := mul_self_pos.2 hs
    nlinarith [mul_nonneg (sub_nonneg.2 u.2.2) h2.le, mul_nonneg u.2.1 hst.le]
  refine ⟨{
    toFun := fun p => pushOff C (hu p.1) p.2
    continuous_toFun := (C.toFun.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun x => Subtype.ext ?_
    map_one_left := fun x => Subtype.ext ?_ }⟩
  · change C.toFun (x, _) = C.toFun (x, s)
    simp
  · change C.toFun (x, _) = C.toFun (x, t)
    simp

/-- In the manifold a push-off is homotopic to the surface. -/
theorem val_comp_pushOff_homotopic (C : f.Bicollar) {s : ℝ} (hs : s ≠ 0) :
    ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp (pushOff C hs)).Homotopic f := by
  refine ⟨{
    toFun := fun p => C.toFun (p.2, (1 - (p.1 : ℝ)) * s)
    continuous_toFun := C.toFun.continuous.comp (by fun_prop)
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · change C.toFun (x, _) = C.toFun (x, s)
    simp
  · change C.toFun (x, _) = f x
    rw [← C.zero x]
    simp

/-- At the levels `1` and `-1` the surface leaves the open product neighbourhood. -/
theorem pushOff_notMem (C : f.Bicollar) {s : ℝ} (hs : s ≠ 0) (h1 : 1 ≤ |s|) (x : F) :
    (pushOff C hs x : M) ∉ C.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  rintro ⟨⟨y, t⟩, ⟨-, ht⟩, h⟩
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
  exact absurd (abs_lt.2 ht) (not_lt.2 h1)

/-- The bicollar of the torus `T² × {1}` in the three-dimensional torus. -/
noncomputable def torusBicollar : (⟨fun x => (x, 1), by fun_prop⟩ :
    C(Circle × Circle, (Circle × Circle) × Circle)).Bicollar where
  toFun := ⟨fun p => (p.1, Manifold3.HierarchySanity.band p.2), by
    have := Manifold3.HierarchySanity.isOpenEmbedding_band.continuous
    fun_prop⟩
  isOpenEmbedding := IsOpenEmbedding.id.prodMap Manifold3.HierarchySanity.isOpenEmbedding_band
  zero x := Prod.ext rfl (by simp [Manifold3.HierarchySanity.band])

/-- The torus is pushed to a parallel torus. -/
theorem pushOff_torusBicollar {s : ℝ} (hs : s ≠ 0) (x : Circle × Circle) :
    (pushOff torusBicollar hs x : (Circle × Circle) × Circle) =
      (x, Manifold3.HierarchySanity.band s) :=
  rfl

/-- The bicollar of the origin in the line. -/
def lineBicollar : (⟨fun _ => 0, continuous_const⟩ : C(Unit, ℝ)).Bicollar where
  toFun := ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding := (Homeomorph.punitProd ℝ).isOpenEmbedding
  zero _ := rfl

/-- The two push-offs of a point of the line are not homotopic in the complement. -/
theorem not_pushOff_homotopic :
    ¬ (pushOff lineBicollar (one_ne_zero)).Homotopic
      (pushOff lineBicollar (neg_ne_zero.2 one_ne_zero)) := by
  rintro ⟨H⟩
  have hc : Continuous fun u : unitInterval => (H (u, ()) : ℝ) :=
    continuous_subtype_val.comp (H.continuous.comp (by fun_prop))
  have h0 : (H (0, ()) : ℝ) = 1 := congrArg Subtype.val (H.apply_zero ())
  have h1 : (H (1, ()) : ℝ) = -1 := congrArg Subtype.val (H.apply_one ())
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc
    ⟨1, h1.trans_le (by norm_num)⟩ ⟨0, h0.symm ▸ zero_le_one⟩
  exact (H (u, ())).2 ⟨(), hu.symm⟩

end Published2.TwoSidedSurfaceTests
