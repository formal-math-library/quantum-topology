import Canon.Lemmas.Knot.SphereRegions
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Manifold3.HeegaardSplitting
import Canon.Published2.SurfaceInSphere

/-!
# Tests for the standard surface of genus `g` in the 3-sphere

The map is a smooth embedding; its image is the boundary of a smooth handlebody of genus `g`; the
circle round every hole of the handlebody bounds a disc on the other side; and for genus zero the
image is the equator, the surface of the Heegaard splitting into two hemispheres.
-/

noncomputable section

namespace Published2.SurfaceInSphereSanity

open Set Metric SurfaceInSphere Surface
open scoped Manifold ContDiff

/-- The map is smooth, injective and an immersion. -/
theorem standard_embedding (g : ℕ) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (SurfaceInSphere.standard g) ∧
      Function.Injective (SurfaceInSphere.standard g) ∧
      ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (SurfaceInSphere.standard g) x) := by
  refine ⟨Knot.contMDiff_stereoInv.comp (contMDiff_standard_val g),
    Knot.stereoInv_injective.comp Subtype.val_injective, fun x => ?_⟩
  have h := mfderiv_comp x
    ((Knot.contMDiff_stereoInv (x : EuclideanSpace ℝ (Fin 3))).mdifferentiableAt (by simp))
    ((contMDiff_standard_val g x).mdifferentiableAt (by simp))
  have h' : mfderiv (𝓡 2) (𝓡 3) (SurfaceInSphere.standard g) x = _ := h
  rw [h']
  exact (Knot.mfderiv_stereoInv_bijective _).1.comp (injective_mfderiv_standard_val g x)

/-- The image of the standard handlebody in the 3-sphere. -/
def handlebody (g : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.stereoInv '' Manifold3.smoothHandlebody g

/-- The image of the surface is the image of the standard surface of `ℝ³`. -/
theorem range_standard_eq (g : ℕ) :
    range (SurfaceInSphere.standard g) = Knot.stereoInv '' Surface.standard g := by
  rw [image_eq_range]
  rfl

/-- The inverse stereographic projection carries interiors to interiors. -/
theorem interior_image_stereoInv (s : Set (EuclideanSpace ℝ (Fin 3))) :
    interior (Knot.stereoInv '' s) = Knot.stereoInv '' interior s := by
  refine Subset.antisymm (fun y hy => ?_)
    (Knot.isOpenEmbedding_stereoInv.isOpenMap.image_interior_subset s)
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine ⟨x, mem_interior.2 ⟨Knot.stereoInv ⁻¹' interior (Knot.stereoInv '' s), fun z hz => ?_,
    isOpen_interior.preimage Knot.contMDiff_stereoInv.continuous, hy⟩, rfl⟩
  exact Knot.stereoInv_injective.mem_set_image.1 (interior_subset hz)

/-- The image of the standard handlebody is a smooth handlebody of genus `g` in the 3-sphere, and
the image of the surface is its boundary. -/
theorem range_standard (g : ℕ) :
    Manifold3.IsSmoothHandlebody g (handlebody g) ∧
      range (SurfaceInSphere.standard g) = frontier (handlebody g) := by
  refine ⟨⟨Knot.stereoInv, fun x => ?_, Knot.stereoInv_injective.injOn, rfl⟩, ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective x.1)
  · have hc : IsClosed (handlebody g) :=
      ((Manifold3.isCompact_smoothHandlebody g).image Knot.contMDiff_stereoInv.continuous).isClosed
    have hi : interior (handlebody g) = Knot.stereoInv '' interior (Manifold3.smoothHandlebody g) :=
      interior_image_stereoInv _
    have hf : frontier (Manifold3.smoothHandlebody g) = Surface.standard g :=
      Manifold3.frontier_smoothHandlebody g
    rw [hc.frontier_eq, hi, handlebody, ← image_sdiff Knot.stereoInv_injective,
      ← (Manifold3.isClosed_smoothHandlebody g).frontier_eq, hf, range_standard_eq]

/-- Every hole is filled by a disc on the other side: the flat disc in the hole `i` of the
handlebody meets the handlebody exactly in its boundary circle. So the circle round the hole, which
is not contractible in the surface, bounds a disc in the complement of the handlebody. -/
theorem hole_disc (g : ℕ) (i : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0)
    (h : (q 0 - holeCentre g i) ^ 2 + q 1 ^ 2 ≤ holeRadius g ^ 2) :
    Knot.stereoInv q ∈ handlebody g ↔
      (q 0 - holeCentre g i) ^ 2 + q 1 ^ 2 = holeRadius g ^ 2 := by
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hr := holeRadius_pos i
  have hgr : 3 * (g : ℝ) * holeRadius g = 1 := by
    unfold holeRadius
    field_simp
  have hmem : Knot.stereoInv q ∈ handlebody g ↔ q ∈ Manifold3.smoothHandlebody g :=
    Knot.stereoInv_injective.mem_set_image
  have hdef : q ∈ Manifold3.smoothHandlebody g ↔ q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) *
      ∏ j : Fin g, ((q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) := Iff.rfl
  -- the centre of a hole in terms of the radius
  have hc : ∀ j : Fin g, holeCentre g j = -1 + (6 * (j : ℝ) + 3) * holeRadius g := fun j => by
    unfold holeCentre holeRadius
    field_simp
    ring
  have habs : |q 0 - holeCentre g i| ≤ holeRadius g :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1)]) hr.le
  have h0 := abs_le.1 habs
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have houter : 0 < 1 - q 0 ^ 2 - q 1 ^ 2 := by
    have hcl : -(1 - 3 * holeRadius g) ≤ holeCentre g i := by rw [hc i]; nlinarith
    have hcu : holeCentre g i ≤ 1 - 3 * holeRadius g := by rw [hc i]; nlinarith
    have hcabs : |holeCentre g i| ≤ 1 - 3 * holeRadius g := abs_le.2 ⟨hcl, hcu⟩
    have h2 : holeCentre g i * (q 0 - holeCentre g i) ≤ (1 - 3 * holeRadius g) * holeRadius g :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul hcabs habs (abs_nonneg _) ((abs_nonneg _).trans hcabs)))
    have h3 : holeCentre g i ^ 2 ≤ (1 - 3 * holeRadius g) ^ 2 := sq_le_sq' hcl hcu
    nlinarith
  have hother : 0 < ∏ j ∈ Finset.univ.erase i,
      ((q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) := by
    refine Finset.prod_pos fun j hj => ?_
    have h5 : 5 * holeRadius g ≤ |q 0 - holeCentre g j| := by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hlt
      · have h6 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
        refine le_trans ?_ (le_abs_self _)
        have h7 := hc i
        have h8 := hc j
        nlinarith
      · have h6 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        refine le_trans ?_ (neg_le_abs _)
        have h7 := hc i
        have h8 := hc j
        nlinarith
    have h9 := sq_abs (q 0 - holeCentre g j)
    nlinarith [sq_nonneg (q 1)]
  rw [hmem, hdef, hq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  constructor
  · intro h1
    by_contra hne
    have h2 : (q 0 - holeCentre g i) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2 < 0 :=
      sub_neg.2 (lt_of_le_of_ne h hne)
    have h3 := mul_neg_of_pos_of_neg houter (mul_neg_of_neg_of_pos h2 hother)
    norm_num at h1
    linarith
  · intro h1
    rw [h1]
    norm_num

/-- For genus zero the image is the equator `x₃ = 0`. -/
theorem range_standard_zero :
    range (SurfaceInSphere.standard 0) =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (y : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  have h3 : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ Surface.standard 0 ↔
      (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := fun x => by
    rw [Knot.stereoInv_apply_three, div_eq_zero_iff, or_iff_left (by positivity), mem_standard_iff,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> linarith
  rw [range_standard_eq]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (h3 x).1 hx
  · have hy3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := hy
    obtain ⟨x, rfl⟩ : y ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]
      intro h
      rw [h] at hy3
      norm_num at hy3
    exact ⟨x, (h3 x).2 hy3, rfl⟩

end Published2.SurfaceInSphereSanity

end
