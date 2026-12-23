/-
Every truncated tetrahedron has the shape of the one that is cut at two thirds.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EuclideanPieces
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.Corners
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.Rescale

/-!
# The shape of a truncated tetrahedron

However the corners of a tetrahedron are cut off, what is left is homeomorphic to the part of the
tetrahedron where no barycentric coordinate exceeds `2 / 3`.  The homeomorphism maps hexagons to
hexagons and triangles to triangles, and its values on a hexagon depend on nothing outside of it.
-/

namespace ComparisonTheorems.IdealTriangulation.EuclideanSanity

open Set Topology

variable {v : AffineBasis (Fin 4) ℝ E3} {cut : Fin 4 → E3 →ᵃ[ℝ] ℝ}

/-- The distance of a point from the plane that cuts off the vertex `a`, in the scale in which the
vertex itself has the distance `-1`. -/
noncomputable def height (v : AffineBasis (Fin 4) ℝ E3) (cut : Fin 4 → E3 →ᵃ[ℝ] ℝ) (y : E3)
    (a : Fin 4) : ℝ :=
  cut a y / -cut a (v a)

/-- The barycentric coordinates of a point. -/
noncomputable def bary (v : AffineBasis (Fin 4) ℝ E3) (y : E3) (a : Fin 4) : ℝ :=
  v.coord a y

namespace IsCut

variable (P : IsCut v cut)
include P

/-- The coordinates of a point and its distances from the cutting planes can be rescaled. -/
theorem isPlace {y : E3} (hy : y ∈ solid v cut) : IsPlace (bary v y) (height v cut y) := by
  obtain ⟨h0, h1⟩ := mem_solid_iff.1 hy
  have hsum : ∑ a, v.coord a y = 1 := v.sum_coord_apply_eq_one y
  have hk : ∀ a, 0 < -cut a (v a) := fun a => neg_pos.2 (P.1 a)
  refine ⟨h0, fun a => div_nonneg (h1 a) (hk a).le, fun a ha => ?_, fun a b hab ha => ?_, ?_⟩
  · have ha' : cut a y = 0 := (div_eq_zero_iff.1 ha).resolve_right (hk a).ne'
    refine (h0 a).lt_of_ne fun h2 => ?_
    rw [affine_apply_eq_sum v, Finset.sum_eq_zero_iff_of_nonneg] at ha'
    · rw [Finset.sum_eq_zero fun b hb => ?_] at hsum
      · exact zero_ne_one hsum
      · rcases eq_or_ne a b with rfl | hab
        · exact h2.symm
        · exact (mul_eq_zero.1 (ha' b hb)).resolve_right (P.vertex_pos hab).ne'
    · intro b _
      rcases eq_or_ne a b with rfl | hab
      · rw [← h2, zero_mul]
      · exact mul_nonneg (h0 b) (P.vertex_pos hab).le
  · have ha' : cut a y = 0 := (div_eq_zero_iff.1 ha).resolve_right (hk a).ne'
    exact div_pos (P.2 a b hab y hy.1 ha'.le) (hk b)
  · obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < v.coord a y :=
      Finset.exists_lt_of_sum_lt (f := 0) (by simp [hsum])
    by_contra! h
    have h2 : ∀ b, b ≠ a → v.coord b y = 0 := fun b hb => le_antisymm (h a b hb.symm ha) (h0 b)
    have h3 := h1 a
    rw [affine_apply_eq_sum v, Finset.sum_eq_single a (fun b _ hb => by rw [h2 b hb, zero_mul])
      (by simp)] at h3
    exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg ha (P.1 a)))

/-- Two points with the same rescaled coordinates are equal, for ordered parameters. -/
theorem eq_of_rescale_eq_of_le {y z : E3} (hy : y ∈ solid v cut) (hz : z ∈ solid v cut) {s s' : ℝ}
    (hs : 0 < s) (hss : s ≤ s')
    (h : rescale (bary v y) (height v cut y) s = rescale (bary v z) (height v cut z) s') :
    y = z := by
  have hpy := P.isPlace hy
  have hpz := P.isPlace hz
  have hs' := hs.trans_le hss
  have h0 : ∀ a, v.coord a z = 0 → v.coord a y = 0 := fun a ha =>
    (hpy.rescale_eq_zero_iff hs).1 ((congrFun h a).trans ((hpz.rescale_eq_zero_iff hs').2 ha))
  have h0' : ∀ a, v.coord a y = 0 → v.coord a z = 0 := fun a ha =>
    (hpz.rescale_eq_zero_iff hs').1 ((congrFun h a).symm.trans ((hpy.rescale_eq_zero_iff hs).2 ha))
  -- the largest quotient of the coordinates
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v.coord a y / v.coord a z
  set t := v.coord a y / v.coord a z with ht
  have hle : ∀ b, v.coord b y ≤ t * v.coord b z := fun b => by
    rcases (hpz.nonneg b).eq_or_lt with hb | hb
    · have hb : v.coord b z = 0 := hb.symm
      rw [h0 b hb, hb, mul_zero]
    · exact (div_le_iff₀ hb).1 (ha b)
  have ht0 : 0 < t := by
    obtain ⟨b, -, -, hb, -⟩ := hpy.exists_pos
    have hb' : 0 < v.coord b z := (hpz.nonneg b).lt_of_ne fun h1 => hb.ne' (h0 b h1.symm)
    exact (div_pos hb hb').trans_le (ha b)
  have hza : v.coord a z ≠ 0 := fun h1 => by
    rw [ht, h1, div_zero] at ht0
    exact lt_irrefl _ ht0
  have hza' : 0 < v.coord a z := (hpz.nonneg a).lt_of_ne hza.symm
  have hya : v.coord a y = t * v.coord a z := (div_mul_cancel₀ _ hza).symm
  have hk : 0 < -cut a (v a) := neg_pos.2 (P.1 a)
  have h1 : s * height v cut y a = t * (s' * height v cut z a) := by
    have h2 := congrFun h a
    rw [rescale, rescale, div_eq_div_iff (hpy.denom_pos hs a).ne' (hpz.denom_pos hs' a).ne'] at h2
    change 2 * v.coord a y * (s' * _ + 3 * v.coord a z) =
      2 * v.coord a z * (s * _ + 3 * v.coord a y) at h2
    rw [hya] at h2
    refine mul_left_cancel₀ hza ?_
    linarith
  have h2 : t * cut a z ≤ cut a y := by
    have h3 : t * (s * height v cut z a) ≤ s * height v cut y a := by
      rw [h1]
      have := hpz.nonneg' a
      gcongr
    have h4 : t * height v cut z a ≤ height v cut y a := by
      refine le_of_mul_le_mul_left ?_ hs
      linarith
    rw [height, height, ← mul_div_assoc] at h4
    exact (div_le_div_iff_of_pos_right hk).1 h4
  have h3 : ∑ b, (t * v.coord b z - v.coord b y) * cut a (v b) = t * cut a z - cut a y := by
    rw [affine_apply_eq_sum v (cut a) y, affine_apply_eq_sum v (cut a) z, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h4 : ∀ b ∈ Finset.univ, 0 ≤ (t * v.coord b z - v.coord b y) * cut a (v b) := fun b _ => by
    rcases eq_or_ne a b with rfl | hab
    · rw [hya, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.2 (hle b)) (P.vertex_pos hab).le
  have h5 : ∀ b, v.coord b y = t * v.coord b z := fun b => by
    rcases eq_or_ne a b with rfl | hab
    · exact hya
    · have h6 := (Finset.sum_eq_zero_iff_of_nonneg h4).1
        (le_antisymm (h3.trans_le (sub_nonpos.2 h2)) (Finset.sum_nonneg h4)) b (Finset.mem_univ b)
      linarith [(mul_eq_zero.1 h6).resolve_right (P.vertex_pos hab).ne']
  have ht1 : t = 1 := by
    have h6 := v.sum_coord_apply_eq_one y
    rwa [Finset.sum_congr rfl fun b _ => h5 b, ← Finset.mul_sum, v.sum_coord_apply_eq_one,
      mul_one] at h6
  exact v.ext_elem fun b => by rw [h5, ht1, one_mul]

/-- Two points with the same rescaled coordinates are equal. -/
theorem eq_of_rescale_eq {y z : E3} (hy : y ∈ solid v cut) (hz : z ∈ solid v cut) {s s' : ℝ}
    (hs : 0 < s) (hs' : 0 < s')
    (h : rescale (bary v y) (height v cut y) s = rescale (bary v z) (height v cut z) s') :
    y = z := by
  rcases le_total s s' with hss | hss
  · exact P.eq_of_rescale_eq_of_le hy hz hs hss h
  · exact (P.eq_of_rescale_eq_of_le hz hy hs' hss h.symm).symm

/-- **The shape of a truncated tetrahedron.**  The points of a truncated tetrahedron correspond to
those of the tetrahedron with the same vertices that is cut at `2 / 3`; the coordinates of the
corresponding point are the rescaled ones. -/
theorem exists_homeomorph_standardPiece :
    ∃ (e : solid v cut ≃ₜ standardPiece v) (s : solid v cut → ℝ), (∀ y, 0 < s y) ∧
      ∀ y, bary v (e y) = rescale (bary v y) (height v cut y) (s y) := by
  classical
  have hx : Continuous fun y : solid v cut => bary v y :=
    continuous_pi fun a => (v.coord a).continuous_of_finiteDimensional.comp continuous_subtype_val
  have hg : Continuous fun y : solid v cut => height v cut y :=
    continuous_pi fun a => ((cut a).continuous_of_finiteDimensional.comp
      continuous_subtype_val).div_const _
  have hp : ∀ y : solid v cut, IsPlace (bary v y) (height v cut y) := fun y => P.isPlace y.2
  obtain ⟨s, hsc, hs, hs1⟩ := exists_continuous_scale hx hg hp
  let f : solid v cut → standardPiece v := fun y =>
    ⟨baryPoint v (rescale (bary v y) (height v cut y) (s y)),
      baryPoint_mem_convexHull ⟨(hp y).rescale_nonneg (hs y), hs1 y⟩, fun a => by
        rw [coord_baryPoint (hs1 y)]
        exact (hp y).rescale_le (hs y) a⟩
  have hf : ∀ y, bary v (f y) = rescale (bary v y) (height v cut y) (s y) := fun y =>
    funext fun a => coord_baryPoint (hs1 y) a
  have hfc : Continuous f := by
    refine (continuous_baryPoint.comp (continuous_pi fun a => ?_)).subtype_mk _
    have hxa := (continuous_apply a).comp hx
    exact (continuous_const.mul hxa).div ((hsc.mul ((continuous_apply a).comp hg)).add
      (continuous_const.mul hxa)) fun y => ((hp y).denom_pos (hs y) a).ne'
  have hinj : Function.Injective f := fun y z h => Subtype.ext
    (P.eq_of_rescale_eq y.2 z.2 (hs y) (hs z) (by rw [← hf, ← hf, h]))
  -- inner points go to inner points, and no others do
  have Q : IsCut v (standardCut v) :=
    ⟨standardCut_vertex_neg, fun a b hab y hy => standardCut_pos hab hy⟩
  have hQ : standardPiece v = solid v (standardCut v) := standardPiece_eq
  have hQ' : interior (standardPiece v) =
      {x | (∀ b, 0 < v.coord b x) ∧ ∀ a, 0 < standardCut v a x} := hQ ▸ Q.interior_solid
  have hint : ∀ y : solid v cut, (f y : E3) ∈ interior (standardPiece v) ↔
      (y : E3) ∈ interior (solid v cut) := by
    intro y
    rw [hQ', P.interior_solid]
    refine and_congr (forall_congr' fun a => ?_) (forall_congr' fun a => ?_)
    · have h1 : v.coord a (f y) = rescale (bary v y) (height v cut y) (s y) a := congrFun (hf y) a
      rw [h1, ((hp y).rescale_nonneg (hs y) a).lt_iff_ne']
      exact ((hp y).rescale_eq_zero_iff (hs y)).not.trans ((hp y).nonneg a).lt_iff_ne'.symm
    · have h1 : v.coord a (f y) = rescale (bary v y) (height v cut y) (s y) a := congrFun (hf y) a
      rw [standardCut_apply, h1, sub_pos, ((hp y).rescale_le (hs y) a).lt_iff_ne,
        (mem_solid_iff.1 y.2).2 a |>.lt_iff_ne']
      refine ((hp y).rescale_eq_iff (hs y)).not.trans (not_congr ?_)
      exact div_eq_zero_iff.trans (or_iff_left (neg_pos.2 (P.1 a)).ne')
  let F : E3 → E3 := fun y => if h : y ∈ solid v cut then f ⟨y, h⟩ else 0
  have hF : ∀ y (h : y ∈ solid v cut), F y = f ⟨y, h⟩ := fun y h => dif_pos h
  have hFc : ContinuousOn F (solid v cut) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hfc).congr fun y => (hF y y.2).symm
  have hopen : IsOpen (F '' interior (solid v cut)) := by
    refine Brouwer.isOpen_image_of_injOn isOpen_interior (hFc.mono interior_subset)
      fun y hy z hz h => ?_
    rw [hF y (interior_subset hy), hF z (interior_subset hz)] at h
    exact congrArg Subtype.val (hinj (Subtype.ext h))
  have hclosed : IsClosed (F '' solid v cut) := (isCompact_solid.image_of_continuousOn hFc).isClosed
  have hJ : interior (standardPiece v) ⊆ F '' interior (solid v cut) := by
    refine IsPreconnected.subset_left_of_subset_union hopen hclosed.isOpen_compl ?_ ?_ ?_ ?_
    · rw [disjoint_compl_right_iff_subset]
      exact image_mono interior_subset
    · intro z hz
      by_cases h : z ∈ F '' solid v cut
      · obtain ⟨y, hy, rfl⟩ := h
        rw [hF y hy] at hz ⊢
        exact .inl ⟨y, (hint ⟨y, hy⟩).1 hz, hF y hy⟩
      · exact .inr h
    · obtain ⟨y, hy⟩ := P.interior_solid_nonempty
      refine ⟨F y, ?_, mem_image_of_mem F hy⟩
      rw [hF y (interior_subset hy)]
      exact (hint _).2 hy
    · rw [hQ]
      exact convex_solid.interior.isPreconnected
  have hsurj : Function.Surjective f := by
    intro z
    have h1 : (z : E3) ∈ F '' solid v cut := by
      have h2 : closure (interior (standardPiece v)) = closure (standardPiece v) := by
        rw [hQ]
        exact convex_solid.closure_interior_eq_closure_of_nonempty_interior
          Q.interior_solid_nonempty
      exact closure_minimal (hJ.trans (image_mono interior_subset)) hclosed
        (h2 ▸ subset_closure z.2)
    obtain ⟨y, hy, h⟩ := h1
    exact ⟨⟨y, hy⟩, Subtype.ext ((hF y hy).symm.trans h)⟩
  have : CompactSpace (solid v cut) := isCompact_iff_compactSpace.1 isCompact_solid
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc, s, hs, hf⟩

end IsCut

end ComparisonTheorems.IdealTriangulation.EuclideanSanity
