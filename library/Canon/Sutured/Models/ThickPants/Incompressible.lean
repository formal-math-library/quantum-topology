/-
`R(γ)` of the thickened pants is incompressible.
-/
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Sutured.Models.ThickPants.Faces

/-!
# Curves on the faces of the thickened pants

A circle on a face that is null-homotopic in the manifold winds round neither hole.  On a pair of
pants it therefore bounds a disc of the pants, by the Schoenflies theorem.  On a band the winding
round the nearest hole is the winding along the band, so the circle bounds a disc of the band.

## Main results

* `Sutured.ThickPants.isLoopIncompressible_surfaceR`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace Sutured

namespace ThickPants

theorem flat_sub_centre_ne_zero {i : Fin 3} (hi : i ≠ 0) (p : ThickPants) :
    flat p - centre i ≠ 0 := by
  rw [← fromCentre_eq, ← norm_ne_zero_iff]
  exact ((wallRadius_pos i (by norm_num) (by norm_num)).trans_le
    ((level_le_iff hi).1 ((level_le_topLevel p i).trans (topLevel_le_half p)))).ne'

/-- The position round one of the two holes. -/
def aroundHole {i : Fin 3} (hi : i ≠ 0) : C(ThickPants, {z : ℂ // z ≠ 0}) :=
  ⟨fun p => ⟨flat p - centre i, flat_sub_centre_ne_zero hi p⟩,
    (continuous_flat.sub continuous_const).subtype_mk _⟩

/-- The inclusion of a piece. -/
def inclPiece (k : Bool ⊕ Fin 3) : C(piece k, ThickPants) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem boundsDisk_piece_inl {b : Bool} (γ : C(Circle, piece (Sum.inl b)))
    (hγ : Topology.IsEmbedding γ) (hn : ((inclPiece _).comp γ).Nullhomotopic) :
    Surface.BoundsDisk (range γ) := by
  have hC : Surface.IsSimpleClosedCurve (range γ) := ⟨γ, hγ, rfl⟩
  refine hC.boundsDisk_of_cell_subset (isEmbedding_flat_piece b) ?_
  rw [range_flat_piece]
  set j := fun p : piece (Sum.inl b) => flat p.1
  have hK : j '' range γ ⊆ planarPants := by
    rintro _ ⟨p, -, rfl⟩
    exact (range_flat_piece b).subset ⟨p, rfl⟩
  have hKb : j '' range γ ⊆ closedBall 0 outer := fun z hz =>
    mem_closedBall_zero_iff.2 (hK hz).1
  have hole : ∀ i : Fin 3, i ≠ 0 →
      (∀ z ∈ planarPants, wallRadius i plusLevel ≤ ‖z - centre i‖) →
      ∀ w ∈ Jordan.inside (j '' range γ), wallRadius i plusLevel ≤ ‖w - centre i‖ := by
    intro i hi hP w hw
    let η : C(Circle, {z : ℂ // z ≠ 0}) := (aroundHole hi).comp ((inclPiece _).comp γ)
    have hη : Topology.IsEmbedding η :=
      Topology.IsEmbedding.of_comp η.continuous continuous_subtype_val
        ((Homeomorph.subRight (centre i : ℂ)).isEmbedding.comp
          ((isEmbedding_flat_piece b).comp hγ))
    have h0 : (0 : ℂ) ∉ Jordan.inside (Subtype.val '' range η) :=
      (Surface.IsContractibleCurve.boundsDisk_punctured_plane
        ⟨η, hη, rfl, hn.comp_right (aroundHole hi)⟩).zero_notMem_inside
    have he : Subtype.val '' range η = Homeomorph.subRight (centre i : ℂ) '' (j '' range γ) := by
      simp only [← range_comp]
      rfl
    rw [he, Jordan.inside_image] at h0
    have hc : (centre i : ℂ) ∉ Jordan.inside (j '' range γ) := fun h =>
      h0 ⟨_, h, sub_self _⟩
    have hr : 0 < wallRadius i plusLevel :=
      wallRadius_pos i plusLevel_pos.le (plusLevel_lt_half.le.trans (by norm_num))
    have hdisj : Disjoint (ball (centre i : ℂ) (wallRadius i plusLevel)) (j '' range γ) :=
      disjoint_left.2 fun z hz hzK =>
        ((hP z (hK hzK)).trans_lt (by simpa [dist_eq_norm] using mem_ball.1 hz)).false
    have hc' : (centre i : ℂ) ∈ Jordan.outside (j '' range γ) :=
      (Jordan.mem_inside_or_mem_outside
        (disjoint_left.1 hdisj (mem_ball_self hr))).resolve_left hc
    by_contra hlt
    have hball : w ∈ ball (centre i : ℂ) (wallRadius i plusLevel) :=
      mem_ball.2 (by simpa [dist_eq_norm] using not_le.1 hlt)
    exact (Jordan.disjoint_inside_outside _).le_bot
      ⟨hw, Jordan.subset_outside_of_isPreconnected (convex_ball _ _).isPreconnected hdisj
        (mem_ball_self hr) hc' hball⟩
  rintro w (hw | hw)
  · refine ⟨mem_closedBall_zero_iff.1 (Jordan.inside_subset_closedBall hKb hw), ?_, ?_⟩
    · simpa [centre, inner] using
        hole 1 (by decide) (fun z hz => by simpa [centre, inner] using hz.2.1) w hw
    · simpa [centre, inner, wallRadius_two, sub_neg_eq_add] using hole 2 (by decide)
        (fun z hz => by simpa [centre, inner, wallRadius_two, sub_neg_eq_add] using hz.2.2) w hw
  · exact hK hw

theorem two_lt_norm_flat {p : ThickPants} (hp : p ∈ piece (Sum.inr 0)) : 2 < ‖flat p‖ := by
  have hl := minusLevel_pos.trans_le hp.2
  have e : ‖flat p‖ = wallRadius 0 (level 0 p.val) := by
    rw [← norm_fromCentre_eq_wallRadius, fromCentre_eq]
    simp [centre]
  rw [e, wallRadius]
  refine Real.lt_sqrt_of_sq_lt ?_
  simp [base, rate]
  linarith

/-- The position round the centre of a band. -/
def aroundBand (i : Fin 3) : C(piece (Sum.inr i), {z : ℂ // z ≠ 0}) :=
  ⟨fun p => ⟨fromCentre i p.1.val, fromCentre_ne_zero_of_mem p⟩,
    ((continuous_fromCentre i).comp (continuous_val.comp continuous_subtype_val)).subtype_mk _⟩

/-- On the outer band the winding round a hole is that round the middle. -/
theorem homotopic_aroundBand_zero :
    ContinuousMap.Homotopic ((aroundHole (i := 1) (by decide)).comp (inclPiece (Sum.inr 0)))
      (aroundBand 0) := by
  have hne : ∀ q : unitInterval × piece (Sum.inr (0 : Fin 3)),
      flat q.2.1 - (2 * (1 - (q.1 : ℝ)) : ℝ) ≠ 0 := fun q h => by
    have h2 := two_lt_norm_flat q.2.2
    rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_of_nonneg (by linarith [q.1.2.2])] at h2
    linarith [q.1.2.1]
  refine ⟨{
    toFun := fun q => ⟨_, hne q⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_flat.comp continuous_subtype_val).comp continuous_snd).sub
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))) _
    map_zero_left := fun p => Subtype.ext ?_
    map_one_left := fun p => Subtype.ext ?_ }⟩
  · simp [aroundHole, inclPiece, centre]
  · simp [aroundBand, fromCentre_eq, centre]

theorem nullhomotopic_aroundBand {i : Fin 3} (γ : C(Circle, piece (Sum.inr i)))
    (hn : ((inclPiece _).comp γ).Nullhomotopic) : ((aroundBand i).comp γ).Nullhomotopic := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨y, hy⟩ := hn.comp_right (aroundHole (i := 1) (by decide))
    exact ⟨y, ((homotopic_aroundBand_zero.comp (ContinuousMap.Homotopic.refl γ)).symm).trans hy⟩
  · have e : (aroundBand i).comp γ = (aroundHole hi).comp ((inclPiece _).comp γ) :=
      ContinuousMap.ext fun z => Subtype.ext (fromCentre_eq i _)
    exact e ▸ hn.comp_right _

theorem boundsDisk_piece_inr {i : Fin 3} (γ : C(Circle, piece (Sum.inr i)))
    (hγ : Topology.IsEmbedding γ) (hn : ((inclPiece _).comp γ).Nullhomotopic) :
    Surface.BoundsDisk (range γ) := by
  obtain ⟨a, ha⟩ := (nullhomotopic_aroundBand γ hn).comp_right Circle.ofNonzero
  have : ContractibleSpace (Icc (-bandHalf) bandHalf) :=
    (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (neg_le_self bandHalf_pos.le))
  let height : C(Circle, Icc (-bandHalf) bandHalf) :=
    ⟨fun z => (bandHomeo i (γ z)).2, by fun_prop⟩
  obtain ⟨u, hu⟩ := (id_nullhomotopic (Icc (-bandHalf) bandHalf)).comp_left height
  let δ : C(Circle, Circle × Icc (-bandHalf) bandHalf) :=
    ((Circle.ofNonzero.comp ((aroundBand i).comp γ))).prodMk height
  have hd : Surface.IsContractibleCurve (range δ) :=
    ⟨δ, (bandHomeo i).isEmbedding.comp hγ, rfl, (a, u),
      ha.prodMk (by simpa using hu)⟩
  have he : range δ = bandHomeo i '' range γ := by
    rw [← range_comp]
    rfl
  exact (Surface.boundsDisk_image_homeomorph (bandHomeo i) _).1
    (he ▸ hd.boundsDisk_circle_prod ordConnected_Icc)

/-- The surface `R(γ)` of the thickened pants is incompressible. -/
theorem isLoopIncompressible_surfaceR : Manifold3.IsLoopIncompressible sutures.surfaceR := by
  intro d hd hpre
  let δ : C(Circle, ThickPants) := (⟨d, hd.continuous⟩ : C(_, _)).comp Circle.toClosedBall
  have hn : δ.Nullhomotopic := Circle.nullhomotopic_of_extends_closedBall _
  have hrange : range δ = d '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [← Circle.range_toClosedBall, ← range_comp]
    rfl
  have hsub : range δ ⊆ sutures.surfaceR := by
    rw [hrange, ← hpre]
    exact image_preimage_subset _ _
  obtain ⟨k, hk⟩ := exists_subset_piece (isPreconnected_range δ.continuous) (range_nonempty _) hsub
  let γ : C(Circle, piece k) :=
    ⟨fun z => ⟨δ z, hk (mem_range_self z)⟩, δ.continuous.subtype_mk _⟩
  have hγ : Topology.IsEmbedding γ := Topology.IsEmbedding.of_comp γ.continuous
    continuous_subtype_val (hd.comp Circle.isEmbedding_toClosedBall)
  have hb : Surface.BoundsDisk (range γ) := by
    rcases k with b | i
    exacts [boundsDisk_piece_inl γ hγ hn, boundsDisk_piece_inr γ hγ hn]
  have himg : inclusion (piece_subset_surfaceR k) '' range γ =
      Subtype.val ⁻¹' (d '' {z | ‖(z : ℂ)‖ = 1}) := by
    rw [← range_comp, ← hrange]
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  exact himg ▸ hb.image (Topology.IsEmbedding.inclusion (piece_subset_surfaceR k))

end ThickPants

end Sutured
