/-
The standard markings of the four-holed sphere, related by a fusion.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.LegoGraph.Witnesses.FourHoledSphere
import Canon.Surface.LegoGraph.Witnesses.FusionCharts

/-!
# The standard fusion

The circle `|z + 1| = 2` with its lowest point and the six standard arcs is a marking of the
standard four-holed sphere; the mirror in the imaginary axis gives the marking with the circle
`|z - 1| = 2`, and the two differ by a fusion move.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface.FusionWitness

open Planar (pantsHoles fourHoles mirror fusionCurve fusionPoint fusionSeams leftPoint rightPoint
  outerPoint)

/-- The mirror as a linear homeomorphism. -/
def mirrorEquiv : ℂ ≃L[ℝ] ℂ :=
  Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

theorem coe_mirrorEquiv : ⇑mirrorEquiv = mirror := rfl

theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

theorem norm_mirror_sub (z a : ℂ) : ‖mirror z - a‖ = ‖z - mirror a‖ := by
  conv_lhs => rw [← mirror_mirror a, ← coe_mirrorEquiv, ← map_sub, coe_mirrorEquiv, mirror,
    norm_neg, RCLike.norm_conj]

theorem mirror_image_mirror (s : Set ℂ) : mirror '' (mirror '' s) = s := by
  simp [image_image, mirror_mirror]

theorem mirror_image_sphere (a : ℂ) (r : ℝ) : mirror '' sphere a r = sphere (mirror a) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_iff_norm] at hw ⊢
    rwa [norm_mirror_sub, mirror_mirror]
  · intro hz
    refine ⟨mirror z, ?_, mirror_mirror z⟩
    rw [mem_sphere_iff_norm] at hz ⊢
    rwa [norm_mirror_sub]

theorem mirror_mem_openHoledDisc_pants {z : ℂ} :
    mirror z ∈ Planar.openHoledDisc 2 pantsHoles ↔ z ∈ Planar.openHoledDisc 2 pantsHoles := by
  have h0 := norm_mirror_sub z 0
  have h1 := norm_mirror_sub z (-1)
  have h2 := norm_mirror_sub z 1
  simp [mirror] at h0 h1 h2
  simp only [Planar.mem_openHoledDisc_pants, mirror, norm_neg, RCLike.norm_conj, h1, h2]
  tauto

theorem mirror_mem_inner {z : ℂ} : mirror z ∈ sphere4.inner ↔ z ∈ sphere4.inner := by
  have h0 := norm_mirror_sub z 0
  have h1 := norm_mirror_sub z (-2)
  have h2 := norm_mirror_sub z 2
  simp [mirror, map_ofNat] at h0 h1 h2
  simp only [inner_eq, mem_openHoledDisc_iff, mirror, norm_neg, RCLike.norm_conj, h1, h2]
  tauto

/-- A homeomorphism of the plane which fixes the outer lowest point, keeps the open pair of pants
and fixes or exchanges the two other lowest points carries seams to seams. -/
theorem isPantsSeams_map (g : ℂ ≃ₜ ℂ)
    (hg : ∀ z, g z ∈ Planar.openHoledDisc 2 pantsHoles ↔ z ∈ Planar.openHoledDisc 2 pantsHoles)
    (hl : g leftPoint = rightPoint) (hr : g rightPoint = leftPoint) (ho : g outerPoint = outerPoint)
    {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) :
    Planar.IsPantsSeams ((fun s => g '' s) '' T) := by
  have harc : ∀ {A : Set ℂ} {p q : ℂ}, Planar.IsPantsArc A p q →
      Planar.IsPantsArc (g '' A) (g p) (g q) := by
    rintro A p q ⟨γ, hγ, rfl, h0, h1, hi⟩
    exact ⟨g ∘ γ, g.isEmbedding.comp hγ, range_comp g γ, by simp [h0], by simp [h1],
      fun t a b => (hg _).2 (hi t a b)⟩
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := hT
  refine ⟨g '' A, g '' C, g '' B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hl, hr] using (harc hA).symm
  · simpa [hr, ho] using harc hC
  · simpa [hl, ho] using harc hB
  · rw [← image_inter g.injective, hAC, image_singleton, hr]
  · rw [← image_inter g.injective, hAB, image_singleton, hl]
  · rw [← image_inter g.injective, inter_comm, hBC, image_singleton, ho]
  · simp [image_insert_eq, pair_comm]

/-- The map `ψ` is a chart in the plane of the piece `W` which lies along the curve `c` through
`p`. -/
def IsPiece (ψ : ℂ ≃ₜ ℂ) (W c : Set ℂ) (p : ℂ) : Prop :=
  (∀ z, IsOrientationPreservingAt ψ z) ∧
    (∀ z, ψ z ∈ W ↔ z ∈ Planar.openHoledDisc 2 pantsHoles) ∧
    (∀ C ∈ Planar.circles 2 pantsHoles, ψ '' C = c ∨ ψ '' C ∈ Planar.circles 4 fourHoles) ∧
    MapsTo ψ (Planar.vertices 2 pantsHoles) (insert p (Planar.vertices 4 fourHoles)) ∧
    ∃ v ∈ Planar.vertices 2 pantsHoles, ψ v = p

/-- The curve `c` with its point `p` cuts the open four-holed sphere into the open sets `WA` and
`WB`. -/
def IsCut (c : Set ℂ) (p : ℂ) (WA WB : Set ℂ) : Prop :=
  c ⊆ sphere4.inner ∧ p ∈ c ∧ IsPreconnected c ∧ IsSimpleClosedCurve (lift '' c) ∧ IsOpen WA ∧
    IsOpen WB ∧ Disjoint WA WB ∧ sphere4.inner \ c = WA ∪ WB

theorem image_open {ψ : ℂ ≃ₜ ℂ} {W c : Set ℂ} {p : ℂ} (h : IsPiece ψ W c p) :
    ψ '' Planar.openHoledDisc 2 pantsHoles = W := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h.2.1 z).2 hz
  · intro hw
    exact ⟨ψ.symm w, (h.2.1 _).1 (by rwa [ψ.apply_symm_apply]), ψ.apply_symm_apply w⟩

/-- The chart maps the closed pair of pants to the piece, the curve and the boundary. -/
theorem mapsTo_carrier {ψ : ℂ ≃ₜ ℂ} {W c : Set ℂ} {p : ℂ} (h : IsPiece ψ W c p) {z : ℂ}
    (hz : z ∈ PantsModel.pants.carrier) :
    ψ z ∈ W ∪ c ∪ (sphere4.carrier \ sphere4.inner) := by
  by_cases hzi : z ∈ PantsModel.pants.inner
  · exact Or.inl (Or.inl ((h.2.1 z).2 (PantsModel.inner_eq ▸ hzi)))
  obtain ⟨k, hk⟩ := PantsModel.pants.mem_sdiff_inner.1 ⟨hz, hzi⟩
  have hm := mem_image_of_mem ψ hk
  rcases h.2.2.1 _ (PantsModel.circles_eq ▸ mem_range_self k) with e | e
  · exact Or.inl (Or.inr (e ▸ hm))
  · obtain ⟨j, hj⟩ := circles_eq ▸ e
    rw [← hj] at hm
    exact Or.inr (sphere4.mem_sdiff_inner.2 ⟨j, hm⟩)

theorem cut_complement {c : Set ℂ} (hc : c ⊆ sphere4.inner) :
    ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ {lift '' c})ᶜ = Subtype.val ⁻¹' (sphere4.inner \ c) := by
  rw [sUnion_singleton, lift_image (hc.trans sphere4.inner_subset_carrier), boundary_eq]
  ext q
  simp

theorem subset_carrier {c : Set ℂ} {p : ℂ} {W W' : Set ℂ} (hc : IsCut c p W W') :
    W ⊆ sphere4.carrier :=
  fun _ hw => sphere4.inner_subset_carrier (hc.2.2.2.2.2.2.2.symm.subset (Or.inl hw)).1

theorem isCut_symm {c : Set ℂ} {p : ℂ} {W W' : Set ℂ} (hc : IsCut c p W W') :
    IsCut c p W' W := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨h1, h2, h3, h4, h6, h5, h7.symm, h8.trans (union_comm _ _)⟩

/-- The lifted chart is a chart of a piece of the cut four-holed sphere. -/
theorem isPieceChart {ψ : ℂ ≃ₜ ℂ} {W W' c : Set ℂ} {p : ℂ} (hc : IsCut c p W W')
    (h : IsPiece ψ W c p) :
    IsPieceChart eSurface {lift '' c} ({lift p} ∪ eSurface.markedPoints) 2 pantsHoles
      (lift ∘ ψ) := by
  have hW := subset_carrier hc
  have hcar : ∀ z ∈ Planar.holedDisc 2 pantsHoles, ψ z ∈ sphere4.carrier := fun z hz => by
    rcases mapsTo_carrier h (PantsModel.carrier_eq ▸ hz) with (e | e) | e
    · exact hW e
    · exact sphere4.inner_subset_carrier (hc.1 e)
    · exact e.1
  have himg : (lift ∘ ψ) '' Planar.openHoledDisc 2 pantsHoles = Subtype.val ⁻¹' W := by
    rw [image_comp, image_open h, lift_image hW]
  have hconn : IsPreconnected W :=
    image_open h ▸ (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image ψ
      ψ.continuous.continuousOn
  obtain ⟨hcI, -, -, -, hoW, hoW', hdis, hsplit⟩ := hc
  refine ⟨continuousOn_lift.comp ψ.continuous.continuousOn hcar, ?_, ?_, ?_, fun C hC => ⟨?_, ?_⟩,
    ?_⟩
  · exact injOn_lift.comp ψ.injective.injOn fun z hz => hW ((h.2.1 z).2 hz)
  · have h0 : (0 : ℂ) ∈ Planar.openHoledDisc 2 pantsHoles := by
      rw [Planar.mem_openHoledDisc_pants]
      norm_num
    let q : Sphere4 := ⟨ψ 0, hW ((h.2.1 0).2 h0)⟩
    refine ⟨q, ?_, ?_⟩
    · rw [cut_complement hcI, hsplit]
      exact Or.inl ((h.2.1 0).2 h0)
    · rw [himg, cut_complement hcI, hsplit]
      have hq : (q : ℂ) ∈ W := (h.2.1 0).2 h0
      refine subset_antisymm (IsPreconnected.subset_connectedComponentIn ?_ hq
        (preimage_mono subset_union_left)) fun w hw => ?_
      · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
          Subtype.image_preimage_coe, inter_eq_right.2 hW]
        exact hconn
      · have hcc := (isPreconnected_connectedComponentIn
          (F := (Subtype.val ⁻¹' (W ∪ W') : Set Sphere4)) (x := q)).image
          Subtype.val continuous_subtype_val.continuousOn
        have hsub := hcc.subset_left_of_subset_union hoW hoW' hdis
          (image_subset_iff.2 (connectedComponentIn_subset _ _))
          ⟨q, mem_image_of_mem _ (mem_connectedComponentIn (Or.inl hq)), hq⟩
        exact hsub (mem_image_of_mem _ hw)
  · intro z hz
    have hin : ψ z ∈ sphere4.inner := (hsplit.symm.subset (Or.inl ((h.2.1 z).2 hz))).1
    obtain ⟨A, hA, hdeg⟩ := preservesOrientationAt_lift hin
    exact ⟨A, hA, hdeg.comp (h.1 z)⟩
  · rcases h.2.2.1 C hC with e | e
    · exact injOn_lift.comp ψ.injective.injOn fun z hz =>
        sphere4.inner_subset_carrier (hcI (e ▸ mem_image_of_mem ψ hz))
    · obtain ⟨j, hj⟩ := circles_eq ▸ e
      exact injOn_lift.comp ψ.injective.injOn fun z hz =>
        sphere4.sphere_subset_carrier j (hj.symm.subset (mem_image_of_mem ψ hz))
  · rw [image_comp]
    rcases h.2.2.1 C hC with e | e
    · exact Or.inl (by rw [e]; exact rfl)
    · exact Or.inr (isBoundaryCircle_lift e)
  · intro z hz
    rcases h.2.2.2.1 hz with e | e
    · exact Or.inl (by rw [Function.comp_apply, e]; exact rfl)
    · refine Or.inr ?_
      obtain ⟨k, hk⟩ := vertices_eq ▸ e
      change (lift (ψ z) : Sphere4) ∈ Subtype.val ⁻¹' Planar.vertices 4 fourHoles
      rwa [mem_preimage, val_lift (hk ▸ vertex_mem_carrier k)]

/-- An arc of a seam set meets its own piece and not the other one. -/
theorem seam_meets_only {ψ : ℂ ≃ₜ ℂ} {W W' c : Set ℂ} {p : ℂ} (hc : IsCut c p W W')
    (h : IsPiece ψ W c p) {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) {A : Set ℂ}
    (hA : A ∈ T) :
    (lift '' (ψ '' A) ∩ Subtype.val ⁻¹' W).Nonempty ∧
      Disjoint (lift '' (ψ '' A)) (Subtype.val ⁻¹' W') := by
  obtain ⟨hsub, z, hzA, hz⟩ := PantsModel.seams_subset hT hA
  obtain ⟨hcI, -, -, -, -, -, hdis, hsplit⟩ := id hc
  have hzW : ψ z ∈ W := (h.2.1 z).2 (PantsModel.inner_eq ▸ hz)
  refine ⟨⟨lift (ψ z), mem_image_of_mem _ (mem_image_of_mem _ hzA), ?_⟩, ?_⟩
  · rwa [mem_preimage, val_lift (subset_carrier hc hzW)]
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ huW'
    have hu' : ψ u ∈ sphere4.carrier := by
      rcases mapsTo_carrier h (hsub hu) with (e | e) | e
      · exact subset_carrier hc e
      · exact sphere4.inner_subset_carrier (hcI e)
      · exact e.1
    rw [mem_preimage, val_lift hu'] at huW'
    have hin := hsplit.symm.subset (Or.inr huW')
    rcases mapsTo_carrier h (hsub hu) with (e | e) | e
    · exact disjoint_left.1 hdis e huW'
    · exact hin.2 e
    · exact e.2 hin.1

/-- The seams of the two pieces. -/
def seams (ψA ψB : ℂ ≃ₜ ℂ) (TA TB : Set (Set ℂ)) : Set (Set Sphere4) :=
  (fun s => lift '' s) '' ((fun s => ψA '' s) '' TA ∪ (fun s => ψB '' s) '' TB)

/-- The seams of a piece are those which meet it. -/
theorem seamsIn_eq {ψA ψB : ℂ ≃ₜ ℂ} {WA WB c : Set ℂ} {p : ℂ} (hc : IsCut c p WA WB)
    (hA : IsPiece ψA WA c p) (hB : IsPiece ψB WB c p) {TA TB : Set (Set ℂ)}
    (hTA : Planar.IsPantsSeams TA) (hTB : Planar.IsPantsSeams TB) :
    seamsIn (seams ψA ψB TA TB) ((lift ∘ ψA) '' Planar.openHoledDisc 2 pantsHoles) =
      (fun s => (lift ∘ ψA) '' s) '' TA := by
  have himg : (lift ∘ ψA) '' Planar.openHoledDisc 2 pantsHoles = Subtype.val ⁻¹' WA := by
    rw [image_comp, image_open hA, lift_image (subset_carrier hc)]
  rw [himg]
  ext L
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hne⟩
    rcases hs with ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩
    · exact ⟨A, hA', image_comp _ _ _⟩
    · exact absurd ((seam_meets_only (isCut_symm hc) hB hTB hA').2.inter_eq) hne.ne_empty
  · rintro ⟨A, hA', rfl⟩
    refine ⟨⟨ψA '' A, Or.inl (mem_image_of_mem _ hA'), (image_comp _ _ _).symm⟩, ?_⟩
    beta_reduce
    rw [image_comp]
    exact (seam_meets_only hc hA hTA hA').1

theorem seams_comm (ψA ψB : ℂ ≃ₜ ℂ) (TA TB : Set (Set ℂ)) :
    seams ψA ψB TA TB = seams ψB ψA TB TA := by
  rw [seams, seams, union_comm]

/-- The marking with the curve `c`, the point `p` and seams in the two pieces. -/
def markingOf {ψA ψB : ℂ ≃ₜ ℂ} {WA WB c : Set ℂ} {p : ℂ} (hc : IsCut c p WA WB)
    (hA : IsPiece ψA WA c p) (hB : IsPiece ψB WB c p) {TA TB : Set (Set ℂ)}
    (hTA : Planar.IsPantsSeams TA) (hTB : Planar.IsPantsSeams TB) : Marking eSurface where
  curves := {lift '' c}
  points := {lift p}
  seams := seams ψA ψB TA TB
  finite_curves := finite_singleton _
  isSimpleClosedCurve := by rintro _ rfl; exact hc.2.2.2.1
  pairwise_disjoint := pairwise_singleton _ _
  disjoint_boundary := by
    rintro _ rfl
    rw [lift_image (hc.1.trans sphere4.inner_subset_carrier), boundary_eq, disjoint_left]
    exact fun q hq hb => hb.2 (hc.1 hq)
  points_subset := by
    rw [sUnion_singleton, singleton_subset_iff]
    exact mem_image_of_mem _ hc.2.1
  existsUnique_point := by
    rintro _ rfl
    exact ⟨lift p, ⟨rfl, mem_image_of_mem _ hc.2.1⟩, fun q hq => hq.1⟩
  exists_pants x hx := by
    rw [cut_complement hc.1, mem_preimage, hc.2.2.2.2.2.2.2] at hx
    rcases hx with hx | hx
    · refine ⟨lift ∘ ψA, TA, isPieceChart hc hA, ?_, hTA, seamsIn_eq hc hA hB hTA hTB⟩
      rw [image_comp, image_open hA, lift_image (subset_carrier hc)]
      exact hx
    · refine ⟨lift ∘ ψB, TB, isPieceChart (isCut_symm hc) hB, ?_, hTB, ?_⟩
      · rw [image_comp, image_open hB, lift_image (subset_carrier (isCut_symm hc))]
        exact hx
      · rw [seams_comm]
        exact seamsIn_eq (isCut_symm hc) hB hA hTB hTA
  seam_meets := by
    rw [cut_complement hc.1, hc.2.2.2.2.2.2.2]
    rintro _ ⟨_, ⟨A, hA', rfl⟩ | ⟨A, hA', rfl⟩, rfl⟩
    · obtain ⟨q, hq, hq'⟩ := (seam_meets_only hc hA hTA hA').1
      exact ⟨q, hq, Or.inl hq'⟩
    · obtain ⟨q, hq, hq'⟩ := (seam_meets_only (isCut_symm hc) hB hTB hA').1
      exact ⟨q, hq, Or.inr hq'⟩

/-- The chart of the inner piece of the standard cut. -/
def innerChart : ℂ ≃ₜ ℂ :=
  Homeomorph.addRight (-1)

/-- The inner piece of the standard cut. -/
def innerPiece : Set ℂ :=
  {w | ‖w + 1‖ < 2 ∧ 1 / 2 < ‖w + 2‖ ∧ 1 / 2 < ‖w‖}

theorem fusionCurve_subset_inner : fusionCurve ⊆ sphere4.inner := by
  intro z hz
  rw [fusionCurve, mem_sphere_iff_norm, sub_neg_eq_add] at hz
  rw [inner_eq, mem_openHoledDisc_iff]
  have h0 := norm_sub_le (z + 1) (1 : ℂ)
  have h1 := norm_sub_norm_le (z + 1) (-1 : ℂ)
  have h2 := norm_sub_norm_le (z + 1) (1 : ℂ)
  have h3 := norm_sub_norm_le (3 : ℂ) (z + 1)
  simp at h0 h1 h2 h3
  ring_nf at *
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [show -2 + z = -(2 - z) by ring, norm_neg]
  linarith

theorem isSimpleClosedCurve_fusionCurve : IsSimpleClosedCurve (lift '' fusionCurve) := by
  have hm : ∀ z : Circle, -1 + 2 * (z : ℂ) ∈ fusionCurve := fun z => by
    rw [fusionCurve, mem_sphere_iff_norm, show -1 + 2 * (z : ℂ) - -1 = 2 * z by ring, norm_mul,
      Complex.norm_ofNat, Circle.norm_coe, mul_one]
  have hm' := fun z => sphere4.inner_subset_carrier (fusionCurve_subset_inner (hm z))
  have hc : Continuous fun z : Circle => lift (-1 + 2 * (z : ℂ)) :=
    continuousOn_lift.comp_continuous (by fun_prop) hm'
  refine ⟨_, (hc.isClosedEmbedding fun z w h => ?_).isEmbedding, ?_⟩
  · have h' := injOn_lift (hm' z) (hm' w) h
    exact Subtype.ext (mul_left_cancel₀ two_ne_zero (add_left_cancel h'))
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem _ (hm z)
    · rintro ⟨w, hw, rfl⟩
      rw [fusionCurve, mem_sphere_iff_norm] at hw
      refine ⟨⟨(w - -1) / 2, mem_sphere_zero_iff_norm.2 ?_⟩, congrArg lift ?_⟩
      · rw [norm_div, hw, Complex.norm_ofNat, div_self two_ne_zero]
      · simp; ring

theorem inner_diff_fusionCurve : sphere4.inner \ fusionCurve = innerPiece ∪ outerPiece := by
  ext z
  simp only [Set.mem_sdiff, inner_eq, mem_openHoledDisc_iff, fusionCurve, mem_sphere_iff_norm,
    sub_neg_eq_add, mem_union, innerPiece, outerPiece, mem_ofPred_eq]
  have h0 := norm_sub_le (z + 1) (1 : ℂ)
  have h1 := norm_sub_norm_le (z + 1) (-1 : ℂ)
  have h2 := norm_sub_norm_le (z + 1) (1 : ℂ)
  have h3 := norm_sub_norm_le (3 : ℂ) (z + 1)
  simp only [add_sub_cancel_right, sub_neg_eq_add, norm_neg, norm_one, Complex.norm_ofNat,
    show (3 : ℂ) - (z + 1) = -(z - 2) by ring, show z + 1 + 1 = z + 2 by ring] at h0 h1 h2 h3
  constructor
  · rintro ⟨⟨a, b, d, e⟩, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, b, d⟩
    · exact Or.inr ⟨a, h, e⟩
  · rintro (⟨a, b, d⟩ | ⟨a, b, d⟩)
    · exact ⟨⟨by linarith, b, d, by linarith⟩, a.ne⟩
    · exact ⟨⟨a, by linarith, by linarith, d⟩, b.ne'⟩

theorem fusionPoint_mem : fusionPoint ∈ fusionCurve := by
  rw [fusionCurve, mem_sphere_iff_norm,
    show fusionPoint - -1 = -(2 * Complex.I) by rw [fusionPoint]; ring]
  simp

theorem isCut_fusion : IsCut fusionCurve fusionPoint innerPiece outerPiece := by
  refine ⟨fusionCurve_subset_inner, fusionPoint_mem,
    isPreconnected_sphere (Complex.rank_real_complex.symm ▸ Cardinal.one_lt_two) _ _,
    isSimpleClosedCurve_fusionCurve, ?_, ?_, ?_, inner_diff_fusionCurve⟩
  · exact (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const))
      continuous_const).inter ((isOpen_lt continuous_const
        (continuous_norm.comp (continuous_id.add continuous_const))).inter
          (isOpen_lt continuous_const continuous_norm))
  · exact (isOpen_lt continuous_norm continuous_const).inter ((isOpen_lt continuous_const
      (continuous_norm.comp (continuous_id.add continuous_const))).inter
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
  · exact disjoint_left.2 fun z ha hb => absurd hb.2.1 (not_lt.2 ha.1.le)

theorem circles_pants : Planar.circles 2 pantsHoles =
    {sphere 0 2, sphere (-1) (1 / 2), sphere 1 (1 / 2)} := by
  simp [Planar.circles, pantsHoles, image_insert_eq]

theorem circles_four : Planar.circles 4 fourHoles =
    {sphere 0 4, sphere (-2) (1 / 2), sphere 0 (1 / 2), sphere 2 (1 / 2)} := by
  simp [Planar.circles, fourHoles, image_insert_eq]

theorem vertices_pants : Planar.vertices 2 pantsHoles = {outerPoint, leftPoint, rightPoint} :=
  PantsModel.vertices_eq

theorem vertices_four : Planar.vertices 4 fourHoles =
    {-4 * Complex.I, -2 - Complex.I / 2, -Complex.I / 2, 2 - Complex.I / 2} := by
  rw [vertices_eq]
  ext z
  simp [vertex]
  tauto

theorem isPiece_inner : IsPiece innerChart innerPiece fusionCurve fusionPoint := by
  have himg : ∀ a r, innerChart '' sphere a r = sphere (a - 1) r := fun a r => by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [innerChart, mem_sphere_iff_norm, sub_eq_add_neg, add_comm, add_left_comm] using hw
    · intro hz
      refine ⟨z + 1, ?_, by simp [innerChart]⟩
      rw [mem_sphere_iff_norm] at hz ⊢
      rwa [show z + 1 - a = z - (a - 1) by ring]
  refine ⟨fun z => isOrientationPreservingAt_add_right (-1) z, fun z => ?_, fun C hC => ?_, ?_,
    outerPoint, by simp [vertices_pants], ?_⟩
  · rw [Planar.mem_openHoledDisc_pants]
    change ‖z + -1 + 1‖ < 2 ∧ 1 / 2 < ‖z + -1 + 2‖ ∧ 1 / 2 < ‖z + -1‖ ↔ _
    rw [show z + -1 + 1 = z by ring, show z + -1 + 2 = z + 1 by ring, ← sub_eq_add_neg]
  · rw [circles_pants] at hC
    simp only [mem_insert_iff, mem_singleton_iff] at hC
    rw [circles_four]
    rcases hC with rfl | rfl | rfl <;> rw [himg]
    · exact Or.inl (by rw [zero_sub]; rfl)
    · exact Or.inr (by rw [show (-1 - 1 : ℂ) = -2 by norm_num]; simp)
    · exact Or.inr (by simp)
  · rw [vertices_pants, vertices_four]
    rintro z (rfl | rfl | rfl)
    · exact Or.inl (by simp [innerChart, fusionPoint, outerPoint]; ring)
    · exact Or.inr (Or.inr (Or.inl (by simp [innerChart, leftPoint]; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [innerChart, rightPoint]; ring))))
  · simp [innerChart, fusionPoint, outerPoint]; ring

theorem outerChart_outerPoint : outerChart outerPoint = -4 * Complex.I := by
  rw [outerChart_outer (by simp [outerPoint])]
  simp [outerPoint]; ring

theorem outerChart_leftPoint : outerChart leftPoint = fusionPoint := by
  rw [outerChart_left (by
    rw [leftPoint, show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
    simp)]
  simp only [leftPoint, fusionPoint]; ring

theorem outerChart_rightPoint : outerChart rightPoint = 2 - Complex.I / 2 := by
  rw [outerChart_right (by simp [rightPoint])]
  simp only [rightPoint]; ring

theorem isPiece_outer : IsPiece outerChart outerPiece fusionCurve fusionPoint := by
  refine ⟨isOrientationPreservingAt_outerChart, fun z => outerChart_mem_iff, fun C hC => ?_, ?_,
    leftPoint, by simp [vertices_pants], outerChart_leftPoint⟩
  · rw [circles_pants] at hC
    simp only [mem_insert_iff, mem_singleton_iff] at hC
    rw [circles_four]
    rcases hC with rfl | rfl | rfl
    · refine Or.inr (Or.inl ?_)
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        rw [outerChart_outer hw.ge, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat, hw]
        norm_num
      · intro hz
        rw [mem_sphere_zero_iff_norm] at hz
        have h2 : ‖z / 2‖ = 2 := by rw [norm_div, hz, Complex.norm_ofNat]; norm_num
        exact ⟨z / 2, mem_sphere_zero_iff_norm.2 h2, by rw [outerChart_outer h2.ge]; ring⟩
    · refine Or.inl ?_
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm, sub_neg_eq_add] at hw
        rw [outerChart_left hw.le, fusionCurve, mem_sphere_iff_norm,
          show 4 * w + 3 - -1 = 4 * (w + 1) by ring, norm_mul, Complex.norm_ofNat, hw]
        norm_num
      · intro hz
        rw [fusionCurve, mem_sphere_iff_norm] at hz
        have h2 : ‖(z - 3) / 4 + 1‖ = 1 / 2 := by
          rw [show (z - 3) / 4 + 1 = (z - -1) / 4 by ring, norm_div, hz, Complex.norm_ofNat]
          norm_num
        refine ⟨(z - 3) / 4, ?_, by rw [outerChart_left h2.le]; ring⟩
        rwa [mem_sphere_iff_norm, sub_neg_eq_add]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rw [mem_singleton_iff]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm] at hw
        rwa [outerChart_right hw.le, mem_sphere_iff_norm, show w + 1 - 2 = w - 1 by ring]
      · intro hz
        rw [mem_sphere_iff_norm] at hz
        refine ⟨z - 1, ?_, ?_⟩
        · rwa [mem_sphere_iff_norm, show z - 1 - 1 = z - 2 by ring]
        · rw [outerChart_right (by rw [show z - 1 - 1 = z - 2 by ring]; exact hz.le)]
          ring
  · rw [vertices_pants, vertices_four]
    rintro z (rfl | rfl | rfl)
    · exact Or.inr (Or.inl outerChart_outerPoint)
    · exact Or.inl outerChart_leftPoint
    · exact Or.inr (Or.inr (Or.inr (Or.inr outerChart_rightPoint)))

/-- The bent seam of the outer piece. -/
def bent : Set ℂ :=
  segment ℝ fusionPoint (1 - 2 * Complex.I) ∪
    segment ℝ (1 - 2 * Complex.I) (2 - Complex.I / 2)

/-- The bent seam as a graph over the real axis. -/
def bentPath (t : ℝ) : ℂ :=
  ⟨-1 + 3 * t, max (-2) (-2 + 3 / 2 * (3 * t - 2))⟩

theorem range_bentPath : range (fun t : unitInterval => bentPath t) = bent := by
  ext z
  constructor
  · rintro ⟨⟨t, ht0, ht1⟩, rfl⟩
    rcases le_total t (2 / 3) with h | h
    · refine Or.inl ?_
      rw [segment_eq_image_lineMap]
      refine ⟨3 * t / 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Complex.ext
      · simp [bentPath, AffineMap.lineMap_apply_module, fusionPoint]
        ring
      · change _ = max (-2 : ℝ) _
        rw [max_eq_left (by linarith)]
        simp [AffineMap.lineMap_apply_module, fusionPoint]
        ring
    · refine Or.inr ?_
      rw [segment_eq_image_lineMap]
      refine ⟨3 * t - 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Complex.ext
      · simp [bentPath, AffineMap.lineMap_apply_module]
        ring
      · change _ = max (-2 : ℝ) _
        rw [max_eq_right (by linarith)]
        simp [AffineMap.lineMap_apply_module]
        ring
  · rintro (hz | hz) <;> rw [segment_eq_image_lineMap] at hz <;>
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
    · refine ⟨⟨2 * s / 3, by linarith, by linarith⟩, ?_⟩
      apply Complex.ext
      · simp [bentPath, AffineMap.lineMap_apply_module, fusionPoint]
        ring
      · change max (-2 : ℝ) _ = _
        rw [max_eq_left (by linarith)]
        simp [AffineMap.lineMap_apply_module, fusionPoint]
        ring
    · refine ⟨⟨(s + 2) / 3, by linarith, by linarith⟩, ?_⟩
      apply Complex.ext
      · simp [bentPath, AffineMap.lineMap_apply_module]
        ring
      · change max (-2 : ℝ) _ = _
        rw [max_eq_right (by linarith)]
        simp [AffineMap.lineMap_apply_module]
        ring

theorem mem_outerPiece {z : ℂ} (h0 : z.re * z.re + z.im * z.im < 16)
    (h1 : 4 < (z.re + 1) * (z.re + 1) + z.im * z.im)
    (h2 : 1 / 4 < (z.re - 2) * (z.re - 2) + z.im * z.im) : z ∈ outerPiece := by
  have e0 := Complex.sq_norm z
  have e1 := Complex.sq_norm (z + 1)
  have e2 := Complex.sq_norm (z - 2)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, add_zero, sub_zero]
    at e0 e1 e2
  exact ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg (z + 1)],
    by nlinarith [norm_nonneg (z - 2)]⟩

/-- An arc of the outer piece, read back by the chart, is an arc of the pair of pants. -/
theorem isPantsArc_preimage {γ : ℝ → ℂ} (hγ : Continuous γ) (hinj : InjOn γ (Icc 0 1))
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ outerPiece) :
    Planar.IsPantsArc (outerChart.symm '' range fun t : unitInterval => γ t)
      (outerChart.symm (γ 0)) (outerChart.symm (γ 1)) := by
  refine ⟨fun t => outerChart.symm (γ t), ?_, (range_comp outerChart.symm _), rfl, rfl,
    fun t h0 h1 => ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) fun s t e => ?_).isEmbedding
    exact Subtype.ext (hinj s.2 t.2 (outerChart.symm.injective e))
  · rw [← outerChart_mem_iff, outerChart.apply_symm_apply]
    exact hi t ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩

theorem range_lineMap (p q : ℂ) :
    range (fun t : unitInterval => AffineMap.lineMap p q (t : ℝ)) = segment ℝ p q := by
  rw [segment_eq_image_lineMap, ← Subtype.range_val (s := Icc (0 : ℝ) 1), ← range_comp]
  rfl

/-- The seams of the outer piece read back by its chart. -/
def outerSeams : Set (Set ℂ) :=
  (fun s => outerChart.symm '' s) ''
    {bent, segment ℝ fusionPoint (-4 * Complex.I),
      segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)}

theorem isPantsSeams_outerSeams : Planar.IsPantsSeams outerSeams := by
  have hl : outerChart.symm fusionPoint = leftPoint :=
    outerChart.symm_apply_eq.2 outerChart_leftPoint.symm
  have hr : outerChart.symm (2 - Complex.I / 2) = rightPoint :=
    outerChart.symm_apply_eq.2 outerChart_rightPoint.symm
  have ho : outerChart.symm (-4 * Complex.I) = outerPoint :=
    outerChart.symm_apply_eq.2 outerChart_outerPoint.symm
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, by rw [outerSeams, image_insert_eq, image_insert_eq,
    image_singleton]⟩
  · have h := isPantsArc_preimage (γ := bentPath) ?_ ?_ ?_
    · rw [range_bentPath] at h
      have e0 : bentPath 0 = fusionPoint := by
        apply Complex.ext <;> simp [bentPath, fusionPoint]
      have e1 : bentPath 1 = 2 - Complex.I / 2 := by
        apply Complex.ext <;> simp [bentPath] <;> norm_num
      rwa [e0, e1, hl, hr] at h
    · have hc : Continuous fun t : ℝ => ((-1 + 3 * t : ℝ) : ℂ) +
          ((max (-2) (-2 + 3 / 2 * (3 * t - 2)) : ℝ) : ℂ) * Complex.I := by fun_prop
      exact hc.congr fun t => (Complex.mk_eq_add_mul_I _ _).symm
    · intro s _ t _ e
      have := congrArg Complex.re e
      simp [bentPath] at this
      linarith
    · rintro t ⟨h0, h1⟩
      refine mem_outerPiece ?_ ?_ ?_ <;> simp only [bentPath] <;>
        rcases le_total (-2 + 3 / 2 * (3 * t - 2)) (-2 : ℝ) with h | h <;>
        first
        | (rw [max_eq_left h]; nlinarith)
        | (rw [max_eq_right h]; nlinarith)
  · have h := isPantsArc_preimage (γ := AffineMap.lineMap fusionPoint (-4 * Complex.I))
      AffineMap.lineMap_continuous ?_ ?_
    · rwa [range_lineMap, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hl, ho] at h
    · refine (AffineMap.lineMap_injective ℝ fun e => ?_).injOn
      have := congrArg Complex.re e
      simp [fusionPoint] at this
    · rintro t ⟨h0, h1⟩
      refine mem_outerPiece ?_ ?_ ?_ <;>
        simp [AffineMap.lineMap_apply_module, fusionPoint] <;> nlinarith
  · have h := isPantsArc_preimage (γ := AffineMap.lineMap (2 - Complex.I / 2) (-4 * Complex.I))
      AffineMap.lineMap_continuous ?_ ?_
    · rwa [range_lineMap, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hr, ho] at h
    · refine (AffineMap.lineMap_injective ℝ fun e => ?_).injOn
      have := congrArg Complex.re e
      simp at this
    · rintro t ⟨h0, h1⟩
      refine mem_outerPiece ?_ ?_ ?_ <;>
        simp [AffineMap.lineMap_apply_module] <;> nlinarith
  · rw [← image_inter outerChart.symm.injective, ← hl, ← image_singleton]
    congr 1
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨Or.inl (left_mem_segment ℝ _ _),
      left_mem_segment ℝ _ _⟩)
    rintro z ⟨ha | ha, hb⟩ <;> rw [segment_eq_image_lineMap] at ha hb <;>
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha <;> obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := hb <;>
      rw [Complex.ext_iff] at h <;>
      simp [AffineMap.lineMap_apply_module, fusionPoint] at h <;>
      rw [mem_singleton_iff, Complex.ext_iff] <;>
      simp [AffineMap.lineMap_apply_module, fusionPoint] <;>
      obtain ⟨h₁, h₂⟩ := h <;> constructor <;> nlinarith
  · rw [← image_inter outerChart.symm.injective, ← hr, ← image_singleton]
    congr 1
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr (right_mem_segment ℝ _ _),
      left_mem_segment ℝ _ _⟩)
    rintro z ⟨ha | ha, hb⟩ <;> rw [segment_eq_image_lineMap] at ha hb <;>
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha <;> obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := hb <;>
      rw [Complex.ext_iff] at h <;>
      simp [AffineMap.lineMap_apply_module, fusionPoint] at h <;>
      rw [mem_singleton_iff, Complex.ext_iff] <;>
      simp [AffineMap.lineMap_apply_module, fusionPoint] <;>
      obtain ⟨h₁, h₂⟩ := h <;> constructor <;> nlinarith
  · rw [← image_inter outerChart.symm.injective, ← ho, ← image_singleton]
    congr 1
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _⟩)
    rintro z ⟨ha, hb⟩
    rw [segment_eq_image_lineMap] at ha hb
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := ha
    obtain ⟨t, ⟨ht0, ht1⟩, h⟩ := hb
    rw [Complex.ext_iff] at h
    simp [AffineMap.lineMap_apply_module, fusionPoint] at h
    rw [mem_singleton_iff, Complex.ext_iff]
    simp [AffineMap.lineMap_apply_module, fusionPoint]
    obtain ⟨h₁, h₂⟩ := h
    constructor <;> nlinarith

theorem fusionSeams_eq : fusionSeams = (fun s => innerChart '' s) '' Planar.standardSeams ∪
    (fun s => outerChart '' s) '' outerSeams := by
  have hi : ∀ a b : ℂ, innerChart '' segment ℝ a b = segment ℝ (a + -1) (b + -1) := fun a b => by
    rw [add_comm a, add_comm b, ← segment_translate_image ℝ (-1 : ℂ)]
    exact image_congr fun z _ => add_comm z (-1)
  have ho : ∀ s : Set ℂ, outerChart '' (outerChart.symm '' s) = s := fun s => by
    simp [image_image]
  simp only [Planar.standardSeams, outerSeams, image_insert_eq, image_singleton, hi, ho]
  rw [fusionSeams, show leftPoint + -1 = -2 - Complex.I / 2 by rw [leftPoint]; ring,
    show rightPoint + -1 = -Complex.I / 2 by rw [rightPoint]; ring,
    show outerPoint + -1 = fusionPoint by rw [outerPoint, fusionPoint]; ring]
  simp only [insert_union, singleton_union, bent]

/-- The mirror as a homeomorphism. -/
def mirrorHomeo : ℂ ≃ₜ ℂ :=
  mirrorEquiv.toHomeomorph

theorem coe_mirrorHomeo : ⇑mirrorHomeo = mirror := rfl

theorem mirror_leftPoint : mirror leftPoint = rightPoint := by
  apply Complex.ext <;> simp [mirror, leftPoint, rightPoint, map_ofNat, neg_div]

theorem mirror_rightPoint : mirror rightPoint = leftPoint := by
  apply Complex.ext <;> simp [mirror, leftPoint, rightPoint, map_ofNat, neg_div]

theorem mirror_outerPoint : mirror outerPoint = outerPoint := by
  apply Complex.ext <;> simp [mirror, outerPoint, map_ofNat]

theorem mirror_image_mem_circles_pants {C : Set ℂ} (hC : C ∈ Planar.circles 2 pantsHoles) :
    mirror '' C ∈ Planar.circles 2 pantsHoles := by
  rw [circles_pants] at hC ⊢
  simp only [mem_insert_iff, mem_singleton_iff] at hC ⊢
  rcases hC with rfl | rfl | rfl <;> rw [mirror_image_sphere] <;> simp [mirror]

theorem mirror_image_mem_circles_four {C : Set ℂ} (hC : C ∈ Planar.circles 4 fourHoles) :
    mirror '' C ∈ Planar.circles 4 fourHoles := by
  rw [circles_four] at hC ⊢
  simp only [mem_insert_iff, mem_singleton_iff] at hC ⊢
  rcases hC with rfl | rfl | rfl | rfl <;> rw [mirror_image_sphere] <;> simp [mirror, map_ofNat]

theorem isPiece_mirror {ψ : ℂ ≃ₜ ℂ} {W c : Set ℂ} {p : ℂ} (h : IsPiece ψ W c p) :
    IsPiece ((mirrorHomeo.trans ψ).trans mirrorHomeo) (mirror '' W) (mirror '' c) (mirror p) := by
  obtain ⟨hor, hmem, hcirc, hvert, v, hv, hvp⟩ := h
  have hcoe : ⇑((mirrorHomeo.trans ψ).trans mirrorHomeo) = mirror ∘ ψ ∘ mirror := rfl
  refine ⟨fun z => ?_, fun z => ?_, fun C hC => ?_, ?_, mirror v, ?_, ?_⟩ <;> rw [hcoe] at *
  · have hsymm : ⇑mirrorEquiv.symm = mirror := funext fun w =>
      mirrorEquiv.symm_apply_eq.2 (mirror_mirror w).symm
    have e := (hor (mirror z)).conj mirrorEquiv
    rwa [coe_mirrorEquiv, hsymm, mirror_mirror] at e
  · rw [← mirror_mem_openHoledDisc_pants, ← hmem (mirror z)]
    refine ⟨?_, fun hw => mem_image_of_mem _ hw⟩
    rintro ⟨w, hw, e⟩
    have := congrArg mirror e
    simp only [Function.comp_apply, mirror_mirror] at this
    exact this ▸ hw
  · rw [image_comp, image_comp]
    rcases hcirc _ (mirror_image_mem_circles_pants hC) with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (mirror_image_mem_circles_four e)
  · have hv2 : MapsTo mirror (Planar.vertices 2 pantsHoles) (Planar.vertices 2 pantsHoles) := by
      rw [vertices_pants]
      rintro z (rfl | rfl | rfl) <;>
        simp [mirror_leftPoint, mirror_rightPoint, mirror_outerPoint]
    intro z hz
    rcases hvert (hv2 hz) with e | e
    · exact Or.inl (congrArg mirror e)
    · refine Or.inr ?_
      rw [vertices_four] at e ⊢
      simp only [Function.comp_apply]
      rcases e with e | e | e | e <;> rw [e]
      · exact Or.inl (by apply Complex.ext <;> simp [mirror, map_ofNat])
      · exact Or.inr (Or.inr (Or.inr (by apply Complex.ext <;> simp [mirror, map_ofNat, neg_div])))
      · exact Or.inr (Or.inr (Or.inl (by apply Complex.ext <;> simp [mirror, map_ofNat, neg_div])))
      · exact Or.inr (Or.inl (by apply Complex.ext <;> simp [mirror, map_ofNat, neg_div]))
  · rw [vertices_pants] at hv ⊢
    rcases hv with rfl | rfl | rfl <;>
      simp [mirror_leftPoint, mirror_rightPoint, mirror_outerPoint]
  · simp [Function.comp_apply, mirror_mirror, hvp]

theorem isCut_mirror : IsCut (mirror '' fusionCurve) (mirror fusionPoint) (mirror '' innerPiece)
    (mirror '' outerPiece) := by
  obtain ⟨hI, hp, hpre, ⟨γ, hγ, hrange⟩, hA, hB, hdis, hsplit⟩ := isCut_fusion
  have hinj : Function.Injective mirror := mirrorHomeo.injective
  have hI' : mirror '' fusionCurve ⊆ sphere4.inner := by
    rintro _ ⟨z, hz, rfl⟩
    exact mirror_mem_inner.2 (hI hz)
  have hm : ∀ q : Sphere4, (q : ℂ) ∈ fusionCurve → mirror q ∈ sphere4.carrier := fun q hq =>
    sphere4.inner_subset_carrier (mirror_mem_inner.2 (hI hq))
  have hγc : ∀ t, (γ t : ℂ) ∈ fusionCurve := fun t => by
    have h := hrange ▸ mem_range_self t
    rwa [lift_image (hI.trans sphere4.inner_subset_carrier), mem_preimage] at h
  refine ⟨hI', mem_image_of_mem _ hp, hpre.image mirror mirrorHomeo.continuous.continuousOn, ?_,
    mirrorHomeo.isOpenMap _ hA, mirrorHomeo.isOpenMap _ hB,
    disjoint_image_of_injective hinj hdis, ?_⟩
  · have hc : Continuous fun t => lift (mirror (γ t : ℂ)) :=
      continuousOn_lift.comp_continuous
        (mirrorHomeo.continuous.comp (continuous_subtype_val.comp hγ.continuous))
        fun t => hm _ (hγc t)
    refine ⟨_, (hc.isClosedEmbedding fun s t e => hγ.injective (Subtype.ext (hinj
      (injOn_lift (hm _ (hγc s)) (hm _ (hγc t)) e)))).isEmbedding, ?_⟩
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hγc t))
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ : lift z ∈ range γ := hrange ▸ mem_image_of_mem lift hz
      exact ⟨t, by simp only [ht, val_lift (sphere4.inner_subset_carrier (hI hz))]⟩
  · rw [← image_union, ← hsplit, image_sdiff hinj]
    congr 1
    ext z
    exact ⟨fun hz => ⟨mirror z, mirror_mem_inner.2 hz, mirror_mirror z⟩,
      fun ⟨w, hw, e⟩ => e ▸ mirror_mem_inner.2 hw⟩

/-- The standard marking of the four-holed sphere with curve `|z + 1| = 2`. -/
def fusionMarking : Marking eSurface :=
  markingOf isCut_fusion isPiece_inner isPiece_outer Planar.isPantsSeams_standardSeams
    isPantsSeams_outerSeams

theorem isPantsSeams_mirror {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) :
    Planar.IsPantsSeams ((fun s => mirrorHomeo '' s) '' T) :=
  isPantsSeams_map mirrorHomeo (fun _ => mirror_mem_openHoledDisc_pants) mirror_leftPoint
    mirror_rightPoint mirror_outerPoint hT

/-- The standard marking of the four-holed sphere with curve `|z - 1| = 2`. -/
def mirrorMarking : Marking eSurface :=
  markingOf isCut_mirror (isPiece_mirror isPiece_inner) (isPiece_mirror isPiece_outer)
    (isPantsSeams_mirror Planar.isPantsSeams_standardSeams)
    (isPantsSeams_mirror isPantsSeams_outerSeams)

theorem fusionMarking_seams : fusionMarking.seams = (fun s => lift '' s) '' fusionSeams := by
  rw [fusionSeams_eq]
  rfl

theorem mirrorMarking_seams :
    mirrorMarking.seams = (fun s => lift '' (mirror '' s)) '' fusionSeams := by
  have key : ∀ (ψ : ℂ ≃ₜ ℂ) (T : Set (Set ℂ)),
      (fun s => ((mirrorHomeo.trans ψ).trans mirrorHomeo) '' s) ''
          ((fun s => mirrorHomeo '' s) '' T) =
        (fun s => mirror '' s) '' ((fun s => ψ '' s) '' T) := by
    intro ψ T
    rw [image_image, image_image]
    refine image_congr fun s _ => ?_
    rw [image_image, image_image]
    exact image_congr fun z _ => congrArg (fun w => mirror (ψ w)) (mirror_mirror z)
  change (fun s => lift '' s) '' (_ ∪ _) = _
  rw [key, key, ← image_union, ← fusionSeams_eq, image_image]

/-- With no curve left the open four-holed sphere is one piece, whose chart is the lift. -/
theorem isPieceChart_whole {V : Set Sphere4} (hV : eSurface.markedPoints ⊆ V) :
    IsPieceChart eSurface ∅ V 4 fourHoles lift := by
  have hpt : ∀ {ψ : ℂ ≃ₜ ℂ} {W : Set ℂ}, IsPiece ψ W fusionCurve fusionPoint →
      fusionPoint ∈ closure W := by
    intro ψ W h
    obtain ⟨v, hv, e⟩ := h.2.2.2.2
    have h1 := image_closure_subset_closure_image continuous_subtype_val
      (mem_image_of_mem _ (PantsModel.vertex_mem_closure hv))
    rw [PantsModel.val_lift (PantsModel.vertices_subset hv).1,
      PantsModel.lift_image PantsModel.pants.inner_subset_carrier, Subtype.image_preimage_coe,
      inter_eq_right.2 PantsModel.pants.inner_subset_carrier, PantsModel.inner_eq] at h1
    have h2 := image_closure_subset_closure_image ψ.continuous (mem_image_of_mem ψ h1)
    rwa [image_open h, e] at h2
  have hpre : ∀ {ψ : ℂ ≃ₜ ℂ} {W : Set ℂ}, IsPiece ψ W fusionCurve fusionPoint →
      IsPreconnected (fusionCurve ∪ W) := by
    intro ψ W h
    have hW : IsPreconnected (insert fusionPoint W) :=
      (image_open h ▸ (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image ψ
        ψ.continuous.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset (hpt h) subset_closure)
    rw [← insert_eq_of_mem fusionPoint_mem, insert_union, ← union_insert]
    exact isCut_fusion.2.2.1.union fusionPoint fusionPoint_mem (mem_insert _ _) hW
  have hinner : IsPreconnected sphere4.inner := by
    have h := (hpre isPiece_inner).union fusionPoint (Or.inl fusionPoint_mem)
      (Or.inl fusionPoint_mem) (hpre isPiece_outer)
    rwa [← union_union_distrib_left, ← inner_diff_fusionCurve,
      union_sdiff_cancel fusionCurve_subset_inner] at h
  refine ⟨carrier_eq ▸ continuousOn_lift,
    injOn_lift.mono (inner_eq ▸ sphere4.inner_subset_carrier), ?_,
    fun z hz => preservesOrientationAt_lift (inner_eq ▸ hz), fun C hC => ⟨?_, ?_⟩, ?_⟩
  · rw [← inner_eq, lift_image sphere4.inner_subset_carrier]
    have h0 : fusionPoint ∈ sphere4.inner := fusionCurve_subset_inner fusionPoint_mem
    refine ⟨⟨fusionPoint, sphere4.inner_subset_carrier h0⟩, ?_, ?_⟩
    · rw [sUnion_empty, union_empty, boundary_eq]
      exact fun h => h.2 h0
    · rw [sUnion_empty, union_empty, boundary_eq]
      have e : (Subtype.val ⁻¹' (sphere4.carrier \ sphere4.inner) : Set Sphere4)ᶜ =
          Subtype.val ⁻¹' sphere4.inner := by ext q; simp
      rw [e]
      refine (IsPreconnected.connectedComponentIn (x := (⟨fusionPoint,
        sphere4.inner_subset_carrier h0⟩ : Sphere4)) ?_ h0).symm
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 sphere4.inner_subset_carrier]
      exact hinner
  · obtain ⟨k, rfl⟩ := circles_eq ▸ hC
    exact injOn_lift.mono (sphere4.sphere_subset_carrier k)
  · exact Or.inr (isBoundaryCircle_lift hC)
  · intro z hz
    refine hV ?_
    change lift z ∈ Subtype.val ⁻¹' Planar.vertices 4 fourHoles
    obtain ⟨k, hk⟩ := vertices_eq ▸ hz
    rwa [mem_preimage, val_lift (hk ▸ vertex_mem_carrier k)]

/-- The two standard markings of the four-holed sphere differ by a fusion. -/
theorem isFusionMove : fusionMarking.IsFusionMove mirrorMarking := by
  have hc : fusionMarking.curves = {lift '' fusionCurve} := rfl
  have hp : fusionMarking.points = {lift fusionPoint} := rfl
  have hall : seamsIn fusionMarking.seams (lift '' Planar.openHoledDisc 4 fourHoles) =
      fusionMarking.seams := by
    refine subset_antisymm (fun A h => h.1) fun A hA => ⟨hA, ?_⟩
    obtain ⟨q, hq, hq'⟩ := fusionMarking.seam_meets A hA
    refine ⟨q, hq, ?_⟩
    rw [hc, cut_complement fusionCurve_subset_inner] at hq'
    rw [← inner_eq, lift_image sphere4.inner_subset_carrier]
    exact hq'.1
  refine ⟨lift '' fusionCurve, rfl, lift, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hc, Set.sdiff_self]
    exact isPieceChart_whole subset_union_right
  · rw [hall, fusionMarking_seams]
  · rw [hc, Set.sdiff_self, insert_empty_eq]
    rfl
  · rw [hp, sdiff_eq_empty.2 (singleton_subset_iff.2 (mem_image_of_mem _ fusionPoint_mem)), insert_empty_eq]
    rfl
  · rw [hall, Set.sdiff_self, empty_union]
    exact mirrorMarking_seams

end Surface.FusionWitness
