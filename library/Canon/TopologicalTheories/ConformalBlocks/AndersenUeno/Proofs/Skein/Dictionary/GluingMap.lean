/-
The map of the surface without two discs onto the glued surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Shrink
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.SeamLimit

/-!
# The gluing map of a glueing with discs

Glueing discs of a glueing give a map of the surface without their open unit discs onto the glued
surface: the shrinking of the discs followed by the inverse of the collapse, and on the two
circles the point of the seam of the direction of the parameter.  It is continuous and identifies
exactly the conjugate points of the two circles.

## Main definitions

* `BordismB.MarkedSurface.Glueing.seamPoint G P w`: the point of the seam of the ray `dP w`.
* `BordismB.MarkedSurface.Glueing.gluingMap G P Q`: the map.

## Main results

* `BordismB.MarkedSurface.Glueing.continuousOn_gluingMap`.
* `BordismB.MarkedSurface.Glueing.gluingMap_eq_iff`.
* `BordismB.MarkedSurface.Glueing.exists_gluingMap_eq`.
-/

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks Function Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.MarkedSurface.Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {P Q : ℂ → S.surface.carrier}

/-- The differential of a disc at its centre. -/
abbrev discDiff (P : ℂ → S.surface.carrier) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0

open Classical in
/-- The point of the seam of the ray of the image of `w` by the differential of `P`. -/
def seamPoint (G : S.Glueing p q c S') (P : ℂ → S.surface.carrier) (w : ℂ) :
    S'.surface.carrier :=
  G.seam (if h : discDiff P w ≠ 0 then
    rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (discDiff P w) h else S.ray p)

open Classical in
/-- **The gluing map**: the points of the two unit circles go to the seam, all others through the
shrinking of the discs and the inverse of the collapse. -/
def gluingMap (G : S.Glueing p q c S') (P Q : ℂ → S.surface.carrier) (x : S.surface.carrier) :
    S'.surface.carrier :=
  haveI : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  if x ∈ P '' Metric.sphere 0 1 then G.seamPoint P (invFun P x)
  else if x ∈ Q '' Metric.sphere 0 1 then G.seamPoint P (starRingEnd ℂ (invFun Q x))
  else invFunOn G.collapse (range G.seam)ᶜ (shrinkMap P Q x)

/-- A disc has a regular differential at its centre. -/
theorem discDiff_ne_zero {x : S.points} (hP : IsMarkedDisc S x P) {w : ℂ} (hw : w ≠ 0) :
    discDiff P w ≠ 0 := fun h => by
  have hd := hP.2.1 0
  refine hw (((hd.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff (x := w)).1 ?_)
  rw [← ContinuousLinearEquiv.coe_coe, hd.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact h

variable {G : S.Glueing p q c S'}

theorem seamPoint_eq (hP : IsMarkedDisc S p P) {w : ℂ} (hw : w ≠ 0) :
    G.seamPoint P w =
      G.seam (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (discDiff P w)
        (discDiff_ne_zero hP hw)) :=
  congrArg G.seam (dif_pos (discDiff_ne_zero hP hw))

theorem seamPoint_mem (w : ℂ) : G.seamPoint P w ∈ range G.seam :=
  mem_range_self _

/-- Different unit directions give different points of the seam. -/
theorem injOn_seamPoint (hP : IsMarkedDisc S p P) :
    InjOn (G.seamPoint P) (Metric.sphere (0 : ℂ) 1) := by
  intro w hw v hv h
  have hw1 := mem_sphere_zero_iff_norm.1 hw
  have hv1 := mem_sphere_zero_iff_norm.1 hv
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw1
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv1
  rw [seamPoint_eq hP hw0, seamPoint_eq hP hv0] at h
  obtain ⟨r, hr, he⟩ := ((ray_eq_iff (discDiff_ne_zero hP hw0) (discDiff_ne_zero hP hv0)).1
    (G.injective_seam h)).exists_pos_left (discDiff_ne_zero hP hw0) (discDiff_ne_zero hP hv0)
  have he' : r • w = v := by
    by_contra hne
    exact discDiff_ne_zero hP (sub_ne_zero.2 hne)
      (((discDiff P).map_sub _ _).trans
        (sub_eq_zero.2 (((discDiff P).map_smul r w).trans he)))
  have hr1 : r = 1 := by
    have := congrArg (‖·‖) he'
    rwa [norm_smul, hw1, hv1, mul_one, Real.norm_of_nonneg hr.le] at this
  rw [← he', hr1, one_smul]

/-- Every point of the seam has a unit direction. -/
theorem exists_seamPoint_eq (hP : IsMarkedDisc S p P) {y : S'.surface.carrier}
    (hy : y ∈ range G.seam) : ∃ w ∈ Metric.sphere (0 : ℂ) 1, G.seamPoint P w = y := by
  obtain ⟨u, rfl⟩ := hy
  induction u using Module.Ray.ind with
  | h v hv =>
    let A := (hP.2.1 0).mfderivToContinuousLinearEquiv (by simp)
    have hA : ∀ z, A z = discDiff P z := fun z => by
      rw [← ContinuousLinearEquiv.coe_coe, (hP.2.1 0).mfderivToContinuousLinearEquiv_coe (by simp)]
      rfl
    obtain ⟨z, hz⟩ : ∃ z : ℂ, discDiff P z = (v : EuclideanSpace ℝ (Fin 2)) :=
      ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩
    have hz0 : z ≠ 0 := fun h => hv (by rw [h, map_zero] at hz; exact hz.symm)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    have hw : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    refine ⟨_, hw, ?_⟩
    rw [seamPoint_eq hP (ne_of_mem_sphere hw one_ne_zero)]
    refine congrArg G.seam ((ray_eq_iff _ _).2 ?_)
    rw [map_smul, hz]
    exact (SameRay.refl _).pos_smul_left (inv_pos.2 (norm_pos_iff.2 hz0))

variable (h : IsGlueingDiscs c P Q)

include h

theorem gluingMap_left {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    G.gluingMap P Q (P w) = G.seamPoint P w := by
  rw [gluingMap, if_pos (mem_image_of_mem P hw), leftInverse_invFun h.1.2.2.1 w]

theorem gluingMap_right {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    G.gluingMap P Q (Q w) = G.seamPoint P (starRingEnd ℂ w) := by
  rw [gluingMap, if_neg fun ⟨z, _, e⟩ => disjoint_left.1 h.2.2.1 ⟨z, e⟩ ⟨w, rfl⟩,
    if_pos (mem_image_of_mem Q hw), leftInverse_invFun h.2.1.2.2.1 w]

/-- A shrunk point off the closed discs is none of the two glued points. -/
theorem shrinkMap_notMem {x : S.surface.carrier}
    (hx : x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1) :
    shrinkMap P Q x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) := by
  rw [mem_compl_iff, ← h.1.1, ← h.2.1.1,
    shrinkMap_mem_centers_iff h.1.2.2.1 h.2.1.2.2.1 h.2.2.1]
  exact hx

/-- **Off the closed discs the gluing map lifts the shrinking.** -/
theorem gluingMap_spec {x : S.surface.carrier}
    (hx : x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1) :
    G.gluingMap P Q x ∉ range G.seam ∧ G.collapse (G.gluingMap P Q x) = shrinkMap P Q x := by
  rw [gluingMap, if_neg fun hm => hx (Or.inl (image_mono sphere_subset_closedBall hm)),
    if_neg fun hm => hx (Or.inr (image_mono sphere_subset_closedBall hm))]
  have : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  have hv := G.bijOn_collapse.surjOn (shrinkMap_notMem h hx)
  exact ⟨invFunOn_mem hv, invFunOn_eq hv⟩

/-- The gluing map is found from the collapse. -/
theorem gluingMap_eq_of_collapse_eq {x : S.surface.carrier}
    (hx : x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) (he : G.collapse y = shrinkMap P Q x) : G.gluingMap P Q x = y :=
  G.bijOn_collapse.injOn (gluingMap_spec h hx).1 hy ((gluingMap_spec h hx).2.trans he.symm)

/-- A point off the two open discs is off the closed ones or on one of the circles. -/
theorem gluingMap_cases {x : S.surface.carrier} (hx : x ∉ P '' ball 0 1 ∪ Q '' ball 0 1) :
    (∃ w ∈ Metric.sphere (0 : ℂ) 1, x = P w ∧ G.gluingMap P Q x = G.seamPoint P w) ∨
      (∃ w ∈ Metric.sphere (0 : ℂ) 1, x = Q w ∧
        G.gluingMap P Q x = G.seamPoint P (starRingEnd ℂ w)) ∨
        x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 := by
  by_cases hc : x ∈ P '' closedBall 0 1 ∪ Q '' closedBall 0 1
  · rcases hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hs : w ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [← ball_union_sphere] at hw
        exact hw.resolve_left fun hb => hx (Or.inl (mem_image_of_mem P hb))
      exact Or.inl ⟨w, hs, rfl, gluingMap_left h hs⟩
    · have hs : w ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [← ball_union_sphere] at hw
        exact hw.resolve_left fun hb => hx (Or.inr (mem_image_of_mem Q hb))
      exact Or.inr (Or.inl ⟨w, hs, rfl, gluingMap_right h hs⟩)
  · exact Or.inr (Or.inr hc)

omit h in
/-- Conjugation keeps the unit circle. -/
theorem conj_mem_sphere {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    starRingEnd ℂ w ∈ Metric.sphere (0 : ℂ) 1 := by
  simpa using hw

/-- **The gluing map identifies exactly the conjugate points of the circles.** -/
theorem gluingMap_eq_iff {x y : S.surface.carrier} (hx : x ∉ P '' ball 0 1 ∪ Q '' ball 0 1)
    (hy : y ∉ P '' ball 0 1 ∪ Q '' ball 0 1) :
    G.gluingMap P Q x = G.gluingMap P Q y ↔ x = y ∨
      ∃ w ∈ Metric.sphere (0 : ℂ) 1,
        x = P w ∧ y = Q (starRingEnd ℂ w) ∨ y = P w ∧ x = Q (starRingEnd ℂ w) := by
  constructor
  · intro he
    have off : ∀ {a b : S.surface.carrier}, a ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 →
        G.gluingMap P Q a = G.gluingMap P Q b → G.gluingMap P Q b ∈ range G.seam → False :=
      fun ha e hb => (gluingMap_spec h ha).1 (e ▸ hb)
    rcases gluingMap_cases (G := G) h hx with ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx' <;>
      rcases gluingMap_cases (G := G) h hy with ⟨v, hv, rfl, e'⟩ | ⟨v, hv, rfl, e'⟩ | hy'
    · rw [e, e'] at he
      exact Or.inl (congrArg P (injOn_seamPoint h.1 hw hv he))
    · rw [e, e'] at he
      refine Or.inr ⟨w, hw, Or.inl ⟨rfl, ?_⟩⟩
      rw [injOn_seamPoint h.1 hw (conj_mem_sphere hv) he, Complex.conj_conj]
    · exact (off hy' he.symm (e ▸ seamPoint_mem _)).elim
    · rw [e, e'] at he
      refine Or.inr ⟨v, hv, Or.inr ⟨rfl, ?_⟩⟩
      rw [← injOn_seamPoint h.1 (conj_mem_sphere hw) hv he, Complex.conj_conj]
    · rw [e, e'] at he
      refine Or.inl (congrArg Q ?_)
      rw [← Complex.conj_conj w,
        injOn_seamPoint h.1 (conj_mem_sphere hw) (conj_mem_sphere hv) he, Complex.conj_conj]
    · exact (off hy' he.symm (e ▸ seamPoint_mem _)).elim
    · exact (off hx' he (e' ▸ seamPoint_mem _)).elim
    · exact (off hx' he (e' ▸ seamPoint_mem _)).elim
    · exact Or.inl (injOn_shrinkMap h.1.2.2.1 h.2.1.2.2.1 h.2.2.1 hx' hy'
        ((gluingMap_spec h hx').2.symm.trans ((congrArg G.collapse he).trans
          (gluingMap_spec h hy').2)))
  · rintro (rfl | ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · rw [gluingMap_left h hw, gluingMap_right h (conj_mem_sphere hw), Complex.conj_conj]
    · rw [gluingMap_left h hw, gluingMap_right h (conj_mem_sphere hw), Complex.conj_conj]

/-- **Every point of the glued surface** is the image of a point off the open discs. -/
theorem exists_gluingMap_eq (y : S'.surface.carrier) :
    ∃ x ∉ P '' ball 0 1 ∪ Q '' ball 0 1, G.gluingMap P Q x = y := by
  by_cases hy : y ∈ range G.seam
  · obtain ⟨w, hw, rfl⟩ := exists_seamPoint_eq h.1 hy
    refine ⟨P w, ?_, gluingMap_left h hw⟩
    rintro (⟨z, hz, e⟩ | ⟨z, -, e⟩)
    · rw [h.1.2.2.1 e] at hz
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · exact disjoint_left.1 h.2.2.1 ⟨w, rfl⟩ ⟨z, e⟩
  · have hm := G.bijOn_collapse.mapsTo hy
    rw [mem_compl_iff, ← h.1.1, ← h.2.1.1] at hm
    obtain ⟨x, hx, e⟩ := exists_shrinkMap_eq h.1.2.2.1 h.2.1.2.2.1 h.2.2.1 hm
    exact ⟨x, fun hb => hx (hb.imp (image_mono ball_subset_closedBall ·)
      (image_mono ball_subset_closedBall ·)), gluingMap_eq_of_collapse_eq h hx hy e.symm⟩

omit h in
/-- The inverse of the collapse is continuous off the two glued points. -/
theorem continuousAt_invFunOn_collapse [Nonempty S'.surface.carrier] {v : S.surface.carrier}
    (hv : v ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _)) :
    ContinuousAt (invFunOn G.collapse (range G.seam)ᶜ) v := by
  set g := invFunOn G.collapse (range G.seam)ᶜ
  have hg : g v ∉ range G.seam := invFunOn_mem (G.bijOn_collapse.surjOn hv)
  obtain ⟨Φ, hΦm, hΦ⟩ := G.isLocalDiffeomorphAt_collapse hg
  have hΦv : Φ (g v) = v := (hΦ hΦm).symm.trans (invFunOn_eq (G.bijOn_collapse.surjOn hv))
  have hvt : v ∈ Φ.target := hΦv ▸ Φ.map_source' hΦm
  have hsv : Φ.symm v = g v := by
    refine (congrArg Φ.symm hΦv.symm).trans ?_
    exact Φ.left_inv' hΦm
  have hcont : ContinuousAt Φ.symm v :=
    Φ.toOpenPartialHomeomorph.symm.continuousAt hvt
  refine hcont.congr ?_
  filter_upwards [Φ.open_target.mem_nhds hvt,
    hcont.preimage_mem_nhds (G.isClosed_range_seam.isOpen_compl.mem_nhds (hsv ▸ hg))] with u hu hu'
  have hcu : G.collapse (Φ.symm u) = u := (hΦ (Φ.map_target' hu)).trans (Φ.right_inv' hu)
  exact (G.bijOn_collapse.injOn.leftInvOn_invFunOn hu').symm.trans (congrArg g hcu)

/-- Off the closed discs the gluing map is continuous. -/
theorem continuousAt_gluingMap {x : S.surface.carrier}
    (hx : x ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1) : ContinuousAt (G.gluingMap P Q) x := by
  have : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  have hc : IsClosed (P '' closedBall 0 1 ∪ Q '' closedBall 0 1) :=
    (((isCompact_closedBall (0 : ℂ) 1).image h.1.continuous).union
      ((isCompact_closedBall (0 : ℂ) 1).image h.2.1.continuous)).isClosed
  refine ((continuousAt_invFunOn_collapse (G := G) (shrinkMap_notMem h hx)).comp
    (continuous_shrinkMap h.1.isOpenEmbedding h.2.1.isOpenEmbedding h.2.2.1).continuousAt).congr ?_
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  rw [gluingMap, if_neg fun hm => hy (Or.inl (image_mono sphere_subset_closedBall hm)),
    if_neg fun hm => hy (Or.inr (image_mono sphere_subset_closedBall hm))]
  rfl

omit h in
/-- The shrinking factor tends to `0` at the unit circle. -/
theorem tendsto_shrinkFactor {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Tendsto shrinkFactor (𝓝 w₀) (𝓝 0) := by
  simpa [shrinkFactor_of_le (mem_sphere_zero_iff_norm.1 hw₀).le] using
    (continuous_shrinkFactor.tendsto w₀)

omit h in
/-- The shrunk points of a disc leave the centre in the directions of their parameters. -/
theorem tendsto_shrunk_direction {x : S.points} {R : ℂ → S.surface.carrier}
    (hR : IsMarkedDisc S x R) {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Tendsto (fun w => R (shrinkFactor w • w)) (𝓝[{w | 1 < ‖w‖}] w₀)
        (𝓝 (x : S.surface.carrier)) ∧
      Tendsto (fun w => (shrinkFactor w)⁻¹ •
          (extChartAt (𝓡 2) (x : S.surface.carrier) (R (shrinkFactor w • w)) -
            extChartAt (𝓡 2) (x : S.surface.carrier) (x : S.surface.carrier)))
        (𝓝[{w | 1 < ‖w‖}] w₀) (𝓝 (discDiff R w₀)) := by
  have h0 : Tendsto (fun w => shrinkFactor w • w) (𝓝[{w | 1 < ‖w‖}] w₀) (𝓝 (0 : ℂ)) := by
    simpa using ((tendsto_shrinkFactor hw₀).smul (tendsto_id (x := 𝓝 w₀))).mono_left
      nhdsWithin_le_nhds
  refine ⟨hR.1 ▸ (hR.continuous.tendsto 0).comp h0, ?_⟩
  have hF : HasFDerivAt (fun w => extChartAt (𝓡 2) (R 0) (R w)) (discDiff R) (0 : ℂ) := by
    have := ((hR.2.1 0).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [writtenInExtChartAt] at this
    refine hasFDerivWithinAt_univ.1 ?_
    simp only [mfld_simps, chartAt_self_eq, comp_id] at this ⊢
    exact this
  have hlim := (hF.hasFDerivWithinAt (s := univ)).lim (c := fun w => (shrinkFactor w)⁻¹) h0
    (Eventually.of_forall fun _ => mem_univ _) (v := w₀)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  · rw [hR.1] at hlim
    simpa using hlim
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [smul_smul, inv_mul_cancel₀ (shrinkFactor_pos hw).ne', one_smul]
    rfl

omit h in
/-- The directions of converging unit parameters converge on the seam. -/
theorem tendsto_seamPoint (hP : IsMarkedDisc S p P) {α : Type*} {l : Filter α} {f : α → ℂ}
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hf : Tendsto f l (𝓝 w₀)) :
    Tendsto (fun a => G.seamPoint P (f a)) l (𝓝 (G.seamPoint P w₀)) := by
  rw [seamPoint_eq hP hw₀]
  refine G.tendsto_seam_rays (v := fun a => discDiff P (f a)) (discDiff_ne_zero hP hw₀)
    (((discDiff P).continuous.tendsto w₀).comp hf) ?_
  filter_upwards [hf.eventually_ne hw₀] with a ha
  exact ⟨discDiff_ne_zero hP ha, seamPoint_eq hP ha⟩

/-- **Beside one of the circles** the gluing map tends to the seam. -/
theorem tendsto_gluingMap_circle {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Tendsto (fun w => G.gluingMap P Q (P w)) (𝓝[{w | 1 ≤ ‖w‖}] w₀) (𝓝 (G.seamPoint P w₀)) ∧
      Tendsto (fun w => G.gluingMap P Q (Q w)) (𝓝[{w | 1 ≤ ‖w‖}] w₀)
        (𝓝 (G.seamPoint P (starRingEnd ℂ w₀))) := by
  have hsplit : {w : ℂ | 1 ≤ ‖w‖} = {w | 1 < ‖w‖} ∪ Metric.sphere 0 1 := by
    ext w
    simp [le_iff_lt_or_eq, eq_comm]
  have hw0 : w₀ ≠ 0 := ne_of_mem_sphere hw₀ one_ne_zero
  have hwc : starRingEnd ℂ w₀ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hw0
  have hout : ∀ {w : ℂ}, 1 < ‖w‖ → P w ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 ∧
      Q w ∉ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 := fun {w} hw => by
    refine ⟨?_, ?_⟩ <;> rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
    · rw [h.1.2.2.1 e] at hz
      exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 hw)
    · exact disjoint_left.1 h.2.2.1 ⟨w, rfl⟩ ⟨z, e⟩
    · exact disjoint_left.1 h.2.2.1 ⟨z, e⟩ ⟨w, rfl⟩
    · rw [h.2.1.2.2.1 e] at hz
      exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 hw)
  have hρ : ∀ᶠ w in 𝓝[{w : ℂ | 1 < ‖w‖}] w₀, 0 < shrinkFactor w :=
    eventually_mem_nhdsWithin.mono fun w hw => shrinkFactor_pos hw
  rw [hsplit, nhdsWithin_union]
  refine ⟨Tendsto.sup ?_ ?_, Tendsto.sup ?_ ?_⟩
  · obtain ⟨hc, hd⟩ := tendsto_shrunk_direction h.1 hw₀
    have hv : ∀ᶠ w in 𝓝[{w : ℂ | 1 < ‖w‖}] w₀,
        G.collapse (G.gluingMap P Q (P w)) = P (shrinkFactor w • w) :=
      eventually_mem_nhdsWithin.mono fun w hw =>
        ((gluingMap_spec h (hout hw).1).2).trans (shrinkMap_left h.1.2.2.1 w)
    rw [seamPoint_eq h.1 hw0]
    refine G.tendsto_seam_left hρ (discDiff_ne_zero h.1 hw0)
      (eventually_mem_nhdsWithin.mono fun w hw => (gluingMap_spec h (hout hw).1).1)
      (hc.congr' (hv.mono fun _ e => e.symm)) (hd.congr' (hv.mono fun _ e => by simp only [e]))
  · refine (tendsto_seamPoint h.1 hw0 (tendsto_id.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun w hw => (gluingMap_left h hw).symm
  · obtain ⟨hc, hd⟩ := tendsto_shrunk_direction h.2.1 hw₀
    have hv : ∀ᶠ w in 𝓝[{w : ℂ | 1 < ‖w‖}] w₀,
        G.collapse (G.gluingMap P Q (Q w)) = Q (shrinkFactor w • w) :=
      eventually_mem_nhdsWithin.mono fun w hw =>
        ((gluingMap_spec h (hout hw).2).2).trans (shrinkMap_right h.2.1.2.2.1 h.2.2.1 w)
    rw [seamPoint_eq h.1 hwc]
    have hq : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ (starRingEnd ℂ w₀)) :
        EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [Complex.conj_conj]
      exact discDiff_ne_zero h.2.1 hw0
    refine G.tendsto_seam_right hρ (discDiff_ne_zero h.2.1 hw0)
      ((h.2.2.2 (starRingEnd ℂ w₀) (discDiff_ne_zero h.1 hwc) hq).trans ?_)
      (eventually_mem_nhdsWithin.mono fun w hw => (gluingMap_spec h (hout hw).2).1)
      (hc.congr' (hv.mono fun _ e => e.symm)) (hd.congr' (hv.mono fun _ e => by simp only [e]))
    exact (ray_eq_iff _ _).2 (by rw [Complex.conj_conj]; exact SameRay.refl _)
  · refine (tendsto_seamPoint h.1 hwc ((Complex.continuous_conj.tendsto w₀).mono_left
      nhdsWithin_le_nhds)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun w hw => (gluingMap_right h hw).symm

/-- **The gluing map is continuous** off the two open unit discs. -/
theorem continuousOn_gluingMap :
    ContinuousOn (G.gluingMap P Q) (P '' ball 0 1 ∪ Q '' ball 0 1)ᶜ := by
  intro x hx
  have circle : ∀ {R : ℂ → S.surface.carrier} {y : S'.surface.carrier} {w₀ : ℂ},
      Topology.IsOpenEmbedding R → R '' ball 0 1 ⊆ P '' ball 0 1 ∪ Q '' ball 0 1 →
      G.gluingMap P Q (R w₀) = y →
      Tendsto (fun w => G.gluingMap P Q (R w)) (𝓝[{w | 1 ≤ ‖w‖}] w₀) (𝓝 y) →
      ContinuousWithinAt (G.gluingMap P Q) (P '' ball 0 1 ∪ Q '' ball 0 1)ᶜ (R w₀) := by
    intro R y w₀ hR hsub he ht
    rw [ContinuousWithinAt, he]
    intro N hN
    refine mem_map.2 ?_
    obtain ⟨U, hU, hw, hUN⟩ := mem_nhdsWithin.1 (mem_map.1 (ht hN))
    refine mem_nhdsWithin.2 ⟨R '' U, hR.isOpenMap U hU, mem_image_of_mem R hw, ?_⟩
    rintro _ ⟨⟨w, hwU, rfl⟩, hwx⟩
    exact hUN ⟨hwU, not_lt.1 fun hb => hwx (hsub (mem_image_of_mem R (mem_ball_zero_iff.2 hb)))⟩
  rcases gluingMap_cases (G := G) h hx with ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx'
  · exact circle h.1.isOpenEmbedding subset_union_left e (tendsto_gluingMap_circle h hw).1
  · exact circle h.2.1.isOpenEmbedding subset_union_right e (tendsto_gluingMap_circle h hw).2
  · exact (continuousAt_gluingMap h hx').continuousWithinAt

end BordismB.MarkedSurface.Glueing

end
