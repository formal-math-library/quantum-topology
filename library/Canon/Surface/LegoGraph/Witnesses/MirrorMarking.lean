/-
Markings of a surface read on the surface with the opposite orientation.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.LegoGraph.Witnesses.FusionMove
import Canon.Lemmas.Surface.PreservesOrientation
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Markings and the reversal of orientation

A chart of a piece followed from the mirror is a chart of that piece for the opposite orientation,
so every marking is also one of the surface so oriented.  The mirror exchanges the two standard
markings of the four-holed sphere.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface.MirrorWitness

open Planar FusionWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X X' : ESurface I S}

theorem det_mirrorEquiv_neg :
    LinearMap.det (mirrorEquiv.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0 := by
  have e : (mirrorEquiv.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
      (-1 : ℝ) • Complex.conjAe.toLinearEquiv.toLinearMap :=
    LinearMap.ext fun z => by simp [mirrorEquiv]
  rw [e, LinearMap.det_smul, Complex.det_conjAe, Complex.finrank_real_complex]
  norm_num

/-- A map followed from the mirror preserves the opposite orientation. -/
theorem preservesOrientationAt_mirror {o : Manifold.Orientation I S} {φ : ℂ → S} {z : ℂ}
    (h : PreservesOrientationAt o φ (mirror z)) : PreservesOrientationAt (-o) (φ ∘ mirror) z := by
  obtain ⟨A, hA, hd⟩ := h
  refine ⟨mirrorEquiv.toLinearEquiv.trans A, ?_, ?_⟩
  · have hm : _root_.Orientation.map (Fin 2) mirrorEquiv.toLinearEquiv Complex.orientation =
        -Complex.orientation :=
      (_root_.Orientation.map_eq_neg_iff_det_neg _ _
        (by rw [Fintype.card_fin, Complex.finrank_real_complex])).2 det_mirrorEquiv_neg
    have e : ∀ x : _root_.Orientation ℝ ℂ (Fin 2),
        _root_.Orientation.map (Fin 2) (mirrorEquiv.toLinearEquiv.trans A) x =
          _root_.Orientation.map (Fin 2) A
            (_root_.Orientation.map (Fin 2) mirrorEquiv.toLinearEquiv x) := fun x => by
      induction x using Module.Ray.ind with
      | _ v hv => rfl
    rw [e, hm, _root_.Orientation.map_neg, _root_.Orientation.reindex_neg]
    exact congrArg Neg.neg hA
  · have h' := hd.conj mirrorEquiv
    have hsymm : ⇑mirrorEquiv.symm = mirror := funext fun w =>
      mirrorEquiv.symm_apply_eq.2 (mirror_mirror w).symm
    rw [coe_mirrorEquiv, mirror_mirror, hsymm] at h'
    refine h'.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact (mirrorEquiv.symm_apply_eq.2 (mirror_mirror _).symm).symm

variable {R : ℝ} {a : Finset ℂ}

theorem mirror_mem_open (ha : ∀ w ∈ a, mirror w ∈ a) {z : ℂ} :
    mirror z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a := by
  have key : ∀ {z : ℂ}, z ∈ openHoledDisc R a → mirror z ∈ openHoledDisc R a := fun {z} hz => by
    refine ⟨by simpa [mirror] using hz.1, fun h => hz.2 ?_⟩
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
    refine mem_iUnion₂.2 ⟨mirror w, ha w hw, ?_⟩
    rwa [mem_closedBall, dist_eq_norm, ← norm_mirror_sub, ← dist_eq_norm, ← mem_closedBall]
  exact ⟨fun h => mirror_mirror z ▸ key h, key⟩

theorem mirror_mem_holedDisc (ha : ∀ w ∈ a, mirror w ∈ a) {z : ℂ} (hz : z ∈ holedDisc R a) :
    mirror z ∈ holedDisc R a := by
  refine ⟨by simpa [mirror] using hz.1, fun h => hz.2 ?_⟩
  obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
  refine mem_iUnion₂.2 ⟨mirror w, ha w hw, ?_⟩
  rwa [mem_ball, dist_eq_norm, ← norm_mirror_sub, ← dist_eq_norm, ← mem_ball]

theorem mirror_image_open (ha : ∀ w ∈ a, mirror w ∈ a) :
    mirror '' openHoledDisc R a = openHoledDisc R a :=
  subset_antisymm (image_subset_iff.2 fun _ hz => (mirror_mem_open ha).2 hz) fun z hz =>
    ⟨mirror z, (mirror_mem_open ha).2 hz, mirror_mirror z⟩

theorem mirror_mem_vertices (ha : ∀ w ∈ a, mirror w ∈ a) {z : ℂ} (hz : z ∈ vertices R a) :
    mirror z ∈ vertices R a := by
  rcases hz with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl (by simp [mirror])
  · refine Or.inr ⟨mirror w, ha w hw, ?_⟩
    simp [mirror, map_ofNat]
    ring

/-- A chart of a piece followed from the mirror is a chart for the opposite orientation. -/
theorem isPieceChart_mirror (ho : X'.orientation = -X.orientation) {D : Set (Set S)} {V : Set S}
    (ha : ∀ w ∈ a, mirror w ∈ a) {φ : ℂ → S} (h : IsPieceChart X D V R a φ) :
    IsPieceChart X' D V R a (φ ∘ mirror) := by
  obtain ⟨hc, hi, hU, hor, hcirc, hv⟩ := h
  have hinj : Function.Injective mirror := mirrorHomeo.injective
  refine ⟨hc.comp mirrorHomeo.continuous.continuousOn fun z hz => mirror_mem_holedDisc ha hz,
    hi.comp hinj.injOn fun z hz => (mirror_mem_open ha).2 hz, ?_, fun z hz => ?_, fun C hC => ?_,
    fun z hz => hv (mirror_mem_vertices ha hz)⟩
  · rwa [image_comp, mirror_image_open ha]
  · exact ho ▸ preservesOrientationAt_mirror (hor _ ((mirror_mem_open ha).2 hz))
  · have hC' : mirror '' C ∈ circles R a := by
      rcases hC with rfl | ⟨w, hw, rfl⟩
      · rw [mirror_image_sphere, show mirror 0 = 0 by simp [mirror]]
        exact mem_insert _ _
      · rw [mirror_image_sphere]
        exact mem_insert_of_mem _ ⟨mirror w, ha w hw, rfl⟩
    obtain ⟨h1, h2⟩ := hcirc _ hC'
    exact ⟨h1.comp hinj.injOn (mapsTo_image _ _), image_comp φ mirror C ▸ h2⟩

theorem mirror_mem_pantsHoles : ∀ w ∈ pantsHoles, mirror w ∈ pantsHoles := by
  intro w hw
  simp [pantsHoles] at hw ⊢
  rcases hw with rfl | rfl <;> simp [mirror]

theorem mirror_mem_fourHoles : ∀ w ∈ fourHoles, mirror w ∈ fourHoles := by
  intro w hw
  simp [fourHoles] at hw ⊢
  rcases hw with rfl | rfl | rfl <;> simp [mirror, map_ofNat]

/-- Every marking is also a marking of the surface with the opposite orientation. -/
theorem exists_marking (ho : X'.orientation = -X.orientation)
    (hp : X'.markedPoints = X.markedPoints) (M : Marking X) :
    ∃ N : Marking X', N.curves = M.curves ∧ N.points = M.points ∧ N.seams = M.seams := by
  refine ⟨⟨M.curves, M.points, M.seams, M.finite_curves, M.isSimpleClosedCurve,
    M.pairwise_disjoint, M.disjoint_boundary, M.points_subset, M.existsUnique_point,
    fun x hx => ?_, M.seam_meets⟩, rfl, rfl, rfl⟩
  obtain ⟨φ, T, hφ, hxφ, hT, hs⟩ := M.exists_pants x hx
  refine ⟨φ ∘ mirror, (fun s => mirrorHomeo '' s) '' T,
    hp ▸ isPieceChart_mirror ho mirror_mem_pantsHoles hφ, ?_, isPantsSeams_mirror hT, ?_⟩
  · rwa [image_comp, mirror_image_open mirror_mem_pantsHoles]
  · rw [image_comp, mirror_image_open mirror_mem_pantsHoles, hs, image_image]
    refine image_congr fun s _ => ?_
    rw [coe_mirrorHomeo, image_comp, mirror_image_mirror]

/-- Every seam of the standard marking of the four-holed sphere has a point in the open part. -/
theorem fusionSeams_meet {s : Set ℂ} (hs : s ∈ fusionSeams) :
    (s ∩ openHoledDisc 4 fourHoles).Nonempty := by
  have key : ∀ {a b : ℂ}, (a + b).re ^ 2 + (a + b).im ^ 2 < 64 →
      (∀ w ∈ fourHoles, 1 < (a + b - 2 * w).re ^ 2 + (a + b - 2 * w).im ^ 2) →
      (segment ℝ a b ∩ openHoledDisc 4 fourHoles).Nonempty := by
    intro a b h4 hh
    refine ⟨(a + b) / 2, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
    · simp [Complex.real_smul]
      ring
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      have h := Complex.sq_norm (a + b)
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg (a + b)]
    · simp only [mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le]
      intro w hw
      rw [dist_eq_norm, show (a + b) / 2 - w = (a + b - 2 * w) / 2 by ring, norm_div,
        Complex.norm_ofNat]
      have h := Complex.sq_norm (a + b - 2 * w)
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg (a + b - 2 * w), hh w hw]
  simp only [fusionSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  case' inr.inr.inr.inl => refine Nonempty.mono (inter_subset_inter_left _ subset_union_left) ?_
  all_goals
    refine key ?_ ?_
    · simp [fusionPoint, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num
    · simp [fourHoles, fusionPoint, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num

end Surface.MirrorWitness
