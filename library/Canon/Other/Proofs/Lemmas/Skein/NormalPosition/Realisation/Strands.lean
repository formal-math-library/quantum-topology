import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.BoundarySides
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.FaceChords
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The strands of a colouring in the surface

The chords of the strands, read in the surface, are immersed paths between the spots on the
edges that follow fibres of the half bands at their ends and meet only at glued spots. Their
heights are interpolated between heights of the spots, which differ on each side, agree at glued
spots and increase along the boundary edges.

## Main results

* `Canon.IdealTriangulation.StrandChords.eq_of_point_eq`
* `Canon.IdealTriangulation.StrandChords.exists_spotHeight`
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold Topology ContDiff

namespace Canon.IdealTriangulation.StrandChords

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}
  (C : T.StrandChords c)

/-- The point of the surface at a spot. -/
def spotPt (q : Spot c) : S.punctured := (C.band q.1).linePoint (spotPos c q)

/-- The paths stay off the vertices. -/
lemma path_mem (k : Strand c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    C.path k u ∈ truncatedTriangle := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
  · exact stdTriangleSide_subset_truncatedTriangle _ (C.start_mem k)
  · exact stdTriangleSide_subset_truncatedTriangle _ (C.stop_mem k)
  · exact stdTriangleInterior_subset_truncatedTriangle (C.inside k u h)

/-- The paths avoid the marked points. -/
lemma face_path_mem (k : Strand c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    T.face k.1.1 (C.path k u) ∈ S.punctured := fun h =>
  (C.path_mem k hu).2 ((T.face_mem_marked_iff (C.path_mem k hu).1).1 h)

/-- The point of a strand at a time. -/
def point (k : Strand c) (u : ℝ) : S.punctured :=
  ⟨T.face k.1.1 (C.path k (projIcc 0 1 zero_le_one u)),
    C.face_path_mem k (projIcc 0 1 zero_le_one u).2⟩

/-- The point of a strand within the unit interval. -/
lemma coe_point (k : Strand c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (C.point k u : S.carrier) = T.face k.1.1 (C.path k u) := by
  simp [point, projIcc_of_mem zero_le_one hu]

/-- Near the start a strand follows the fibre at its first spot. -/
lemma eventually_point_start (k : Strand c) : ∀ᶠ u in 𝓝[≥] (0 : ℝ),
    (C.point k u : S.carrier) =
      (C.band k.1).toFun (spotPos c (strandEnd c (k, false)), C.speed * u) := by
  filter_upwards [C.eventually_start k, Icc_mem_nhdsGE zero_lt_one] with u hu hu'
  rw [C.coe_point k hu', hu,
    (C.band k.1).face_lift (z := (_, C.speed * u)) (mul_nonneg C.speed_pos.le hu'.1)]

/-- Near the stop a strand follows the fibre at its second spot. -/
lemma eventually_point_stop (k : Strand c) : ∀ᶠ u in 𝓝[≤] (1 : ℝ),
    (C.point k u : S.carrier) =
      (C.band (nextSide k.1)).toFun
        (spotPos c (strandEnd c (k, true)), C.speed * (1 - u)) := by
  filter_upwards [C.eventually_stop k, Icc_mem_nhdsLE zero_lt_one] with u hu hu'
  rw [C.coe_point k hu', hu]
  exact (C.band (nextSide k.1)).face_lift (z := (_, C.speed * (1 - u)))
    (mul_nonneg C.speed_pos.le (sub_nonneg.2 hu'.2))

/-- A strand starts and stops at its spots. -/
lemma point_endTime (k : Strand c) (b : Bool) :
    C.point k (endTime b) = C.spotPt (strandEnd c (k, b)) := by
  refine Subtype.ext ?_
  cases b
  · show (C.point k 0 : S.carrier) = _
    rw [(C.eventually_point_start k).self_of_nhdsWithin self_mem_Ici, mul_zero]
    rfl
  · show (C.point k 1 : S.carrier) = _
    rw [(C.eventually_point_stop k).self_of_nhdsWithin self_mem_Iic, sub_self, mul_zero]
    rfl

/-- Inside, a strand is in its face. -/
lemma point_mem_openFace (k : Strand c) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (C.point k u : S.carrier) ∈ T.openFace k.1.1 :=
  ⟨_, C.inside k u hu, (C.coe_point k (Ioo_subset_Icc_self hu)).symm⟩

/-- A spot is on the edge of its side. -/
lemma spotPt_mem (q : Spot c) : (C.spotPt q : S.carrier) ∈ (T.edge (T.side q.1.1 q.1.2)).inner :=
  (C.band q.1).linePoint_mem _

/-- Glued spots are one point, and no others. -/
lemma spotPt_eq_iff (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) {q q' : Spot c} :
    C.spotPt q = C.spotPt q' ↔ q' = q ∨ q' = glueSpot hc q := by
  have hglue : ∀ q, C.spotPt (glueSpot hc q) = C.spotPt q := fun q => by
    by_cases h : T.gluing.glueSide q.1 = q.1
    · rw [glueSpot, if_pos h]
    obtain ⟨A, hA, hA'⟩ := C.band_glue q.1 h
    refine Subtype.ext ?_
    show (C.band (glueSpot hc q).1).toFun _ = (C.band q.1).toFun _
    rw [glueSpot_fst, hA', hA, spotPos_glueSpot hc h]
    simp
  have hsame : ∀ {q q' : Spot c}, q.1 = q'.1 → C.spotPt q = C.spotPt q' → q' = q := by
    rintro ⟨h, i⟩ ⟨h', j⟩ rfl e
    exact ((spotPos_eq_iff c (q := ⟨h, i⟩) (q' := ⟨h, j⟩) rfl).1
      ((C.band h).linePoint_injective e)).symm
  refine ⟨fun e => ?_, ?_⟩
  · have hside : T.side q'.1.1 q'.1.2 = T.side q.1.1 q.1.2 := by
      by_contra hne
      exact (T.edge_disjoint hne).notMem_of_mem_left (C.spotPt_mem q') (e ▸ C.spotPt_mem q)
    by_cases h : q'.1 = q.1
    · exact .inl (hsame h.symm e)
    · refine .inr (hsame ?_ ((hglue q).trans e))
      rw [glueSpot_fst]
      exact glueSide_eq_of_side_eq (G := T.gluing) h hside
  · rintro (rfl | rfl)
    exacts [rfl, (hglue q).symm]

/-- The spots on boundary sides are on the boundary. -/
lemma isBoundaryPoint_spotPt {q : Spot c} (h : T.gluing.glueSide q.1 = q.1) :
    (𝓡∂ 2).IsBoundaryPoint (C.spotPt q) :=
  (C.band q.1).isBoundaryPoint_linePoint
    ((T.gluing_isBoundaryEdge_iff _).1 (glueSide_eq_self_iff.1 h)) _

/-- The other spots are inside the surface. -/
lemma isInteriorPoint_spotPt {q : Spot c} (h : T.gluing.glueSide q.1 ≠ q.1) :
    (𝓡∂ 2).IsInteriorPoint (C.spotPt q) := by
  obtain ⟨A, hA, -⟩ := C.band_glue q.1 h
  refine (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 ?_
  show (C.band q.1).toFun _ ∈ S.interior
  rw [hA]
  exact A.mem_interior _

/-- Inside, a strand is inside the surface. -/
lemma isInteriorPoint_point (k : Strand c) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ 2).IsInteriorPoint (C.point k u) :=
  (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
    (T.isInteriorPoint_of_mem_openFace (C.point_mem_openFace k hu))

/-- Strands meet only at glued spots at their ends. -/
theorem eq_of_point_eq (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) {k k' : Strand c}
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : C.point k u = C.point k' v) :
    k = k' ∧ u = v ∨ ∃ b b', u = endTime b ∧ v = endTime b' ∧
      strandEnd c (k', b') = glueSpot hc (strandEnd c (k, b)) := by
  have hdis : ∀ (k : Strand c) {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → ∀ q,
      C.point k u ≠ C.spotPt q := fun k u hu q h =>
    disjoint_left.1 (T.edge_face_disjoint _ k.1.1) (C.spotPt_mem q)
      (congrArg Subtype.val h ▸ C.point_mem_openFace k hu)
  have hends : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, u = endTime b :=
    fun {u} hu => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with h | h | h
      exacts [.inr ⟨false, h⟩, .inr ⟨true, h⟩, .inl h]
  rcases hends hu with hu' | ⟨b, rfl⟩ <;> rcases hends hv with hv' | ⟨b', rfl⟩
  · refine .inl ?_
    obtain ⟨h1, h2⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset (C.inside k' v hv'))
      (C.inside k u hu') (by rw [← C.coe_point k hu, e, C.coe_point k' hv])
    exact C.eq_of_path_eq k k' h1.symm u hu v hv h2.symm
  · exact absurd (e.trans (C.point_endTime k' b')) (hdis k hu' _)
  · exact absurd (e.symm.trans (C.point_endTime k b)) (hdis k' hv' _)
  · rw [C.point_endTime, C.point_endTime] at e
    rcases (C.spotPt_eq_iff hc).1 e with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((bijective_strandEnd c).1 h)
      exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨b, b', rfl, rfl, h⟩

/-- The strands are smooth. -/
lemma contMDiffOn_point (k : Strand c) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (C.point k) (Icc 0 1) := fun u hu =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
    (((C.smooth k) u hu).congr (fun _ ht => C.coe_point k ht) (C.coe_point k hu))

/-- The strands are immersed. -/
lemma shadowVelocity_point_ne_zero (k : Strand c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    shadowVelocity (C.point k) u ≠ 0 := by
  obtain ⟨L, hL, hL1⟩ := C.immersed k u hu
  have hd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (C.point k) (Icc 0 1) u :=
    ((C.contMDiffOn_point k) u hu).mdifferentiableWithinAt (by simp)
  intro h0
  have hcomp := ((contMDiff_subtype_val (U := S.punctured) (n := ∞)).mdifferentiable (by simp)
    (C.point k u)).hasMFDerivAt.comp_hasMFDerivWithinAt u hd.hasMFDerivWithinAt
  have hL' := hcomp.congr_of_eventuallyEq
    (f₁ := T.face k.1.1 ∘ C.path k) (eventually_nhdsWithin_of_forall fun t ht =>
      (C.coe_point k ht).symm) (C.coe_point k hu).symm
  have hu' := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one u hu)
  refine hL1 ?_
  rw [hu'.eq hL hL']
  exact Eq.trans (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (C.point k u)) h0) (map_zero _)

/-- The spots get heights in the unit interval that agree at glued spots, differ on each side and
increase along the boundary edges. -/
theorem exists_spotHeight (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) :
    ∃ lev : Spot c → ℝ, (∀ q, lev q ∈ Ioo (0 : ℝ) 1) ∧ (∀ q, lev (glueSpot hc q) = lev q) ∧
      (∀ q q', q.1 = q'.1 → lev q = lev q' → q = q') ∧
      ∀ q q', T.gluing.glueSide q.1 = q.1 → T.gluing.glueSide q'.1 = q'.1 →
        S.BoundaryPrecedes (C.spotPt q).1 (C.spotPt q').1 → lev q < lev q' := by
  classical
  choose H hHi hHI hHord using fun (h : Fin T.numFaces × Fin 3)
      (hb : T.gluing.glueSide h = h) =>
    (C.band h).exists_boundaryOrder ((T.gluing_isBoundaryEdge_iff _).1 (glueSide_eq_self_iff.1 hb))
      (fun i : Fin (c h + c (prevSide h)) => spotPos c ⟨h, i⟩) fun i j e => by
        simpa using (spotPos_eq_iff c (q := ⟨h, i⟩) (q' := ⟨h, j⟩) rfl).1 e
  let N := Fintype.equivFin (Fin T.numFaces × Fin 3)
  let lev : Spot c → ℝ := fun q =>
    if hb : T.gluing.glueSide q.1 = q.1 then H q.1 hb q.2
    else if N q.1 < N (T.gluing.glueSide q.1) then Real.sigmoid (spotPos c q)
    else Real.sigmoid (-spotPos c q)
  refine ⟨lev, fun q => ?_, fun q => ?_, fun q q' h e => ?_, fun q q' hq hq' hpre => ?_⟩
  · simp only [lev]
    split_ifs
    exacts [hHI _ _ _, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
      ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩]
  · by_cases hb : T.gluing.glueSide q.1 = q.1
    · rw [glueSpot, if_pos hb]
    have hg : T.gluing.glueSide (glueSpot hc q).1 ≠ (glueSpot hc q).1 := by
      rw [glueSpot_fst, involutive_glueSide]
      exact Ne.symm hb
    simp only [lev, dif_neg hb, dif_neg hg]
    rw [spotPos_glueSpot hc hb, neg_neg, glueSpot_fst, involutive_glueSide]
    rcases lt_or_gt_of_ne (N.injective.ne hb) with hlt | hlt
    · rw [if_pos hlt, if_neg hlt.not_gt]
    · rw [if_neg hlt.not_gt, if_pos hlt]
  · obtain ⟨h₁, i⟩ := q
    obtain ⟨h₂, j⟩ := q'
    obtain rfl : h₁ = h₂ := h
    simp only [lev] at e
    split_ifs at e with hb hN
    · rw [hHi _ _ e]
    · exact (spotPos_eq_iff c (q := ⟨h₁, i⟩) (q' := ⟨h₁, j⟩) rfl).1 (Real.sigmoid_injective e)
    · exact (spotPos_eq_iff c (q := ⟨h₁, i⟩) (q' := ⟨h₁, j⟩) rfl).1
        (neg_injective (Real.sigmoid_injective e))
  · have hside : T.side q'.1.1 q'.1.2 = T.side q.1.1 q.1.2 :=
      (T.eq_of_sameBoundaryEdge_of_mem (sameBoundaryEdge_of_boundaryPrecedes hpre)
        (C.spotPt_mem q) (C.spotPt_mem q')).symm
    obtain ⟨h₁, i⟩ := q
    obtain ⟨h₂, j⟩ := q'
    obtain rfl : h₂ = h₁ := by_contra fun hne =>
      hne ((glueSide_eq_of_side_eq (G := T.gluing) hne hside).symm.trans hq)
    simp only [lev, dif_pos hq]
    exact hHord h₂ hq i j hpre

/-- The height along a strand: constant near both ends. -/
def strandHeight (lev : Spot c → ℝ) (k : Strand c) (u : ℝ) : ℝ :=
  lev (strandEnd c (k, false)) +
    (lev (strandEnd c (k, true)) - lev (strandEnd c (k, false))) * Real.smoothTransition (3 * u - 1)

omit C in
/-- The height along a strand is smooth. -/
lemma contDiff_strandHeight (lev : Spot c → ℝ) (k : Strand c) :
    ContDiff ℝ ∞ (strandHeight lev k) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

omit C in
/-- The height along a strand stays between its ends. -/
lemma strandHeight_mem {lev : Spot c → ℝ} (h : ∀ q, lev q ∈ Ioo (0 : ℝ) 1) (k : Strand c)
    (u : ℝ) : strandHeight lev k u ∈ Ioo (0 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg (3 * u - 1)
  have h₁ := Real.smoothTransition.le_one (3 * u - 1)
  have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (h (strandEnd c (k, false)))
    (h (strandEnd c (k, true))) ⟨h₀, h₁⟩
  simpa [strandHeight, mul_comm] using this

omit C in
/-- Near an end the height is that of the spot. -/
lemma eventually_strandHeight (lev : Spot c → ℝ) (k : Strand c) (b : Bool) :
    ∀ᶠ u in 𝓝 (endTime b), strandHeight lev k u = lev (strandEnd c (k, b)) := by
  cases b
  · filter_upwards [Iio_mem_nhds (show endTime false < 1 / 3 by norm_num [endTime])] with u hu
    simp [strandHeight, Real.smoothTransition.zero_of_nonpos (show 3 * u - 1 ≤ 0 by
      linarith [mem_Iio.1 hu])]
  · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < endTime true by norm_num [endTime])] with u hu
    simp [strandHeight, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * u - 1 by
      linarith [mem_Ioi.1 hu])]

end Canon.IdealTriangulation.StrandChords

end
