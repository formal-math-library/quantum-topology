import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftValue
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftWindow
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningResolution
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# The Kauffman relation for the values of slid links

Heights for a crossing and its two smoothings are read from one field outside a window and are
those of the models inside. So the slid tangles form a Kauffman triple in the column over the slid
window, and the values obey the Kauffman relation.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.shiftValue_kauffman`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

lemma IsLineField.sub_mul {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ} (hG : IsLineField S G)
    {a : S.carrier → ℝ} (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ a) :
    IsLineField S fun x u => (1 - a x) * G x u where
  smul x u r hr := by simp only [hG.smul x u r hr]
  contDiffOn b c hc hv := (contDiffOn_const.sub
    (contMDiffOn_iff_contDiffOn.1 (ha.comp_contMDiffOn hc))).mul (hG.contDiffOn b c hc hv)

lemma IsLineField.add {G G' : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ} (hG : IsLineField S G)
    (hG' : IsLineField S G') : IsLineField S fun x u => G x u + G' x u where
  smul x u r hr := by simp only [hG.smul x u r hr, hG'.smul x u r hr]
  contDiffOn b c hc hv := (hG.contDiffOn b c hc hv).add (hG'.contDiffOn b c hc hv)

open Classical in
/-- The raw heights that lift the strand on the first axis of a window over the other. -/
def crossingLift (hφ : IsPlanarWindow S φ) (x : S.carrier) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x ∈ range φ then
    Real.tan (bend (hφ.coords x 0 ^ 2)) * (16 * bend (hφ.coords x 1 ^ 2)) *
      (hφ.coords.differential x u 0 ^ 2 /
        (hφ.coords.differential x u 0 ^ 2 + hφ.coords.differential x u 1 ^ 2))
  else 0

lemma crossingLift_eq_zero (hφ : IsPlanarWindow S φ) {x : S.carrier}
    (hx : x ∉ φ '' {z | ∀ i, |z i| < 1 / 2}) (u : EuclideanSpace ℝ (Fin 2)) :
    crossingLift hφ x u = 0 := by
  rw [crossingLift]
  split_ifs with h
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨i, hi⟩ : ∃ i, 1 / 2 ≤ |z i| := by
      by_contra hc
      exact hx ⟨z, fun i => not_le.1 fun hi => hc ⟨i, hi⟩, rfl⟩
    have hb : bend (z i ^ 2) = 0 := bend_eq_zero (by nlinarith [sq_abs (z i), abs_nonneg (z i)])
    rw [hφ.coords_apply]
    fin_cases i <;> simp at hb <;> simp [hb]
  · rfl

lemma bend_mem_Ioo (s : ℝ) :
    bend s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [bend_nonneg s, Real.pi_pos], by linarith [bend_le s, Real.pi_gt_three]⟩

lemma isLineField_crossingLift (hφ : IsPlanarWindow S φ) :
    IsLineField S (crossingLift hφ) where
  smul x u r hr := by
    simp only [crossingLift, map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [show (r * hφ.coords.differential x u 0) ^ 2 =
        r ^ 2 * hφ.coords.differential x u 0 ^ 2 by ring,
      show r ^ 2 * hφ.coords.differential x u 0 ^ 2 + (r * hφ.coords.differential x u 1) ^ 2 =
        r ^ 2 * (hφ.coords.differential x u 0 ^ 2 + hφ.coords.differential x u 1 ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  contDiffOn a c hc hv := by
    intro t ht
    set κ := hφ.coords
    by_cases hx : c t ∈ φ '' {z | ∀ i, |z i| ≤ 1 / 2}
    · have hsrc : c t ∈ range φ := image_subset_range _ _ hx
      obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hc.continuousOn _ hφ.isOpenMap.isOpen_range
      have htO : t ∈ O := (hOeq.le ⟨hsrc, ht⟩).1
      have hmem : ∀ s ∈ paramDomain a ∩ O, c s ∈ range φ := fun s hs => (hOeq.ge ⟨hs.2, hs.1⟩).1
      have hu : UniqueDiffOn ℝ (paramDomain a ∩ O) := (uniqueDiffOn_paramDomain a).inter hO
      have hg : ContDiffOn ℝ ∞ (fun s => κ (c s)) (paramDomain a ∩ O) :=
        contMDiffOn_iff_contDiffOn.1
          (κ.contMDiffOn_toFun.comp (hc.mono inter_subset_left) hmem)
      have heq : ∀ s ∈ paramDomain a ∩ O, derivWithin (fun s => κ (c s)) (paramDomain a ∩ O) s =
          κ.differential (c s) (curveVelocityWithin S a c s) := fun s hs =>
        ((PlaneCoords.hasDerivWithinAt_comp hc hs.1 (hmem s hs)).mono inter_subset_left).derivWithin
          (hu s hs)
      have hd : ContDiffWithinAt ℝ ∞ (fun s => κ.differential (c s) (curveVelocityWithin S a c s))
          (paramDomain a ∩ O) t :=
        (((contDiffOn_infty_iff_derivWithin hu).1 hg).2 t ⟨ht, htO⟩).congr
          (fun s hs => (heq s hs).symm) (heq t ⟨ht, htO⟩).symm
      have hne : κ.differential (c t) (curveVelocityWithin S a c t) ≠ 0 := fun h =>
        hv t ht (κ.injective_differential hsrc (h.trans (map_zero _).symm))
      have hn : κ.differential (c t) (curveVelocityWithin S a c t) 0 ^ 2 +
          κ.differential (c t) (curveVelocityWithin S a c t) 1 ^ 2 ≠ 0 := fun h => hne (by
        obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
        ext i
        fin_cases i
        exacts [(pow_eq_zero_iff two_ne_zero).1 a, (pow_eq_zero_iff two_ne_zero).1 b])
      have hi : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i :=
        fun i => contDiff_piLp_apply 2
      have hz : ∀ i, ContDiffWithinAt ℝ ∞ (fun s => κ (c s) i) (paramDomain a ∩ O) t := fun i =>
        (hi i).contDiffAt.comp_contDiffWithinAt t (hg t ⟨ht, htO⟩)
      have hw : ∀ i, ContDiffWithinAt ℝ ∞
          (fun s => κ.differential (c s) (curveVelocityWithin S a c s) i)
          (paramDomain a ∩ O) t := fun i => (hi i).contDiffAt.comp_contDiffWithinAt t hd
      refine ContDiffWithinAt.congr (f := fun s => Real.tan (bend (κ (c s) 0 ^ 2)) *
          (16 * bend (κ (c s) 1 ^ 2)) *
          (κ.differential (c s) (curveVelocityWithin S a c s) 0 ^ 2 /
            (κ.differential (c s) (curveVelocityWithin S a c s) 0 ^ 2 +
              κ.differential (c s) (curveVelocityWithin S a c s) 1 ^ 2))) ?_ (fun s hs => ?_) ?_
        |>.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hO.mem_nhds htO))
      · have hb : ∀ i, ContDiffWithinAt ℝ ∞ (fun s => bend (κ (c s) i ^ 2))
            (paramDomain a ∩ O) t := fun i =>
          ContDiffAt.comp_contDiffWithinAt (g := bend) (f := fun s => κ (c s) i ^ 2) t
            contDiff_bend.contDiffAt ((hz i).pow 2)
        have htan : ContDiffWithinAt ℝ ∞ (fun s => Real.tan (bend (κ (c s) 0 ^ 2)))
            (paramDomain a ∩ O) t :=
          ContDiffAt.comp_contDiffWithinAt (g := Real.tan) (f := fun s => bend (κ (c s) 0 ^ 2)) t
            (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
              (bend_mem_Ioo _)).ne') (hb 0)
        exact (htan.mul (contDiffWithinAt_const.mul (hb 1))).mul
          (((hw 0).pow 2).div (((hw 0).pow 2).add ((hw 1).pow 2)) hn)
      · simp only [crossingLift, if_pos (hmem s hs)]; rfl
      · simp only [crossingLift, if_pos hsrc]; rfl
    · have hcl : IsClosed (φ '' {z | ∀ i, |z i| ≤ 1 / 2}) := by
        refine (IsCompact.image ?_ hφ.1.continuous).isClosed
        have e : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| ≤ 1 / 2} =
            EuclideanSpace.equiv (Fin 2) ℝ ⁻¹' univ.pi fun _ => Icc (-(1 / 2)) (1 / 2) := by
          ext v
          simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
          rfl
        rw [e]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
          (isCompact_univ_pi fun _ => isCompact_Icc)
      have h0 : ∀ s, c s ∉ φ '' {z | ∀ i, |z i| ≤ 1 / 2} →
          crossingLift hφ (c s) (curveVelocityWithin S a c s) = 0 := fun s hs =>
        crossingLift_eq_zero hφ (fun h => hs (image_mono
          (show {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| < 1 / 2} ⊆ {z | ∀ i, |z i| ≤ 1 / 2} from
            fun z hz i => (hz i).le) h)) _
      refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ (h0 t hx)
      filter_upwards [(hc.continuousOn t ht).eventually_mem (hcl.isOpen_compl.mem_nhds hx)]
        with s hs using h0 s hs

namespace ShiftBoxes

variable (B : ShiftBoxes S) {L L' : Link S} {G G' : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The signed ends of a slid link. -/
lemma statedEnds_shiftTangle {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) :
    (B.shiftTangle L h H).statedEnds =
      {q | ∃ i b, L.isArc i = true ∧ q = ((B.shiftBand L h i (endParam b)).proj, 1)} := by
  ext q
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    exact ⟨arcOf L i, b, arcOf_isArc L i, by rw [← arcTime_eq]; rfl⟩
  · rintro ⟨i, b, hi, rfl⟩
    refine ⟨(Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, b), ?_⟩
    show ((B.shiftBand L h (arcOf L _) (endTime b)).proj, (1 : ℤˣ)) = _
    rw [arcTime_eq]
    simp [arcOf]

variable (φ) in
/-- The part of a slid link over the outside of the square of a window. -/
def slidOutside (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : Set (FramedPoint S.punctured) :=
  ⋃ i, B.shiftBand L h i '' (paramDomain (L.isArc i) ∩ L.curve i ⁻¹' (φ '' modelSquare)ᶜ)

variable {B}

lemma shiftBand_field_congr {i : Fin L.numCurves} {t : ℝ}
    (h : G (L.curve i t) = G' (L.curve i t)) :
    B.shiftBand L (fieldHeight G L) i t = B.shiftBand L (fieldHeight G' L) i t := by
  simp only [shiftBand, fieldHeight, h]

/-- Links with one image outside the core of a window and heights from fields which agree outside
the square have the same points outside. -/
lemma slidOutside_subset (hG : IsLineField S G') {W : Set S.carrier} (hW : IsClosed W)
    (hWsq : W ⊆ φ '' modelSquare) (h : L.image \ W = L'.image \ W)
    (hGG : ∀ x ∉ φ '' modelSquare, G x = G' x) :
    B.slidOutside φ L (fieldHeight G L) ⊆ B.slidOutside φ L' (fieldHeight G' L') := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨t, ⟨ht, hout⟩, rfl⟩
  obtain ⟨j, a, ha, hax, e⟩ := exists_shiftBand_field_eq (B := B) (L' := L') hG ht
    (CurveDiagram.directions_eq_of_image_sdiff_eq hW h fun hx => hout (hWsq hx)).le
  exact mem_iUnion.2 ⟨j, a, ⟨ha, by rwa [mem_preimage, hax]⟩,
    e.trans (shiftBand_field_congr (hGG _ hout)).symm⟩

/-- Links with one image outside the core of a window and heights from fields which agree outside
the square have the same signed ends. -/
lemma statedEnds_subset (hG : IsLineField S G') {W : Set S.carrier} (hW : IsClosed W)
    (hWm : ∀ y ∈ S.marked, y ∉ W) (h : L.image \ W = L'.image \ W)
    (hGG : ∀ x ∈ S.marked, G x = G' x) (H : IsLinkHeight L (fieldHeight G L))
    (H' : IsLinkHeight L' (fieldHeight G' L')) :
    (B.shiftTangle L _ H).statedEnds ⊆ (B.shiftTangle L' _ H').statedEnds := by
  rw [B.statedEnds_shiftTangle, B.statedEnds_shiftTangle]
  rintro _ ⟨i, b, hi, rfl⟩
  have hm := L.isTransverse.end_mem_marked hi b
  have ht : endParam b ∈ paramDomain (L.isArc i) := by
    rw [hi]; cases b <;> simp [endParam, paramDomain]
  obtain ⟨j, a, ha, hax, e⟩ := exists_shiftBand_field_eq (B := B) (L' := L') hG ht
    (CurveDiagram.directions_eq_of_image_sdiff_eq hW h (hWm _ hm)).le
  obtain ⟨hj, c, rfl⟩ := (L'.isTransverse.mem_marked_iff ha).1 (hax ▸ hm)
  exact ⟨j, c, hj, by rw [e, shiftBand_field_congr (hGG _ hm)]⟩

/-- A slid link is its part outside the square and a model in the column over the slid square,
when its strands in the square have exactly the heights of the model. -/
lemma support_shiftTangle_eq (hφ : IsPlanarWindow S φ) (H : IsLinkHeight L (fieldHeight G L))
    (hG : IsLineField S G) {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hin : ∀ z ∈ modelSquare, ∀ u ∈ L.directions (φ z),
      modelPoint (z 0) (z 1) (Real.arctan (G (φ z) u)) ∈ M ∩ modelBox)
    (hout : ∀ q ∈ M ∩ modelBox, ∃ u ∈ L.directions (φ (Skein.planePoint q)),
      Real.arctan (G (φ (Skein.planePoint q)) u) = q 2) :
    (B.shiftTangle L _ H).support = B.slidOutside φ L (fieldHeight G L) ∪
      columnPiece (B.slideWindow hφ ∘ Skein.planePoint) (1 / 2) (1 / 4) (M ∩ modelBox) := by
  have hpt : ∀ (i : Fin L.numCurves) (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (y : ℝ),
      t ∈ paramDomain (L.isArc i) → L.curve i t = φ z → fieldHeight G L i t = y →
      B.shiftBand L (fieldHeight G L) i t =
        columnPoint (B.slideWindow hφ) (1 / 2) (1 / 4)
          (modelPoint (z 0) (z 1) (Real.arctan y)) := by
    intro i t z y ht hx hy
    have hin' : t ∈ innerDomain (L.isArc i) :=
      CurveDiagram.mem_innerDomain_of_notMem_marked ht (hx ▸ (hφ.2.2 z).2.1)
    have hp : Skein.planePoint (modelPoint (z 0) (z 1) (Real.arctan y)) = z := by
      ext k; fin_cases k <;> rfl
    have hs : B.slidePunctured L.toCurveDiagram i t = B.slideWindow hφ z := Subtype.ext (by
      show B.slideCurve L.toCurveDiagram i t = B.slide (φ z)
      rw [B.slideCurve_inner _ hin', hx])
    rw [shiftBand, columnPoint, hp, hs, hy, squash, modelPoint_two]
    ring_nf
  rw [B.support_shiftTangle, columnPiece_eq]
  refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset (iUnion_mono fun i =>
    image_mono inter_subset_left) ?_)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hx : L.curve i t ∈ φ '' modelSquare
    · obtain ⟨z, hz, hzx⟩ := hx
      have hin' : t ∈ innerDomain (L.isArc i) :=
        CurveDiagram.mem_innerDomain_of_notMem_marked ht (hzx ▸ (hφ.2.2 z).2.1)
      refine .inr ⟨_, hin z hz (curveVelocityWithin S (L.isArc i) (L.curve i) t)
        ⟨i, t, ht, hzx.symm, by simpa using CurveDiagram.isStrandDirection_smul hin' one_ne_zero⟩,
        (hpt i t z _ ht hzx.symm ?_).symm⟩
      rw [fieldHeight, hzx]
    · exact .inl (mem_iUnion.2 ⟨i, t, ⟨ht, hx⟩, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, ⟨i, t, ht, hx, r, hr, -, rfl⟩, hu⟩ := hout q hq
    refine mem_iUnion.2 ⟨i, t, ht, ?_⟩
    rw [hG.smul _ _ _ hr] at hu
    rw [hpt i t (Skein.planePoint q) _ ht hx rfl]
    refine congrArg _ (eq_modelPoint_iff.2 ⟨rfl, rfl, ?_⟩).symm
    rw [fieldHeight, hx, hu]

/-- The part outside avoids the column. -/
lemma isColumn_slidOutside (hφ : IsPlanarWindow S φ) (h : Fin L.numCurves → ℝ → ℝ) :
    IsColumn (B.slideWindow hφ ∘ Skein.planePoint) modelBox (1 / 2) (1 / 4)
      (B.slidOutside φ L h) := by
  refine ⟨by norm_num, by norm_num, by norm_num, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
  obtain ⟨i, t, ⟨ht, hout⟩, rfl⟩ := mem_iUnion.1 hz
  have hsq : Skein.planePoint p ∈ modelSquare := fun k => by
    fin_cases k <;> simpa [Skein.planePoint] using hp _
  have e1 : B.slide (φ (Skein.planePoint p)) = B.slideCurve L.toCurveDiagram i t :=
    congrArg (fun y : S.punctured × ℝ => (y.1 : S.carrier)) e
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · rw [B.slideCurve_inner _ hin] at e1
    exact hout ⟨_, hsq, B.injOn_slide (hφ.notMem_boundary _)
      (notMem_boundary_inner L.toCurveDiagram hin) e1⟩
  · rw [B.slideCurve_end _ hi] at e1
    exact B.slide_notMem_boundary (hφ.notMem_boundary _) (e1 ▸ B.edgePlace_mem_boundary _ _)

variable (B) {R : Type*} [CommRing R] (v : Rˣ) {LA LB : Link S}

/-- At the centre of a window the lift is highest on the first axis and zero on the second. -/
lemma crossingLift_apply (hφ : IsPlanarWindow S φ) {z : EuclideanSpace ℝ (Fin 2)}
    (u : EuclideanSpace ℝ (Fin 2)) :
    crossingLift hφ (φ z) u = Real.tan (bend (z 0 ^ 2)) * (16 * bend (z 1 ^ 2)) *
      (hφ.coords.differential (φ z) u 0 ^ 2 / (hφ.coords.differential (φ z) u 0 ^ 2 +
        hφ.coords.differential (φ z) u 1 ^ 2)) := by
  rw [crossingLift, if_pos (mem_range_self z), hφ.coords_apply]

/-- Near the centre a strand of a crossing runs along one of the axes, at its model height. -/
lemma crossingLift_cases (hφ : IsPlanarWindow S φ)
    (hD : HasShape φ crossingPairShape L.toCurveDiagram) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ i, |z i| < 19 / 20) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ L.directions (φ z)) :
    (z 1 = 0 ∧ hφ.coords.differential (φ z) u 1 = 0 ∧
        crossingLift hφ (φ z) u = Real.tan (bend (z 0 ^ 2))) ∨
      (z 0 = 0 ∧ hφ.coords.differential (φ z) u 0 = 0 ∧ crossingLift hφ (φ z) u = 0) := by
  obtain ⟨m, s, hms, r, hr⟩ := hD.exists_piece_direction hφ hz hu
  have h0 : hφ.coords.differential (φ z) u ≠ 0 := fun e => by
    obtain ⟨i, t, ht, -, ρ, hρ, -, hue⟩ := id hu
    have := hφ.coords.injective_differential (mem_range_self z) (e.trans (map_zero _).symm)
    exact smul_ne_zero hρ (L.isTransverse.2.2.1 i t ht) (hue.symm.trans this)
  have d0 : deriv (fun s : ℝ => Canon.planePoint s 0) s = Canon.planePoint 1 0 :=
    (Canon.SmoothDisc.hasDerivAt_planePoint (hasDerivAt_id s) (hasDerivAt_const s (0 : ℝ))).deriv
  have d1 : deriv (fun s : ℝ => Canon.planePoint 0 s) s = Canon.planePoint 0 1 :=
    (Canon.SmoothDisc.hasDerivAt_planePoint (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s)).deriv
  rw [crossingLift_apply]
  fin_cases m
  · left
    have e1 : z 1 = 0 := by rw [← hms]; simp [crossingPairShape]
    simp only [Fin.zero_eta, crossingPairShape, Matrix.cons_val_zero, d0] at hr
    have v1 : hφ.coords.differential (φ z) u 1 = 0 := by rw [hr]; simp
    have v0 : hφ.coords.differential (φ z) u 0 ≠ 0 := fun e => h0 (by
      ext k; fin_cases k
      exacts [e, v1])
    refine ⟨e1, v1, ?_⟩
    rw [e1, v1, show bend ((0 : ℝ) ^ 2) = 1 / 16 by
      simp [bend, Real.smoothTransition.one_of_one_le le_rfl]]
    field_simp
    ring
  · right
    have e0 : z 0 = 0 := by rw [← hms]; simp [crossingPairShape]
    simp only [Fin.mk_one, crossingPairShape, Matrix.cons_val_one, Matrix.cons_val_zero, d1] at hr
    have v0 : hφ.coords.differential (φ z) u 0 = 0 := by rw [hr]; simp
    exact ⟨e0, v0, by simp [v0]⟩

/-- **The Kauffman relation holds for the values of slid links.** -/
theorem shiftValue_kauffman (h : L.IsKauffmanTriple LA LB) :
    B.shiftValue v L = ((v ^ (2 : ℤ) : Rˣ) : R) • B.shiftValue v LA +
      ((v ^ (-2 : ℤ) : Rˣ) : R) • B.shiftValue v LB := by
  obtain ⟨φ, hr, hover, hout⟩ := h
  -- the given square is free of other crossings
  obtain ⟨hcA, hcB⟩ := hr.crossingPoints_eq
  set U := φ '' modelSquare with hU
  have hφ := hr.1
  have hUm : ∀ y ∈ S.marked, y ∉ U := fun y hy ⟨p, _, hp⟩ => (hφ.2.2 p).2.1 (hp ▸ hy)
  have hnoA : ∀ x ∈ U, x ∉ LA.crossingPoints := by
    rintro _ ⟨z, hz, rfl⟩
    refine CurveDiagram.notMem_crossingPoints_of_smoothing hφ (one_pow 2) ?_ hz
    rw [hr.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeA] using hp.1
  have hnoB : ∀ x ∈ U, x ∉ LB.crossingPoints := by
    rintro _ ⟨z, hz, rfl⟩
    refine CurveDiagram.notMem_crossingPoints_of_smoothing hφ (ε := -1) (by norm_num) ?_ hz
    rw [hr.2.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeB, sub_eq_add_neg] using hp.1
  have hnoL : ∀ x ∈ U, x ∈ L.crossingPoints → x = φ 0 := fun x hx hc =>
    by_contra fun hne => hnoA x hx (hcA.ge ⟨hc, hne⟩)
  -- outside the core the three links have the same points
  have hW : L.toCurveDiagram.IsCrossingWindow φ := hr.isCrossingWindow
  obtain ⟨hiA, hiB⟩ := hW.isResolution_iff.1 hr
  set W := φ '' coreDisc with hWd
  have hWc : IsClosed W := ((isCompact_closedBall 0 _).image hφ.1.continuous).isClosed
  have hWU : W ⊆ U := image_mono coreDisc_subset_modelSquare
  have hWm : ∀ y ∈ S.marked, y ∉ W := fun y hy h => hUm y hy (hWU h)
  have hsA : LA.image \ W = L.image \ W := by
    rw [hiA]; ext x; constructor
    · rintro ⟨hx | hx, hxW⟩
      exacts [⟨hx.1, hxW⟩, absurd (image_mono inter_subset_right hx) hxW]
    · exact fun hx => ⟨.inl hx, hx.2⟩
  have hsB : LB.image \ W = L.image \ W := by
    rw [hiB]; ext x; constructor
    · rintro ⟨hx | hx, hxW⟩
      exacts [⟨hx.1, hxW⟩, absurd (image_mono inter_subset_right hx) hxW]
    · exact fun hx => ⟨.inl hx, hx.2⟩
  obtain ⟨htA, hNA⟩ := Link.endpointTwist_numEndPairs_eq_of_sdiff_eq hWc hWm hsA
    fun y hy => (hout y (hUm y hy)).1
  obtain ⟨htB, hNB⟩ := Link.endpointTwist_numEndPairs_eq_of_sdiff_eq hWc hWm hsB
    fun y hy => (hout y (hUm y hy)).2
  -- the inner window
  have hr' := hr.comp_shrinkPlane
  set χ := φ ∘ shrinkPlane with hχd
  have hχ := hr'.1
  have hχU : χ '' {z | ∀ i, |z i| ≤ 1} ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem φ (shrinkPlane_mem_modelSquare hz)
  have hsqU : χ '' modelSquare ⊆ U := fun x hx =>
    hχU (image_mono (show modelSquare ⊆ {z | ∀ i, |z i| ≤ 1} from fun z hz i => (hz i).le) hx)
  have hWχ : W ⊆ χ '' modelSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, coreDisc_subset_modelSquare hz,
      congrArg φ (shrinkPlane_eq_self (abs_le_of_mem_coreDisc hz))⟩
  have hD : HasShape χ crossingPairShape L.toCurveDiagram := hr'.2.1
  -- the common field
  have hcl : IsClosed (χ '' {z | ∀ i, |z i| ≤ 1}) := by
    refine (IsCompact.image ?_ hχ.1.continuous).isClosed
    have e : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| ≤ 1} =
        EuclideanSpace.equiv (Fin 2) ℝ ⁻¹' univ.pi fun _ => Icc (-1) 1 := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
      rfl
    rw [e]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨a, ha0, ha1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2)
    (hφ.isOpenMap _ isOpen_modelSquare).isClosed_compl hcl
    (disjoint_compl_left_iff_subset.2 hχU) (n := ⊤)
  obtain ⟨G₀, F₀⟩ := exists_shiftField B L
  set G := fun x u => (1 - a x) * G₀ x u with hGd
  set GX := fun x u => G x u + crossingLift hχ x u with hGXd
  have hG : IsLineField S G := F₀.line.sub_mul a.contMDiff
  have hGL : IsLineField S GX := hG.add (isLineField_crossingLift hχ)
  have hlift0 : ∀ x ∉ χ '' modelSquare, ∀ u, crossingLift hχ x u = 0 := fun x hx u =>
    crossingLift_eq_zero hχ (fun h => hx (image_mono
      (show {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| < 1 / 2} ⊆ modelSquare from
        fun z hz i => (hz i).trans (by norm_num)) h)) u
  have hGout : ∀ x ∉ U, G x = G₀ x := fun x hx => funext fun u => by
    have e : a x = 0 := ha0 hx
    simp [hGd, e]
  have hGXG : ∀ x ∉ χ '' modelSquare, GX x = G x := fun x hx => funext fun u => by
    simp [hGXd, hlift0 x hx]
  have hG0 : ∀ z ∈ modelSquare, ∀ u, G (χ z) u = 0 := fun z hz u => by
    have e : a (χ z) = 1 := ha1 (mem_image_of_mem χ fun i => (hz i).le)
    simp [hGd, e]
  have hGX0 : ∀ z ∈ modelSquare, ∀ u, GX (χ z) u = crossingLift hχ (χ z) u := fun z hz u => by
    simp [hGXd, hG0 z hz]
  have hχ0 : χ 0 = φ 0 := congrArg φ (shrinkPlane_eq_self fun i => by simp; norm_num)
  have h0sq : (0 : EuclideanSpace ℝ (Fin 2)) ∈ modelSquare := fun i => by simp
  have hmark : ∀ {X : Link S}, X.image \ W = L.image \ W → ∀ p : S.marked,
      ∀ u ∈ X.directions p, G p u = -B.endCoord p u := fun hX p u hu => by
    rw [hGout p (hUm p p.2)]
    exact F₀.marked p u
      ((CurveDiagram.directions_eq_of_image_sdiff_eq hWc hX (hWm p p.2)).le hu)
  have hX : ∀ {X : Link S}, X.image \ W = L.image \ W → (∀ x ∈ U, x ∉ X.crossingPoints) →
      (∀ x ∉ U, X.IsOver x = L.IsOver x) → IsShiftField B X G := fun {X} hXi hno hov =>
    { line := hG
      crossing := fun x hx u w hc => by
        by_cases hxU : x ∈ U
        · exact absurd (hc.mem_crossingPoints_or_marked.resolve_right hx) (hno x hxU)
        · rw [hGout x hxU]
          exact F₀.crossing x hx u w (hov x hxU ▸ hc)
      marked := hmark hXi }
  have FA : IsShiftField B LA G := hX hsA hnoA fun x hx => (hout x hx).1
  have FB : IsShiftField B LB G := hX hsB hnoB fun x hx => (hout x hx).2
  have hsmall : ∀ i : Fin 2, |(0 : EuclideanSpace ℝ (Fin 2)) i| < 19 / 20 := fun i => by simp
  have FL : IsShiftField B L GX := by
    refine ⟨⟨hGL, fun x hx u w hc => ?_⟩, fun p u hu => ?_⟩
    rotate_left
    · rw [hGXG p fun h => hUm p p.2 (hsqU h)]
      exact hmark rfl p u hu
    by_cases hxU : x ∈ U
    rotate_left
    · rw [hGXG x fun h => hxU (hsqU h), hGout x hxU]
      exact F₀.crossing x hx u w hc
    obtain rfl : x = χ 0 :=
      (hnoL x hxU (hc.mem_crossingPoints_or_marked.resolve_right hx)).trans hχ0.symm
    obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ := id hc
    obtain ⟨i', s', hs', j', t', ht', hi', hj', hlt', hu', hw'⟩ := hover
    rw [hGX0 0 h0sq, hGX0 0 h0sq]
    have hκ : ∀ k : Fin 2, hχ.coords.differential (χ 0)
        (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single k 1)) = EuclideanSpace.single k 1 := by
      intro k
      have e : χ =ᶠ[𝓝 0] φ := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
          (show (0 : ℝ) < 13 / 20 by norm_num)] with z hz
        exact congrArg φ (shrinkPlane_eq_self (abs_le_of_mem_coreDisc hz))
      rw [← e.mfderiv_eq]
      exact hχ.differential_coords_mfderiv 0 _
    -- a strand along an axis has the height of the axis
    have hshare : ∀ {k k' : Fin L.numCurves} {q q' : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {l : Fin 2},
        q ∈ paramDomain (L.isArc k) → L.curve k q = χ 0 → L.IsStrandDirection k q y →
        hχ.coords.differential (χ 0) y (1 - l) = 0 →
        q' ∈ paramDomain (L.isArc k') → L.curve k' q' = φ 0 →
        L.IsStrandDirection k' q' (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single l 1)) →
        L.height k q = L.height k' q' := by
      intro k k' q q' y l hq hk hy h0 hq' hk' hd
      have hm : L.curve k' q' ∉ S.marked := hk' ▸ (hφ.2.2 0).2.1
      have hin' := CurveDiagram.mem_innerDomain_of_notMem_marked hq' hm
      obtain ⟨r, hr0, -, hre⟩ := id hy
      obtain ⟨r', hr', -, hr'e⟩ := id hd
      set c := hχ.coords.differential (χ 0) y l
      have hy' : y = c • mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single l 1) := by
        refine (hχ.coords.eq_smul_iff (mem_range_self 0) _ _ _).2 ?_
        rw [hκ l]
        ext n
        fin_cases l <;> fin_cases n <;> simp [c] at h0 ⊢ <;> exact h0
      have hc : c ≠ 0 := fun e => by
        rw [e, zero_smul, hre] at hy'
        exact smul_ne_zero hr0 (L.isTransverse.2.2.1 k q hq) hy'
      refine Link.height_eq hy ?_ hq hq' (hk.trans (hk'.trans hχ0.symm).symm)
      have : L.IsStrandDirection k' q'
          ((c * r') • curveVelocityWithin S (L.isArc k') (L.curve k') q') :=
        CurveDiagram.isStrandDirection_smul hin' (mul_ne_zero hc hr')
      convert this using 2
      rw [hy', mul_smul]
      exact congrArg (c • ·) hr'e
    rcases crossingLift_cases hχ hD hsmall (⟨i, s, hs, hi, hu⟩ : u ∈ L.directions (χ 0)) with
      ⟨-, hu1, hul⟩ | ⟨-, hu0, hul⟩ <;>
    rcases crossingLift_cases hχ hD hsmall (⟨j, t, ht, hj, hw⟩ : w ∈ L.directions (χ 0)) with
      ⟨-, hw1, hwl⟩ | ⟨-, hw0, hwl⟩
    · linarith [hshare (l := 0) hs hi hu hu1 hs' hi' hu', hshare (l := 0) ht hj hw hw1 hs' hi' hu']
    · rw [hul, hwl]
      simpa using Real.tan_pos_of_pos_of_lt_pi_div_two (bend_pos (by norm_num : (0 : ℝ) < 1 / 4))
        (bend_mem_Ioo _).2
    · linarith [hshare (l := 1) hs hi hu hu0 ht' hj' hw', hshare (l := 0) ht hj hw hw1 hs' hi' hu']
    · linarith [hshare (l := 1) hs hi hu hu0 ht' hj' hw', hshare (l := 1) ht hj hw hw0 ht' hj' hw']
  -- the three tangles agree outside the inner square
  have hne : ∀ {X : Link S} {H : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}, IsShiftField B X H →
      IsLinkHeight X (fieldHeight H X) := fun F => F.isShiftHeight.toIsLinkHeight
  have hmχ : ∀ y ∈ S.marked, y ∉ χ '' modelSquare := fun y hy h => hUm y hy (hsqU h)
  have eA : B.slidOutside χ LA (fieldHeight G LA) = B.slidOutside χ L (fieldHeight GX L) :=
    (slidOutside_subset hGL hWc hWχ hsA fun x hx => (hGXG x hx).symm).antisymm
      (slidOutside_subset hG hWc hWχ hsA.symm hGXG)
  have eB : B.slidOutside χ LB (fieldHeight G LB) = B.slidOutside χ L (fieldHeight GX L) :=
    (slidOutside_subset hGL hWc hWχ hsB fun x hx => (hGXG x hx).symm).antisymm
      (slidOutside_subset hG hWc hWχ hsB.symm hGXG)
  have hmG : ∀ x ∈ S.marked, GX x = G x := fun x hx => hGXG x (hmχ x hx)
  have nA : (B.shiftTangle LA _ (hne FA)).statedEnds = (B.shiftTangle L _ (hne FL)).statedEnds :=
    (statedEnds_subset hGL hWc hWm hsA (fun x hx => (hmG x hx).symm) _ _).antisymm
      (statedEnds_subset hG hWc hWm hsA.symm hmG _ _)
  have nB : (B.shiftTangle LB _ (hne FB)).statedEnds = (B.shiftTangle L _ (hne FL)).statedEnds :=
    (statedEnds_subset hGL hWc hWm hsB (fun x hx => (hmG x hx).symm) _ _).antisymm
      (statedEnds_subset hG hWc hWm hsB.symm hmG _ _)
  have hmb : ∀ {z : EuclideanSpace ℝ (Fin 2)} {y : ℝ}, z ∈ modelSquare → |y| < 1 →
      modelPoint (z 0) (z 1) y ∈ modelBox := fun hz hy =>
    modelPoint_mem_modelBox.2 ⟨hz 0, hz 1, hy⟩
  have hsq : ∀ {q : EuclideanSpace ℝ (Fin 3)}, q ∈ modelBox →
      Skein.planePoint q ∈ modelSquare := fun hq i => by
    fin_cases i <;> simpa [Skein.planePoint] using hq _
  have hex : ∀ {X : Link S} {z : EuclideanSpace ℝ (Fin 2)}, χ z ∈ X.image →
      ∃ u, u ∈ X.directions (χ z) := by
    intro X z hz
    rw [← X.toCurveDiagram.image_toStrands] at hz
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hz
    have ht' := X.Icc_subset_paramDomain i ht
    have e' : X.curve i t = χ z := e
    exact ⟨_, i, t, ht', e', CurveDiagram.isStrandDirection_smul
      (CurveDiagram.mem_innerDomain_of_notMem_marked ht' (e' ▸ (hχ.2.2 z).2.1)) one_ne_zero⟩
  -- the smoothings are flat
  have sA : (B.shiftTangle LA _ (hne FA)).support = B.slidOutside χ LA (fieldHeight G LA) ∪
      columnPiece (B.slideWindow hχ ∘ Skein.planePoint) (1 / 2) (1 / 4)
        (smoothingModelA ∩ modelBox) := by
    refine support_shiftTangle_eq hχ _ hG (fun z hz u hu => ?_) fun q ⟨hq, hqb⟩ => ?_
    · rw [hG0 z hz, Real.arctan_zero]
      obtain ⟨i, t, ht, e, -⟩ := hu
      obtain ⟨y, hy, ey⟩ := hr'.2.2.1.le
        ⟨e ▸ CurveDiagram.apply_mem_image i ht, mem_image_of_mem χ hz⟩
      exact ⟨⟨by simpa [smoothingShapeA, ← hχ.2.1 ey] using hy.1, rfl⟩, hmb hz (by simp)⟩
    · obtain ⟨u, hu⟩ := hex (X := LA) (z := Skein.planePoint q) (hr'.2.2.1.ge
        (mem_image_of_mem χ ⟨by simpa [smoothingShapeA, Skein.planePoint] using hq.1, hsq hqb⟩)).1
      exact ⟨u, hu, by rw [hG0 _ (hsq hqb), Real.arctan_zero, hq.2]⟩
  have sB : (B.shiftTangle LB _ (hne FB)).support = B.slidOutside χ LB (fieldHeight G LB) ∪
      columnPiece (B.slideWindow hχ ∘ Skein.planePoint) (1 / 2) (1 / 4)
        (smoothingModelB ∩ modelBox) := by
    refine support_shiftTangle_eq hχ _ hG (fun z hz u hu => ?_) fun q ⟨hq, hqb⟩ => ?_
    · rw [hG0 z hz, Real.arctan_zero]
      obtain ⟨i, t, ht, e, -⟩ := hu
      obtain ⟨y, hy, ey⟩ := hr'.2.2.2.1.le
        ⟨e ▸ CurveDiagram.apply_mem_image i ht, mem_image_of_mem χ hz⟩
      exact ⟨⟨by simpa [smoothingShapeB, ← hχ.2.1 ey] using hy.1, rfl⟩, hmb hz (by simp)⟩
    · obtain ⟨u, hu⟩ := hex (X := LB) (z := Skein.planePoint q) (hr'.2.2.2.1.ge
        (mem_image_of_mem χ ⟨by simpa [smoothingShapeB, Skein.planePoint] using hq.1, hsq hqb⟩)).1
      exact ⟨u, hu, by rw [hG0 _ (hsq hqb), Real.arctan_zero, hq.2]⟩
  have hatan : ∀ s, Real.arctan (Real.tan (bend s)) = bend s := fun s =>
    Real.arctan_tan (bend_mem_Ioo s).1 (bend_mem_Ioo s).2
  have hshape : ∀ z ∈ modelSquare, ∀ u ∈ L.directions (χ z),
      modelPoint (z 0) (z 1) (Real.arctan (GX (χ z) u)) ∈ crossingModel ∩ modelBox := by
    intro z hz u hu
    rw [hGX0 z hz]
    by_cases hs : ∀ i, |z i| < 19 / 20
    · rcases crossingLift_cases hχ hD hs hu with ⟨h1, -, hl⟩ | ⟨h0, -, hl⟩
      · rw [hl, hatan]
        exact ⟨.inl ⟨h1, rfl⟩, hmb hz (by
          rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (z 0 ^ 2)])⟩
      · rw [hl, Real.arctan_zero]
        exact ⟨.inr ⟨h0, rfl⟩, hmb hz (by simp)⟩
    · obtain ⟨i, t, ht, e, -⟩ := hu
      obtain ⟨y, hy, ey⟩ := hr'.2.1.le
        ⟨e ▸ CurveDiagram.apply_mem_image i ht, mem_image_of_mem χ hz⟩
      obtain rfl := hχ.2.1 ey
      obtain ⟨k, hk⟩ : ∃ k, 19 / 20 ≤ |y k| := by simpa only [not_forall, not_lt] using hs
      rw [crossingLift_eq_zero hχ (fun ⟨w, hw, ew⟩ => by
        have := hw k
        rw [hχ.2.1 ew] at this
        linarith), Real.arctan_zero]
      refine ⟨?_, hmb hz (by simp)⟩
      rcases mul_eq_zero.1 (show y 0 * y 1 = 0 from hy.1) with h | h
      · exact .inr ⟨h, rfl⟩
      · refine .inl ⟨h, (bend_eq_zero ?_).symm⟩
        fin_cases k
        · simp only [Fin.zero_eta] at hk
          show 1 / 4 ≤ y 0 ^ 2
          nlinarith [sq_abs (y 0)]
        · simp only [Fin.mk_one] at hk
          rw [h] at hk
          norm_num at hk
  have sL : (B.shiftTangle L _ (hne FL)).support = B.slidOutside χ L (fieldHeight GX L) ∪
      columnPiece (B.slideWindow hχ ∘ Skein.planePoint) (1 / 2) (1 / 4)
        (crossingModel ∩ modelBox) := by
    refine support_shiftTangle_eq hχ _ hGL hshape fun q ⟨hq, hqb⟩ => ?_
    set z := Skein.planePoint q with hzq
    have hz : z ∈ modelSquare := hsq hqb
    by_cases h0 : z = 0
    · have hsm : ∀ i, |z i| < 19 / 20 := fun i => by simp [h0]
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu := CurveDiagram.mem_directions_of_crossing hχ hr'.2.1 0
        rw [← h0] at hu
        refine ⟨_, hu, (congrArg Real.arctan (hGX0 z hz _)).trans ?_⟩
        rcases crossingLift_cases hχ hD hsm hu with ⟨-, -, hl⟩ | ⟨-, hv, -⟩
        · rw [hl, hatan, h2]; rfl
        · rw [hχ.differential_coords_mfderiv] at hv
          simp at hv
      · have hu := CurveDiagram.mem_directions_of_crossing hχ hr'.2.1 1
        rw [← h0] at hu
        refine ⟨_, hu, (congrArg Real.arctan (hGX0 z hz _)).trans ?_⟩
        rcases crossingLift_cases hχ hD hsm hu with ⟨-, hv, -⟩ | ⟨-, -, hl⟩
        · rw [hχ.differential_coords_mfderiv] at hv
          simp at hv
        · rw [hl, Real.arctan_zero, h2]
    · have hzs : z ∈ crossingShape := by
        rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          simp [crossingShape, hzq, Skein.planePoint, h1]
      obtain ⟨u, hu⟩ := hex (X := L) (hr'.2.1.ge (mem_image_of_mem χ ⟨hzs, hz⟩)).1
      refine ⟨u, hu, ?_⟩
      rcases (hshape z hz u hu).1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hq with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rw [show q 0 = z 0 from rfl] at b2; rw [b2]; simpa using a2
      · exact absurd (plane_ext (show z 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 from b1)
          (show z 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 from a1)) h0
      · exact absurd (plane_ext (show z 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 from a1)
          (show z 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 from b1)) h0
      · rw [b2]; simpa using a2
  have htriple : IsStatedKauffmanTriple S.puncturedOrientation (B.shiftTangle L _ (hne FL))
      (B.shiftTangle LA _ (hne FA)) (B.shiftTangle LB _ (hne FB)) :=
    ⟨B.slideWindow hχ, 1 / 2, 1 / 4, _, (B.shiftTangle L _ (hne FL)).statedEnds,
      B.isPositivePlaneChart_slideWindow hχ, isColumn_slidOutside hχ _,
      ⟨sL, by simp [columnEnds]⟩, ⟨eA ▸ sA, by simp [columnEnds, nA]⟩,
      ⟨eB ▸ sB, by simp [columnEnds, nB]⟩⟩
  have key := congrArg (ReducedStatedSkeinAlgebra.quotientMap S v)
    (StatedSkeinAlgebra.mk_kauffman (o := S.puncturedOrientation) (R := R) (u := v) htriple)
  rw [map_add, map_smul, map_smul] at key
  change ReducedStatedSkeinAlgebra.mk S v _ = _ • ReducedStatedSkeinAlgebra.mk S v _ +
    _ • ReducedStatedSkeinAlgebra.mk S v _ at key
  rw [B.shiftValue_eq_smul_mk_of_order v FL.isShiftHeight,
    B.shiftValue_eq_smul_mk_of_order v FA.isShiftHeight,
    B.shiftValue_eq_smul_mk_of_order v FB.isShiftHeight, key, htA, htB, hNA, hNB, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  simp only [← Units.val_mul]
  congr 3 <;> (rw [mul_comm]; norm_cast)

end ShiftBoxes

end Canon.MarkedSurface

end
