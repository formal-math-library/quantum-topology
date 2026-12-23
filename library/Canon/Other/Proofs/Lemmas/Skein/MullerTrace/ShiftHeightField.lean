import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftTangle
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningDirections
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Heights of a slid link as a function of point and line

Heights for the slid link can be chosen as a function of a point and a tangent line that is
smooth along every regular curve, with any values at the ends. So heights in positive order are
shared by all links with the same points and crossing data, and these give isotopic tangles.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

/-- A function of a point and a tangent vector that depends only on the line of the vector and is
smooth along every regular curve. -/
structure IsLineField (S : MarkedSurface) (G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ) :
    Prop where
  smul : ∀ x u, ∀ r : ℝ, r ≠ 0 → G x (r • u) = G x u
  contDiffOn : ∀ (a : Bool) (c : ℝ → S.carrier),
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a) →
    (∀ t ∈ paramDomain a, curveVelocityWithin S a c t ≠ 0) →
    ContDiffOn ℝ ∞ (fun t => G (c t) (curveVelocityWithin S a c t)) (paramDomain a)

/-- The determinant of two vectors of the plane. -/
def lineDet (u w : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * w 1 - w 0 * u 1

/-- A function of lines with given values at finitely many lines of the plane. -/
def lineInterpolation (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ w ∈ W, f w * ∏ l ∈ W.erase w,
    (lineDet u l) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) / ((lineDet w l) ^ 2 * (u 0 ^ 2 + u 1 ^ 2))

lemma lineInterpolation_smul (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) :
    lineInterpolation W f (r • u) = lineInterpolation W f u := by
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun l _ => ?_)
  simp only [lineDet, PiLp.smul_apply, smul_eq_mul]
  rw [show (r * u 0 * l 1 - l 0 * (r * u 1)) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) =
      r ^ 2 * ((u 0 * l 1 - l 0 * u 1) ^ 2 * (w 0 ^ 2 + w 1 ^ 2)) by ring,
    show (w 0 * l 1 - l 0 * w 1) ^ 2 * ((r * u 0) ^ 2 + (r * u 1) ^ 2) =
      r ^ 2 * ((w 0 * l 1 - l 0 * w 1) ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

lemma lineInterpolation_eq {W : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ W)
    (hsep : ∀ v ∈ W, ∀ l ∈ W, v ≠ l → lineDet v l ≠ 0) (h0 : u ≠ 0) :
    lineInterpolation W f u = f u := by
  have hn : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun h => h0 (by
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    ext i
    fin_cases i
    exacts [(pow_eq_zero_iff two_ne_zero).1 a, (pow_eq_zero_iff two_ne_zero).1 b])
  rw [lineInterpolation, Finset.sum_eq_single_of_mem u hu fun w _ hne => ?_]
  · rw [Finset.prod_eq_one fun l hl => ?_, mul_one]
    exact div_self (mul_ne_zero (pow_ne_zero 2 (hsep u hu l (Finset.mem_of_mem_erase hl)
      (Finset.ne_of_mem_erase hl).symm)) hn)
  · rw [Finset.prod_eq_zero (i := u) (Finset.mem_erase.2 ⟨hne.symm, hu⟩) (by simp [lineDet]),
      mul_zero]

lemma contDiffAt_lineInterpolation (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {u : EuclideanSpace ℝ (Fin 2)} (h0 : u ≠ 0)
    (hsep : ∀ v ∈ W, ∀ l ∈ W, v ≠ l → lineDet v l ≠ 0) :
    ContDiffAt ℝ ∞ (lineInterpolation W f) u := by
  have hn : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun h => h0 (by
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    ext i
    fin_cases i
    exacts [(pow_eq_zero_iff two_ne_zero).1 a, (pow_eq_zero_iff two_ne_zero).1 b])
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v i) u := fun i =>
    (contDiff_piLp_apply 2).contDiffAt
  refine ContDiffAt.sum fun w hw => contDiffAt_const.mul (contDiffAt_prod fun l hl => ?_)
  refine ((((hc 0).mul contDiffAt_const).sub (contDiffAt_const.mul (hc 1))).pow 2 |>.mul
    contDiffAt_const).div (contDiffAt_const.mul (((hc 0).pow 2).add ((hc 1).pow 2))) ?_
  exact mul_ne_zero (pow_ne_zero 2 (hsep w hw l (Finset.mem_of_mem_erase hl)
    (Finset.ne_of_mem_erase hl).symm)) hn

/-- A line field with given values at finitely many lines at finitely many points. -/
theorem exists_lineField (P : Finset S.carrier)
    (W : S.carrier → Finset (EuclideanSpace ℝ (Fin 2)))
    (f : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ)
    (h0 : ∀ x ∈ P, ∀ u ∈ W x, u ≠ 0)
    (hsep : ∀ x ∈ P, ∀ v ∈ W x, ∀ l ∈ W x, v ≠ l → lineDet v l ≠ 0) :
    ∃ G, IsLineField S G ∧ ∀ x ∈ P, ∀ u ∈ W x, G x u = f x u := by
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  choose ρ _ hρ using fun x : P => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2)
    (x : S.carrier)).mem_iff.1 ((hU x).2.mem_nhds (hU x).1)
  let D : P → ∀ y : S.carrier, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun x y => differential (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) (x : S.carrier)) y
  let G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ := fun y u =>
    ∑ x : P, ρ x y * lineInterpolation (W x) (f x) (D x y u)
  refine ⟨G, ⟨fun y u r hr => ?_, fun a c hc hv => ?_⟩, fun y hy u hu => ?_⟩
  · exact Finset.sum_congr rfl fun x _ => by rw [map_smul, lineInterpolation_smul _ _ _ hr]
  · refine ContDiffOn.sum fun x _ t ht => ?_
    by_cases hs : c t ∈ tsupport (ρ x)
    · have hsrc : c t ∈ (chartAt (EuclideanHalfSpace 2) (x : S.carrier)).source :=
        (ρ x).tsupport_subset_chartAt_source hs
      obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hc.continuousOn) _
        (chartAt (EuclideanHalfSpace 2) (x : S.carrier)).open_source
      have hKO : paramDomain a ∩ O ∈ 𝓝[paramDomain a] t :=
        inter_mem_nhdsWithin _ (hO.mem_nhds ((show t ∈ c ⁻¹' _ ∩ paramDomain a from
          ⟨hsrc, ht⟩).elim fun h1 h2 => (hOeq.le ⟨h1, h2⟩).1))
      have hmem : ∀ s ∈ paramDomain a ∩ O,
          c s ∈ (chartAt (EuclideanHalfSpace 2) (x : S.carrier)).source := fun s hs =>
        (hOeq.ge ⟨hs.2, hs.1⟩).1
      have hg : ContDiffOn ℝ ∞ (fun s => extChartAt (𝓡∂ 2) (x : S.carrier) (c s))
          (paramDomain a ∩ O) :=
        contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := (x : S.carrier))).comp
          (hc.mono inter_subset_left) hmem)
      have hu : UniqueDiffOn ℝ (paramDomain a ∩ O) := (uniqueDiffOn_paramDomain a).inter hO
      have hd' := ((contDiffOn_infty_iff_derivWithin hu).1 hg).2
      have heq : ∀ s ∈ paramDomain a ∩ O,
          derivWithin (fun s => extChartAt (𝓡∂ 2) (x : S.carrier) (c s)) (paramDomain a ∩ O) s =
            D x (c s) (curveVelocityWithin S a c s) := by
        intro s hs
        have hm := (((mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
          (hmem s hs)).hasMFDerivAt).comp_hasMFDerivWithinAt s
            ((hc s hs.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
        have h : HasFDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (x : S.carrier) (c s))
            ((D x (c s)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) s))
            (paramDomain a) s := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hm
        exact ((h.hasDerivWithinAt).mono inter_subset_left).derivWithin (hu s hs)
      have hne : D x (c t) (curveVelocityWithin S a c t) ≠ 0 := fun h =>
        hv t ht ((isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (x := (x : S.carrier))
          (by simpa using hsrc)).injective (h.trans (map_zero _).symm))
      have hsmooth : ContDiffWithinAt ℝ ∞ (fun s => D x (c s) (curveVelocityWithin S a c s))
          (paramDomain a ∩ O) t :=
        (hd' t ⟨ht, (mem_of_mem_nhdsWithin ht hKO).2⟩).congr (fun s hs => (heq s hs).symm)
          (heq t (mem_of_mem_nhdsWithin ht hKO)).symm
      refine ContDiffWithinAt.mono_of_mem_nhdsWithin (ContDiffWithinAt.mul ?_ ?_) hKO
      · exact contMDiffWithinAt_iff_contDiffWithinAt.1
          ((ρ x).contMDiff.contMDiffAt.comp_contMDiffWithinAt t
            ((hc t ht).mono inter_subset_left))
      · have hA : ContDiffAt ℝ ∞ (lineInterpolation (W x) (f x))
            (D x (c t) (curveVelocityWithin S a c t)) :=
          contDiffAt_lineInterpolation _ _ hne (hsep x x.2)
        exact ContDiffAt.comp_contDiffWithinAt (g := lineInterpolation (W x) (f x)) t hA hsmooth
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [image_eq_zero_of_notMem_tsupport hs])
      filter_upwards [(hc.continuousOn t ht).eventually_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hs)] with s hs'
      simp [image_eq_zero_of_notMem_tsupport hs']
  · have hD : D ⟨y, hy⟩ y u = u := by
      show (differential (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) y) y) u = u
      have h := hasMFDerivAt_extChartAt (I := 𝓡∂ 2) (mem_chart_source (EuclideanHalfSpace 2) y)
      rw [differential, h.mfderiv, mfderiv_chartAt_eq_tangentCoordChange
        (mem_chart_source _ y)]
      exact tangentCoordChange_self (mem_extChartAt_source y)
    show ∑ x : P, _ = _
    rw [Finset.sum_eq_single ⟨y, hy⟩ (fun x _ hne => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · rw [(ρ _).eq_one, one_mul, hD, lineInterpolation_eq _ hu (hsep y hy) (h0 y hy u hu)]
    · rw [image_eq_zero_of_notMem_tsupport (f := ρ x) fun h => ?_, zero_mul]
      exact Set.disjoint_left.1 (hd x.2 hy fun e => hne (Subtype.ext e)) (hρ x h) (hU y).1

lemma ShiftBoxes.endCoord_smul (B : ShiftBoxes S) (p : S.marked) (u : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : r ≠ 0) : B.endCoord p (r • u) = B.endCoord p u := by
  simp [ShiftBoxes.endCoord, map_smul, mul_div_mul_left _ _ hr]

/-- The heights along the curves of a link read from a field. -/
def fieldHeight (G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ) (L : Link S) (i : Fin L.numCurves)
    (t : ℝ) : ℝ :=
  G (L.curve i t) (curveVelocityWithin S (L.isArc i) (L.curve i) t)

/-- A field of heights for a link: at a crossing the strand over is higher. -/
structure IsHeightField (L : Link S) (G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  line : IsLineField S G
  crossing : ∀ x, x ∉ S.marked → ∀ u w, L.IsOver x u w → G x w < G x u

/-- A field of heights for the slid link in positive order: above a marked point it decreases
along the line of the edge. -/
structure IsShiftField (B : ShiftBoxes S) (L : Link S)
    (G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop extends IsHeightField L G where
  marked : ∀ p : S.marked, ∀ u ∈ L.directions p, G p u = -B.endCoord p u

namespace IsHeightField

variable {L : Link S} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The heights read from a field with different values at the ends at one marked point are
valid. -/
theorem isLinkHeight (F : IsHeightField L G)
    (hne : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
      fieldHeight G L i (endParam a) ≠ fieldHeight G L j (endParam b)) :
    IsLinkHeight L (fieldHeight G L) where
  contDiffOn i := F.line.contDiffOn _ _ (L.isTransverse.contMDiffOn i) (L.isTransverse.2.2.1 i)
  periodic i hi t := by
    have h := L.toCurveDiagram.curveVelocityWithin_add_int hi t 1
    rw [Int.cast_one] at h
    simp only [fieldHeight, hi, L.isTransverse.periodic hi t, h]
  crossing i j s hs t ht he hne := by
    have hd : ∀ {k : Fin L.numCurves} {a : ℝ}, a ∈ innerDomain (L.isArc k) →
        L.IsStrandDirection k a (curveVelocityWithin S (L.isArc k) (L.curve k) a) := fun ha => by
      simpa using CurveDiagram.isStrandDirection_smul ha one_ne_zero
    have hm := L.isTransverse.notMem_marked hs
    rcases (L.height_ne i j s hs t ht he hne).lt_or_gt with h | h
    · have := F.crossing _ hm (curveVelocityWithin S (L.isArc j) (L.curve j) t) _
        ⟨j, t, innerDomain_subset _ ht, i, s, innerDomain_subset _ hs, he.symm, rfl, h, hd ht,
          hd hs⟩
      refine mul_pos_of_neg_of_neg ?_ (sub_neg.2 h)
      simp only [fieldHeight, ← he]
      linarith
    · have := F.crossing _ hm _ (curveVelocityWithin S (L.isArc j) (L.curve j) t)
        ⟨i, s, innerDomain_subset _ hs, j, t, innerDomain_subset _ ht, rfl, he.symm, h, hd hs,
          hd ht⟩
      refine mul_pos ?_ (sub_pos.2 h)
      simp only [fieldHeight, ← he]
      linarith
  end_ne := hne

end IsHeightField

namespace IsShiftField

variable {B : ShiftBoxes S} {L : Link S} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- A field serves every link with the same points and the same data at the crossings. -/
lemma congr (F : IsShiftField B L G) {L' : Link S} (h : L.image = L'.image)
    (h' : ∀ x, x ∉ S.marked → L.IsOver x = L'.IsOver x) : IsShiftField B L' G where
  line := F.line
  crossing x hx u w := h' x hx ▸ F.crossing x hx u w
  marked p u hu := F.marked p u <| by
    rwa [CurveDiagram.directions_eq_of_image_sdiff_eq isClosed_empty (D' := L'.toCurveDiagram)
      (by rw [h]) (notMem_empty _)]

lemma fieldHeight_end (F : IsShiftField B L G) {i : Fin L.numCurves} (hi : L.isArc i = true)
    (b : Bool) : fieldHeight G L i (endParam b) =
      -B.endCoord ⟨_, L.isTransverse.end_mem_marked hi b⟩ (endVelocity S (L.curve i) b) := by
  have hu := L.toCurveDiagram.endVelocity_mem_directions hi b one_pos
  rw [one_smul] at hu
  rw [← F.marked ⟨_, L.isTransverse.end_mem_marked hi b⟩ _ hu, endVelocity,
    F.line.smul _ _ _ (by cases b <;> norm_num), fieldHeight, hi]

/-- The heights read from a field in positive order are in positive order. -/
theorem isShiftHeight (F : IsShiftField B L G) : IsShiftHeight B L (fieldHeight G L) := by
  suffices ho : ∀ i (hi : L.isArc i = true) a j (hj : L.isArc j = true) b,
      L.curve i (endParam a) = L.curve j (endParam b) →
      B.endCoord ⟨_, L.isTransverse.end_mem_marked hi a⟩ (endVelocity S (L.curve i) a) <
        B.endCoord ⟨_, L.isTransverse.end_mem_marked hj b⟩ (endVelocity S (L.curve j) b) →
      fieldHeight G L j (endParam b) < fieldHeight G L i (endParam a) from
    ⟨F.toIsHeightField.isLinkHeight (B.end_ne_of_order ho), ho⟩
  intro i hi a j hj b he hlt
  rw [F.fieldHeight_end hi a, F.fieldHeight_end hj b]
  linarith

end IsShiftField

namespace CurveDiagram

variable (D : CurveDiagram S)

open Classical in
/-- The directions of the strands at a point, one for each strand, inwards at the ends. -/
def strandVectors (x : S.carrier) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.biUnion fun i => (D.finite_fibre i x).toFinset.image fun t =>
    (if D.isArc i = true ∧ t = 1 then (-1 : ℝ) else 1) •
      curveVelocityWithin S (D.isArc i) (D.curve i) t

lemma mem_strandVectors {x : S.carrier} {u : EuclideanSpace ℝ (Fin 2)}
    (h : u ∈ D.strandVectors x) :
    u ≠ 0 ∧ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, D.curve i t = x ∧ D.IsStrandDirection i t u ∧
      u = (if D.isArc i = true ∧ t = 1 then (-1 : ℝ) else 1) •
        curveVelocityWithin S (D.isArc i) (D.curve i) t := by
  classical
  simp only [strandVectors, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset,
    mem_ofPred_eq] at h
  obtain ⟨i, -, t, ⟨ht, hx⟩, rfl⟩ := h
  have hr : (if D.isArc i = true ∧ t = 1 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  refine ⟨smul_ne_zero hr (D.isTransverse.2.2.1 i t (D.Icc_subset_paramDomain i ht)),
    i, t, ht, hx, ⟨_, hr, fun hi => ⟨fun h0 => ?_, fun h1 => ?_⟩, rfl⟩, rfl⟩
  · simp [h0]
  · simp [h1, hi]

/-- Every direction at a point is a multiple of one of the vectors. -/
lemma exists_strandVector {x : S.carrier} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ D.directions x) : ∃ w ∈ D.strandVectors x, ∃ r : ℝ, r ≠ 0 ∧ u = r • w := by
  classical
  obtain ⟨i, t, ht, hx, r, hr, -, rfl⟩ := hu
  obtain ⟨t', ht', he, hv⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, D.curve i t' = x ∧
      curveVelocityWithin S (D.isArc i) (D.curve i) t' =
        curveVelocityWithin S (D.isArc i) (D.curve i) t := by
    rcases hi : D.isArc i with _ | _
    · obtain ⟨k, hk, -, hke⟩ := exists_unit_translate (D := D) i (t := t)
        (by simp [hi, innerDomain])
      exact ⟨_, hk, hke.trans hx, D.curveVelocityWithin_add_int hi t k⟩
    · rw [hi] at ht
      exact ⟨t, ht, hx, rfl⟩
  have hs : (if D.isArc i = true ∧ t' = 1 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  refine ⟨_, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _
    ((D.finite_fibre i x).mem_toFinset.2 ⟨ht', he⟩)⟩,
    r / (if D.isArc i = true ∧ t' = 1 then (-1 : ℝ) else 1), div_ne_zero hr hs, ?_⟩
  rw [hv, smul_smul, div_mul_cancel₀ _ hs]

/-- Different vectors at a point are not proportional. -/
lemma strandVectors_separated {x : S.carrier} (hb : x ∈ S.marked → x ∈ S.boundary)
    {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ D.strandVectors x) (hw : w ∈ D.strandVectors x) (hne : v ≠ w) :
    v 0 * w 1 - w 0 * v 1 ≠ 0 := by
  intro h0
  obtain ⟨hv0, i, s, hs, hsx, hsd, hve⟩ := D.mem_strandVectors hv
  obtain ⟨hw0, j, t, ht, htx, htd, hwe⟩ := D.mem_strandVectors hw
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hn
    refine hv0 ?_
    ext k
    fin_cases k
    · show v 0 = 0
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · show v 1 = 0
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, w = r • v := by
    refine ⟨(v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2), ?_⟩
    ext k
    fin_cases k
    · show w 0 = _ * v 0
      rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
      linear_combination -(v 1) * h0
    · show w 1 = _ * v 1
      rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
      linear_combination (v 0) * h0
  have hr0 : r ≠ 0 := fun h => hw0 (by rw [hr, h, zero_smul])
  have hwi : D.IsStrandDirection i s w := by
    rcases mem_innerDomain_or_eq_endParam (D.Icc_subset_paramDomain i hs) with hin | ⟨hi, a, rfl⟩
    · obtain ⟨ρ, hρ, -, hρe⟩ := hsd
      rw [hr, hρe, smul_smul]
      exact isStrandDirection_smul hin (mul_ne_zero hr0 hρ)
    · have hm : x ∈ S.marked := hsx ▸ D.isTransverse.end_mem_marked hi a
      obtain ⟨hj, b, rfl⟩ := (D.isTransverse.mem_marked_iff
        (D.Icc_subset_paramDomain j ht)).1 (htx ▸ hm)
      have e : ∀ {k : Fin D.numCurves} (hk : D.isArc k = true) (c : Bool),
          (if D.isArc k = true ∧ endParam c = 1 then (-1 : ℝ) else 1) •
            curveVelocityWithin S (D.isArc k) (D.curve k) (endParam c) =
          endVelocity S (D.curve k) c := by
        intro k hk c
        cases c <;> simp [endVelocity, endParam, hk]
      rw [e hi a] at hve
      rw [e hj b] at hwe
      have h1 := endVelocity_zero_pos hi a (hsx.symm ▸ hb hm)
      have h2 := endVelocity_zero_pos hj b (htx.symm ▸ hb hm)
      rw [← hve] at h1
      rw [← hwe, hr, PiLp.smul_apply, smul_eq_mul] at h2
      obtain ⟨ρ, hρ, hρi, hρe⟩ := hsd
      have hrp : 0 < r := pos_of_mul_pos_left h2 h1.le
      exact ⟨r * ρ, mul_ne_zero hr0 hρ, fun hi' => ⟨fun h => mul_pos hrp ((hρi hi').1 h),
        fun h => mul_neg_of_pos_of_neg hrp ((hρi hi').2 h)⟩, by rw [hr, hρe, smul_smul]⟩
  obtain ⟨rfl, ⟨k, rfl⟩, harc⟩ := hwi.unique htd (D.Icc_subset_paramDomain i hs)
    (D.Icc_subset_paramDomain j ht) (hsx.trans htx.symm)
  refine hne ?_
  rw [hve, hwe]
  rcases hi : D.isArc i with _ | _
  · simp [D.curveVelocityWithin_add_int hi s k]
  · rw [harc hi]

end CurveDiagram

/-- Every link has a field of heights with given values at its ends. -/
theorem exists_heightField (hS : S.BoundaryMarked) (L : Link S)
    (e : Fin L.numCurves → Bool → ℝ) :
    ∃ G, IsHeightField L G ∧
      ∀ i, L.isArc i = true → ∀ b, fieldHeight G L i (endParam b) = e i b := by
  classical
  let D := L.toCurveDiagram
  have hfin : (D.crossingPoints ∪ S.marked).Finite :=
    D.finite_crossingPoints.union S.marked.finite_toSet
  let f : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ := fun x u =>
    if x ∈ S.marked then Classical.epsilon fun y => ∃ k b, L.isArc k = true ∧
      L.curve k (endParam b) = x ∧ (∃ r : ℝ, r ≠ 0 ∧ u = r • endVelocity S (L.curve k) b) ∧
      e k b = y
    else Classical.epsilon fun y => ∃ k, ∃ a ∈ paramDomain (L.isArc k),
      L.curve k a = x ∧ L.IsStrandDirection k a u ∧ L.height k a = y
  obtain ⟨G, hG, hGP⟩ := exists_lineField hfin.toFinset D.strandVectors f
    (fun x _ u hu => (D.mem_strandVectors hu).1)
    fun x _ v hv w hw hne => D.strandVectors_separated (fun h => hS h) hv hw hne
  refine ⟨G, ⟨hG, fun x hx u w hov => ?_⟩, fun i hi b => ?_⟩
  rotate_left
  · set x := L.curve i (endParam b) with hxd
    have hm : x ∈ S.marked := L.isTransverse.end_mem_marked hi b
    have hu : endVelocity S (L.curve i) b ∈ D.directions x := by
      have := D.endVelocity_mem_directions hi b one_pos
      rwa [one_smul] at this
    obtain ⟨z, hz, r, hr, hre⟩ := D.exists_strandVector hu
    have h1 : fieldHeight G L i (endParam b) = f x z := by
      rw [← hGP x (hfin.mem_toFinset.2 (.inr hm)) z hz, ← hG.smul x z r hr, ← hre, endVelocity,
        hG.smul _ _ _ (by cases b <;> norm_num), fieldHeight, hi]
    have hex : ∃ y, ∃ k c, L.isArc k = true ∧ L.curve k (endParam c) = x ∧
        (∃ r : ℝ, r ≠ 0 ∧ z = r • endVelocity S (L.curve k) c) ∧ e k c = y :=
      ⟨_, i, b, hi, rfl, ⟨r⁻¹, inv_ne_zero hr, by rw [hre, inv_smul_smul₀ hr]⟩, rfl⟩
    simp only [f, if_pos hm] at h1
    obtain ⟨k, c, hk, hkx, ⟨ρ, hρ, hρe⟩, hkc⟩ := Classical.epsilon_spec hex
    suffices hik : i = k ∧ b = c by
      rw [h1, ← hkc, hik.1, hik.2]
    by_contra hne
    have hrel : endVelocity S (L.curve i) b = (r * ρ) • endVelocity S (L.curve k) c := by
      rw [hre, hρe, smul_smul]
    have p1 := endVelocity_zero_pos (D := D) hi (b := b) (hS hm)
    have p2 := endVelocity_zero_pos (D := D) hk (b := c) (hkx.symm ▸ hS hm)
    rw [hrel, PiLp.smul_apply, smul_eq_mul] at p1
    exact L.isTransverse.2.2.2.2.2.2.2 i k hi hk b c hkx.symm hne (r * ρ)
      (pos_of_mul_pos_left p1 p2.le) hrel
  · obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ := hov
    have hs' := CurveDiagram.mem_innerDomain_of_notMem_marked hs (hi.symm ▸ hx)
    have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht (hj.symm ▸ hx)
    have hxP : x ∈ hfin.toFinset := by
      refine hfin.mem_toFinset.2 (.inl ⟨i, j, s, hs', t, ht', hi, hj, ?_⟩)
      rintro ⟨rfl, k, rfl⟩
      refine hlt.ne ?_
      cases hai : L.isArc i
      · simpa using (L.periodic_height i hai).int_mul k s
      · rw [hai] at hs' ht'
        have h1 : (k : ℝ) < 1 := by linarith [ht'.2, hs'.1]
        have h2 : (-1 : ℝ) < k := by linarith [ht'.1, hs'.2]
        obtain rfl : k = 0 := by
          have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          omega
        simp
    have key : ∀ {k : Fin L.numCurves} {a : ℝ} {v : EuclideanSpace ℝ (Fin 2)},
        a ∈ innerDomain (L.isArc k) → L.curve k a = x → L.IsStrandDirection k a v →
        G x v = L.height k a := by
      intro k a v ha hax hv
      obtain ⟨z, hz, r, hr, rfl⟩ :=
        D.exists_strandVector ⟨k, a, innerDomain_subset _ ha, hax, hv⟩
      rw [hG.smul _ _ _ hr, hGP x hxP z hz]
      simp only [f, if_neg hx]
      obtain ⟨ρ, hρ, -, hρe⟩ := hv
      have hz' : L.IsStrandDirection k a z := by
        have e : z = (r⁻¹ * ρ) • curveVelocityWithin S (L.isArc k) (L.curve k) a := by
          rw [mul_smul, ← hρe, inv_smul_smul₀ hr]
        rw [e]
        exact CurveDiagram.isStrandDirection_smul ha (mul_ne_zero (inv_ne_zero hr) hρ)
      obtain ⟨k', a', ha', hax', hz'', he⟩ := Classical.epsilon_spec
        (p := fun y => ∃ k, ∃ a ∈ paramDomain (L.isArc k),
          L.curve k a = x ∧ L.IsStrandDirection k a z ∧ L.height k a = y)
        ⟨_, k, a, innerDomain_subset _ ha, hax, hz', rfl⟩
      rw [← he]
      exact Link.height_eq hz'' hz' ha' (innerDomain_subset _ ha) (hax'.trans hax.symm)
    rw [key hs' hi hu, key ht' hj hw]
    exact hlt

/-- Every link has a field of heights in positive order for its slide. -/
theorem exists_shiftField (B : ShiftBoxes S) (L : Link S) : ∃ G, IsShiftField B L G := by
  classical
  let e : Fin L.numCurves → Bool → ℝ := fun i b =>
    if hi : L.isArc i = true then
      -B.endCoord ⟨_, L.isTransverse.end_mem_marked hi b⟩ (endVelocity S (L.curve i) b)
    else 0
  obtain ⟨G, hG, he⟩ := exists_heightField (fun _ h => B.mem_boundary h) L e
  refine ⟨G, hG, fun p u hu => ?_⟩
  obtain ⟨i, t, ht, hx, ρ, hρ, -, rfl⟩ := hu
  obtain ⟨hi, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 (hx.symm ▸ p.2)
  obtain rfl : (⟨_, L.isTransverse.end_mem_marked hi b⟩ : S.marked) = p := Subtype.ext hx
  have h := he i hi b
  simp only [e, dif_pos hi, endVelocity, fieldHeight, hi,
    B.endCoord_smul _ _ (show (bif b then (-1 : ℝ) else 1) ≠ 0 by cases b <;> norm_num)] at h
  rw [hG.line.smul _ _ _ hρ, B.endCoord_smul _ _ hρ, hi]
  exact h

end Canon.MarkedSurface
