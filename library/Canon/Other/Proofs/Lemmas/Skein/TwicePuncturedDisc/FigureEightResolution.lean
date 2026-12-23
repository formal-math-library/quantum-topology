import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Deformation
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving the figure eight of the twice-punctured disc

The closed crossing of space, squeezed into the disc so that each lobe surrounds a puncture, is
isotopic to the figure eight. Its smoothings are isotopic to the two inner loops at different
heights and to the outer loop, so `γ = A x₁ x₂ + A⁻¹ y` in the skein algebra of the disc. With the
other branch raised the same picture, in the chart turned by a right angle, gives
`γ̄ = A⁻¹ x₁ x₂ + A y`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module

namespace Canon.Skein.TwicePuncturedDisc

open Closure Skein.Torus

/-- The squeezed crossing as a link in the disc. -/
def kinkLink := discLink (1 / 8) (by norm_num) (isDiscLink_kinkCurve unitInterval.zero_mem)

/-- The squeezed smoothing with two circles. -/
def twoLink := discLink (1 / 8) (by norm_num) (isDiscLink_twoCurve unitInterval.zero_mem)

/-- The squeezed smoothing with one circle. -/
def oneLink := discLink (1 / 8) (by norm_num) (isDiscLink_oneCurve unitInterval.zero_mem)

/-- The squeezed crossing with the other branch raised. -/
def switchedLink := discLink (1 / 8) (by norm_num) (isDiscLink_switchedKink unitInterval.zero_mem)

/-- The exchange of the two horizontal axes of space, in the coordinates `pt`. -/
def transpose (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt (-(p 0 - p 1)) (p 0 + p 1) (p 2)

lemma transpose_pt (u w z : ℝ) : transpose (pt u w z) = pt (-u) w z := by
  simp only [transpose, pt_zero, pt_one, pt_two]
  congr 1 <;> ring

lemma transpose_involutive : Function.Involutive transpose := fun p => by
  rw [exists_pt p, transpose_pt, transpose_pt, neg_neg]

lemma mem_transpose_image {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ transpose '' S ↔ transpose p ∈ S :=
  ⟨fun ⟨q, hq, e⟩ => by rwa [← e, transpose_involutive], fun h => ⟨_, h, transpose_involutive p⟩⟩

lemma transpose_mem_modelBox {p : EuclideanSpace ℝ (Fin 3)} :
    transpose p ∈ modelBox ↔ p ∈ modelBox := by
  rw [exists_pt p, transpose_pt, pt_mem_modelBox, pt_mem_modelBox, sub_neg_eq_add,
    add_comm (p 0 + p 1), neg_add_eq_sub]
  exact and_left_comm

lemma transpose_image_outer : transpose '' outer = outer := by
  ext p
  rw [mem_transpose_image, exists_pt p, transpose_pt, pt_mem_outer, pt_mem_outer, neg_sq,
    ← transpose_pt, transpose_mem_modelBox]

lemma transpose_image_crossingModel : transpose '' crossingModel =
    quarterTurn '' crossingModel := by
  ext p
  obtain ⟨q, rfl, h0, h1, h2⟩ := exists_quarterTurn_eq p
  rw [quarterTurn.injective.mem_set_image, mem_transpose_image]
  have e0 : transpose (quarterTurn q) 0 = q 0 := by
    simp only [transpose, pt_zero, h0, h1]; ring
  have e1 : transpose (quarterTurn q) 1 = -q 1 := by
    simp only [transpose, pt_one, h0, h1]; ring
  have e2 : transpose (quarterTurn q) 2 = q 2 := by simp only [transpose, pt_two, h2]
  simp only [crossingModel, mem_union, mem_ofPred_eq, e0, e1, e2, neg_eq_zero]

lemma height_zero : Window.height 0 = 1 / 2 := by norm_num [Window.height]

lemma support_kinkLink : kinkLink.support = squeezePoint '' kink.image := by
  rw [kinkLink, support_discLink]
  ext x
  simp only [mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨-, t, rfl⟩
    refine ⟨_, mem_kink_image.2 ⟨t, rfl, rfl, rfl⟩, ?_⟩
    rw [squeezePoint_pt]
    simp [kinkCurve, kinkHeight, wcoord]
    congr 2; ring
  · rintro ⟨p, hp, rfl⟩
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_kink_image.1 hp
    refine ⟨0, t, ?_⟩
    rw [squeezePoint_pt, ← hu, ← hw, ← hz]
    simp [kinkCurve, kinkHeight, wcoord]
    congr 2; ring

lemma support_switchedLink :
    switchedLink.support = squeezePoint '' (transpose '' kink.image) := by
  rw [switchedLink, support_discLink, image_image]
  ext x
  simp only [mem_iUnion, mem_range, mem_image]
  have h : ∀ s, squeezePoint (transpose (pt (ucoord s) (wcoord s) (zcoord s))) =
      discPoint (1 / 8) (kinkCurve 0 (s + 1 / 2)) (kinkHeight 0 (s + 1 / 2 + 1 / 2)) := fun s => by
    rw [transpose_pt, squeezePoint_pt, kinkCurve_add_half, add_assoc, add_halves]
    simp [kinkCurve, kinkHeight, wcoord, zcoord, squeezeX_neg, sn_add_one, cn_add_one]
    congr 2; ring
  constructor
  · rintro ⟨-, t, rfl⟩
    refine ⟨_, mem_kink_image.2 ⟨t - 1 / 2, rfl, rfl, rfl⟩, ?_⟩
    rw [h, sub_add_cancel]
  · rintro ⟨p, hp, rfl⟩
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_kink_image.1 hp
    exact ⟨0, t + 1 / 2, by rw [← hu, ← hw, ← hz, h]⟩

lemma support_oneLink : oneLink.support = squeezePoint '' oneCircle.image := by
  rw [oneLink, support_discLink]
  ext x
  simp only [mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨-, t, rfl⟩
    refine ⟨_, mem_oneCircle_image.2 ⟨t, rfl, rfl, rfl⟩, ?_⟩
    rw [squeezePoint_pt, height_zero]
    simp [oneCurve]
    congr 2; ring
  · rintro ⟨p, hp, rfl⟩
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_oneCircle_image.1 hp
    refine ⟨0, t, ?_⟩
    rw [squeezePoint_pt, ← hu, ← hw, ← hz, height_zero]
    simp [oneCurve]
    congr 2; ring

lemma support_twoLink : twoLink.support = squeezePoint '' twoCircles.image := by
  rw [twoLink, support_discLink]
  ext x
  simp only [mem_iUnion, mem_range, mem_image, Fin.exists_fin_two]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨_, mem_twoCircles_image.2 ⟨t, abs_of_nonneg (sqrt_nonneg _), rfl, rfl⟩, ?_⟩
      rw [squeezePoint_pt, height_zero]
      simp [twoCurve, twoHeight]
      congr 2; ring
    · refine ⟨pt (-√(twoSq t)) _ _, mem_twoCircles_image.2
        ⟨t, by rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)], rfl, rfl⟩, ?_⟩
      rw [squeezePoint_pt, height_zero, squeezeX_neg]
      simp [twoCurve, twoHeight]
      congr 2; ring
  · rintro ⟨p, hp, rfl⟩
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_twoCircles_image.1 hp
    rw [squeezePoint_pt, ← hw, ← hz, height_zero]
    rcases abs_choice (p 0 - p 1) with h | h
    · refine .inl ⟨t, ?_⟩
      rw [h] at hu
      simp [twoCurve, twoHeight, ← hu]
      congr 2; ring
    · refine .inr ⟨t, ?_⟩
      rw [h] at hu
      simp [twoCurve, twoHeight, ← hu]
      congr 2
      · rw [← squeezeX_neg]; congr 1; ring
      · ring

lemma proj_squeezePoint_injOn {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : (squeezeX (p 0 - p 1), (p 0 + p 1) / 10) ∈ twicePuncturedDisc) (hp' : |p 2| < 3)
    (hq : (squeezeX (q 0 - q 1), (q 0 + q 1) / 10) ∈ twicePuncturedDisc) (hq' : |q 2| < 3)
    (h : (squeezePoint p).proj = (squeezePoint q).proj) : p = q := by
  obtain ⟨hv, hz⟩ := (proj_discPoint_eq_iff hp hq (Window.height_mem hp')
    (Window.height_mem hq')).1 h
  rw [Prod.mk.injEq] at hv
  have e1 := squeezeX_strictMono.injective hv.1
  simp only [Window.height] at hz
  rw [exists_pt p, exists_pt q, pt_eq_iff]
  exact ⟨e1, by linarith [hv.2], by linarith⟩

lemma disjoint_outer_crossChart :
    Disjoint (Bundle.TotalSpace.proj '' (squeezePoint '' outer)) (crossChart '' modelBox) := by
  refine Set.disjoint_left.2 ?_
  rintro - ⟨-, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, he⟩
  have hpk : p ∈ kink.image ∧ p ∉ modelBox := by rwa [← mem_sdiff, kink_image_diff_modelBox]
  obtain ⟨t, hu, hw, hz⟩ := mem_kink_image.1 (exists_pt p ▸ hpk.1)
  have hm : (squeezeX (p 0 - p 1), (p 0 + p 1) / 10) ∈ twicePuncturedDisc := by
    convert (isDiscLink_kinkCurve unitInterval.zero_mem).mem 0 t using 1
    rw [← hu, ← hw]
    simp [kinkCurve, wcoord]; ring
  have hqm : (squeezeX (q 0 - q 1), (q 0 + q 1) / 10) ∈ twicePuncturedDisc := by
    have := crossWindow_mem (x := q 0) (y := q 1) (by linarith [hq 0]) (by linarith [hq 1])
    rw [crossWindow_angles] at this
    convert this using 2
    rw [squeezeX, squash_eq_self]
    have := abs_lt.1 (hq 0); have := abs_lt.1 (hq 1)
    rw [abs_le]; constructor <;> linarith
  have he' : (squeezePoint q).proj = (squeezePoint p).proj := by
    rw [← tangentMap_crossChart hq]; exact he
  have := proj_squeezePoint_injOn hqm (by linarith [hq 2]) hm
    (by rw [← hz]; linarith [abs_zcoord_lt t]) he'
  exact hpk.2 (this ▸ hq)

/-- A link made of the squeezed outer part and a model in the cube agrees with that model. -/
lemma agreesWith_crossChart {L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    {S T : Set (EuclideanSpace ℝ (Fin 3))} (hL : L.support = squeezePoint '' T)
    (hout : T \ modelBox = outer) (hin : T ∩ modelBox = S ∩ modelBox) :
    AgreesWith crossChart (squeezePoint '' outer) S L := by
  refine ⟨disjoint_outer_crossChart, ?_⟩
  rw [hL, localPiece, ← inter_union_sdiff T modelBox, image_union, hout, union_comm, hin]
  exact congrArg _ (image_congr fun p hp => (tangentMap_crossChart hp.2).symm)

lemma agreesWith_twoLink :
    AgreesWith crossChart (squeezePoint '' outer) smoothingModelA twoLink :=
  agreesWith_crossChart support_twoLink twoCircles_image_diff_modelBox
    twoCircles_image_inter_modelBox

lemma agreesWith_oneLink :
    AgreesWith crossChart (squeezePoint '' outer) smoothingModelB oneLink :=
  agreesWith_crossChart support_oneLink oneCircle_image_diff_modelBox
    oneCircle_image_inter_modelBox

theorem isKauffmanTriple_kinkLink :
    IsKauffmanTriple (thickeningOrientation orientation) kinkLink twoLink oneLink :=
  ⟨crossChart, _, isPositiveEmbedding_crossChart,
    agreesWith_crossChart support_kinkLink kink_image_diff_modelBox kink_image_inter_modelBox,
    agreesWith_twoLink, agreesWith_oneLink⟩

theorem isKauffmanTriple_switchedLink :
    IsKauffmanTriple (thickeningOrientation orientation) switchedLink oneLink twoLink := by
  have hbox : transpose '' modelBox = modelBox := Set.ext fun p => by
    rw [mem_transpose_image, transpose_mem_modelBox]
  have hinj := transpose_involutive.injective
  have h : AgreesWith crossChart (squeezePoint '' outer) (quarterTurn '' crossingModel)
      switchedLink := by
    refine agreesWith_crossChart support_switchedLink ?_ ?_
    · rw [← hbox, ← image_sdiff hinj, kink_image_diff_modelBox, transpose_image_outer]
    · rw [← transpose_image_crossingModel, ← hbox, ← image_inter hinj, ← image_inter hinj]
      exact congrArg _ kink_image_inter_modelBox
  exact ⟨crossChart ∘ quarterTurn, _, isPositiveEmbedding_crossChart.comp_quarterTurn,
    h.comp_quarterTurn contMDiff_crossChart,
    AgreesWith.comp_quarterTurn contMDiff_crossChart
      (quarterTurn_image_smoothingModelA.symm ▸ agreesWith_oneLink),
    AgreesWith.comp_quarterTurn contMDiff_crossChart
      (quarterTurn_image_smoothingModelB.symm ▸ agreesWith_twoLink)⟩

lemma flatBand_eq (c : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) (t : ℝ) :
    c.flatBand t = discPoint 1 (c t : twicePuncturedDisc).1 (1 / 2) := by
  show (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc 𝓘(ℝ) openUnitInterval).symm
    (⟨c t, 0⟩, ⟨middleHeight, (1 : ℝ)⟩) = _
  rw [show middleHeight = toHeight (1 / 2) from
    Subtype.ext (coe_toHeight (by norm_num : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1)).symm,
    discPoint, toDisc_coe]

lemma isIsotopic_oneLink : oneLink.IsIsotopic loopOuter.flatLift := by
  refine .trans _ (discLink 1 one_ne_zero (isDiscLink_oneCurve unitInterval.one_mem)) _ ?_
    (FramedLink.isIsotopic_of_support_eq ?_)
  · refine isIsotopic_discLink (fun u => (1 - u) / 8 + u) (fun _ p => oneCurve p.1 p.2)
      (fun _ _ => 1 / 2) (by fun_prop) (fun _ => contDiff_oneCurve) (fun _ => contDiff_const)
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => isDiscLink_oneCurve hu)
      ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩
  · rw [support_discLink]
    ext x
    simp only [FramedLink.support, SimpleClosedCurve.flatLift, flatBand_eq, mem_iUnion, mem_range]
    have h : ∀ t, oneCurve 1 t = (loopOuter (-t + 1 / 4) : twicePuncturedDisc).1 := fun t => by
      show _ = circlePoint 0 (7 / 2) (-t + 1 / 4)
      have e1 := cn_quarter_sub t
      have e2 := sn_quarter_sub t
      simp only [sn, cn] at e1 e2
      simp only [oneCurve, circlePoint, sn, cn, e1, e2]
      ext <;> simp; ring
    constructor
    · rintro ⟨-, t, rfl⟩
      exact ⟨⟨0, Nat.one_pos⟩, -t + 1 / 4, by rw [h]⟩
    · rintro ⟨-, t, rfl⟩
      exact ⟨0, -t + 1 / 4, by rw [h, show -(-t + 1 / 4) + 1 / 4 = t by ring]⟩

lemma isIsotopic_twoLink : twoLink.IsIsotopic (loopLeft.flatLift.stack loopRight.flatLift) := by
  refine .trans _ (discLink (1 / 2) (by norm_num) (isDiscLink_twoCurve unitInterval.one_mem)) _ ?_
    (FramedLink.isIsotopic_of_support_eq ?_)
  · refine isIsotopic_discLink (fun u => (1 - u) / 8 + u / 2) (fun i p => twoCurve i p.1 p.2)
      (fun i p => twoHeight i p.1) (by fun_prop) contDiff_twoCurve
      (fun i => ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const))
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => isDiscLink_twoCurve hu)
      ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩
  · rw [support_discLink, FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map]
    have hh : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
    have e : ∀ (J : Subinterval) (c : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) (t : ℝ),
        tangentMap discModel discModel (J.vmap twicePuncturedDisc) (c.flatBand t) =
          discPoint (J.hi - J.lo) (c t : twicePuncturedDisc).1
            (J.lo + (J.hi - J.lo) * (1 / 2)) := fun J c t => by
      rw [flatBand_eq, tangentMap_vmap_discPoint J _ _ hh, mul_one]
    have hL : ∀ t, twoCurve 1 1 t = (loopLeft t : twicePuncturedDisc).1 := fun t => by
      show _ = circlePoint (-2) 1 t
      simp [twoCurve, circlePoint, sn, cn]; ring
    have hR : ∀ t, twoCurve 0 1 t = (loopRight (-t + 1 / 2) : twicePuncturedDisc).1 := fun t => by
      show _ = circlePoint 2 1 (-t + 1 / 2)
      simp only [twoCurve, circlePoint, sn, cn,
        show 2 * π * (-t + 1 / 2) = π - 2 * π * t by ring, cos_pi_sub, sin_pi_sub]
      ext <;> simp; ring
    ext x
    simp only [FramedLink.support, SimpleClosedCurve.flatLift, raise_eq_vmap, lower_eq_vmap,
      mem_iUnion, mem_union, mem_image, mem_range, Fin.exists_fin_two]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine .inr ⟨_, ⟨⟨0, Nat.one_pos⟩, -t + 1 / 2, rfl⟩, ?_⟩
        rw [e, ← hR]
        simp [twoHeight, lowerHalf]; norm_num
      · refine .inl ⟨_, ⟨⟨0, Nat.one_pos⟩, t, rfl⟩, ?_⟩
        rw [e, ← hL]
        simp [twoHeight, upperHalf]; norm_num
    · rintro (⟨_, ⟨-, t, rfl⟩, rfl⟩ | ⟨_, ⟨-, t, rfl⟩, rfl⟩)
      · refine .inr ⟨t, ?_⟩
        rw [e, ← hL]
        simp [twoHeight, upperHalf]; norm_num
      · refine .inl ⟨-t + 1 / 2, ?_⟩
        rw [e, show t = -(-t + 1 / 2) + 1 / 2 by ring, ← hR]
        simp [twoHeight, lowerHalf]; norm_num

lemma mfderiv_eightBand_vertical (c : ℝ) (hc : |c| ≤ 1 / 4) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) discModel (eightBand c hc) (t, 0) ((0, 1) : ℝ × ℝ) =
      ((0, 1) : (ℝ × ℝ) × ℝ) := by
  have hB := contMDiff_eightBand c hc
  have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (eightBand c hc p).1 :=
    contMDiff_fst.comp hB
  have h₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p => (eightBand c hc p).2 :=
    contMDiff_snd.comp hB
  show mfderiv 𝓘(ℝ, ℝ × ℝ) discModel
    (fun p => ((eightBand c hc p).1, (eightBand c hc p).2)) (t, 0) ((0, 1) : ℝ × ℝ) = _
  rw [mfderiv_prodMk (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))]
  refine Prod.ext ?_ ?_
  · have := mfderiv_comp (t, (0 : ℝ))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (h₁.mdifferentiableAt (by simp)) (g := (Subtype.val : twicePuncturedDisc → ℝ × ℝ))
    rw [mfderiv_eq_fderiv, mfderiv_opens_val] at this
    refine (DFunLike.congr_fun this ((0, 1) : ℝ × ℝ)).symm.trans ?_
    show fderiv ℝ (fun p : ℝ × ℝ => eightPoint p.1) (t, 0) (0, 1) = 0
    have hd : HasFDerivAt (fun p : ℝ × ℝ => eightPoint p.1) _ (t, 0) :=
      (hasDerivAt_eightPoint t).hasFDerivAt.comp (f := fun p : ℝ × ℝ => p.1) (t, (0 : ℝ))
        hasFDerivAt_fst
    rw [hd.fderiv]
    simp
  · have := mfderiv_comp (t, (0 : ℝ))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (h₂.mdifferentiableAt (by simp)) (g := (Subtype.val : openUnitInterval → ℝ))
    rw [mfderiv_eq_fderiv, mfderiv_opens_val] at this
    refine (DFunLike.congr_fun this ((0, 1) : ℝ × ℝ)).symm.trans ?_
    show fderiv ℝ (eightHeight c) (t, 0) (0, 1) = 1
    have hu := (hasDerivAt_id (0 : ℝ)).const_mul 8
    rw [mul_one] at hu
    have hk : HasFDerivAt (fun p : ℝ × ℝ => sin (8 * p.2) / 8) _ (t, 0) :=
      ((hu.sin.div_const 8).hasFDerivAt).comp (f := fun p : ℝ × ℝ => p.2) (t, 0) hasFDerivAt_snd
    have ht := (hasDerivAt_id t).const_mul (2 * π)
    have hh : HasFDerivAt (fun p : ℝ × ℝ => 1 / 2 + c * cos (2 * π * p.1)) _ (t, 0) :=
      (((ht.cos.const_mul c).const_add (1 / 2)).hasFDerivAt).comp
        (f := fun p : ℝ × ℝ => p.1) (t, 0) hasFDerivAt_fst
    have hd : HasFDerivAt (eightHeight c) _ (t, 0) := hh.add hk
    rw [hd.fderiv]
    simp

lemma isIsotopic_kinkLink : kinkLink.IsIsotopic figureEight := by
  refine .trans _ (discLink 1 one_ne_zero (isDiscLink_kinkCurve unitInterval.one_mem)) _ ?_
    (FramedLink.isIsotopic_of_support_eq ?_)
  · refine isIsotopic_discLink (fun u => (1 - u) / 8 + u) (fun _ p => kinkCurve p.1 p.2)
      (fun _ p => kinkHeight p.1 p.2) (by fun_prop) (fun _ => contDiff_kinkCurve)
      (fun _ => contDiff_kinkHeight) (fun u hu => by nlinarith [hu.1, hu.2])
      (fun u hu => isDiscLink_kinkCurve hu)
      ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩
  · have h : ∀ t, discPoint 1 (kinkCurve 1 t) (kinkHeight 1 t) =
        bandLongitude discModel (eightBand (1 / 4) (by norm_num)) 0 t := fun t => by
      refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_)
        (heq_of_eq (mfderiv_eightBand_vertical _ _ t).symm)
      · refine Subtype.ext ((coe_toDisc
          ((isDiscLink_kinkCurve unitInterval.one_mem).mem 0 t)).trans ?_)
        show kinkCurve 1 t = eightPoint t
        simp [kinkCurve, eightPoint, sn, cn, sin_two_mul]
        ring
      · refine Subtype.ext ((coe_toHeight
          ((isDiscLink_kinkCurve unitInterval.one_mem).height_mem 0 t)).trans ?_)
        show kinkHeight 1 t = eightHeight (1 / 4) (t, 0)
        simp [kinkHeight, eightHeight, cn]
    rw [support_discLink]
    ext x
    simp only [FramedLink.support, figureEight, eightKnot, IsSmoothBand.longitudes, mem_iUnion,
      mem_range, h]

lemma isIsotopic_switchedLink : switchedLink.IsIsotopic figureEightBar := by
  refine .trans _ (discLink 1 one_ne_zero (isDiscLink_switchedKink unitInterval.one_mem)) _ ?_
    (FramedLink.isIsotopic_of_support_eq ?_)
  · exact isIsotopic_discLink (fun u => (1 - u) / 8 + u) (fun _ p => kinkCurve p.1 p.2)
      (fun _ p => kinkHeight p.1 (p.2 + 1 / 2)) (by fun_prop) (fun _ => contDiff_kinkCurve)
      (fun _ => contDiff_kinkHeight.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + 1 / 2)) (by fun_prop))
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => isDiscLink_switchedKink hu)
      ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨by norm_num, fun _ _ => ⟨rfl, rfl⟩⟩
  · have h : ∀ t, discPoint 1 (kinkCurve 1 t) (kinkHeight 1 (t + 1 / 2)) =
        bandLongitude discModel (eightBand (-1 / 4) (by norm_num)) 0 t := fun t => by
      refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_)
        (heq_of_eq (mfderiv_eightBand_vertical _ _ t).symm)
      · refine Subtype.ext ((coe_toDisc
          ((isDiscLink_kinkCurve unitInterval.one_mem).mem 0 t)).trans ?_)
        show kinkCurve 1 t = eightPoint t
        simp [kinkCurve, eightPoint, sn, cn, sin_two_mul]
        ring
      · refine Subtype.ext ((coe_toHeight
          ((isDiscLink_kinkCurve unitInterval.one_mem).height_mem 0 _)).trans ?_)
        show kinkHeight 1 (t + 1 / 2) = eightHeight (-1 / 4) (t, 0)
        simp only [kinkHeight, eightHeight, cn,
          show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, cos_add_pi]
        simp
        ring
    rw [support_discLink]
    ext x
    simp only [FramedLink.support, figureEightBar, eightKnot, IsSmoothBand.longitudes, mem_iUnion,
      mem_range, h]

/-- With the other branch raised the two smoothings change places. -/
theorem mk_figureEightBar (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.mk orientation R A figureEightBar =
      (↑A⁻¹ : R) • (SkeinAlgebra.mk orientation R A loopLeft.flatLift *
          SkeinAlgebra.mk orientation R A loopRight.flatLift) +
        (A : R) • SkeinAlgebra.mk orientation R A loopOuter.flatLift := by
  rw [SkeinAlgebra.mk_mul_mk, ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_switchedLink,
    ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_twoLink,
    ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_oneLink, add_comm]
  exact SkeinModule.mk_kauffmanTriple isKauffmanTriple_switchedLink

/-- The figure eight resolves into the two inner loops and the outer loop. -/
theorem mk_figureEight (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.mk orientation R A figureEight =
      (A : R) • (SkeinAlgebra.mk orientation R A loopLeft.flatLift *
          SkeinAlgebra.mk orientation R A loopRight.flatLift) +
        (↑A⁻¹ : R) • SkeinAlgebra.mk orientation R A loopOuter.flatLift := by
  rw [SkeinAlgebra.mk_mul_mk, ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_kinkLink,
    ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_twoLink,
    ← SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ isIsotopic_oneLink]
  exact SkeinModule.mk_kauffmanTriple isKauffmanTriple_kinkLink

end Canon.Skein.TwicePuncturedDisc

end
