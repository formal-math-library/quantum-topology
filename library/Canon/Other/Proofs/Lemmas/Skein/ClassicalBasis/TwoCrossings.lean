import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscBetween
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneModel
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueReductions

/-!
# Two crossings of two graphs

Of the four states of two crossings of two graphs three are isotopic to the pair of turned strands,
one of them with a loop round an empty disc, so that these cancel and the value is that of the
parallel graphs.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The function whose graph and negative graph cross twice in the models. -/
def hump (x : ℝ) : ℝ := 1 - roundedAbs x

lemma hump_near_left {t : ℝ} (h : |t| < 1 / 4) : hump (-1 + 1 * t) = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [hump, roundedAbs_of_half_le_abs (by rw [abs_of_neg (by linarith)]; linarith),
    abs_of_neg (by linarith)]
  ring

lemma hump_near_right {t : ℝ} (h : |t| < 1 / 4) : hump (1 + -1 * t) = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [hump, roundedAbs_of_half_le (by linarith)]
  ring

lemma quarter_le_abs_hump {x : ℝ} (h : ¬|x - -1| < 1 / 4) (h' : ¬|x - 1| < 1 / 4) :
    1 / 4 ≤ |hump x| := by
  rcases le_or_gt |x| (3 / 4) with hx | hx
  · exact le_trans (by rw [hump]; linarith [roundedAbs_le_abs x]) (le_abs_self _)
  · have hx' : 5 / 4 ≤ |x| := by
      rcases le_or_gt 0 x with hs | hs
      · rw [abs_of_nonneg hs] at hx ⊢
        rcases abs_cases (x - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h' <;> linarith
      · rw [abs_of_neg hs] at hx ⊢
        rcases abs_cases (x - -1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith
    rw [hump, roundedAbs_of_half_le_abs (by linarith), abs_of_neg (by linarith)]
    linarith

/-- Turned at the first crossing and parallel at the second. -/
def fingerGraphs : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 < 0 ∧ z ∈ turnedGraphs hump ∨ 0 ≤ z 0 ∧ z ∈ parallelGraphs hump}

/-- The turned strands outside the crossings. -/
def outerGraphs : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| = 1 + bendWidth (z 1)}

lemma turnedGraphs_hump : turnedGraphs hump =
    {z | roundedAbs (z 0) + bendWidth (z 1) = 1} ∪ outerGraphs := by
  ext z
  have hp := bendWidth_pos (z 1)
  have hiff : roundedAbs (z 0) = 1 + bendWidth (z 1) ↔ |z 0| = 1 + bendWidth (z 1) := by
    constructor <;> intro h
    · rw [← h, roundedAbs_of_half_le_abs]
      linarith [roundedAbs_le_abs (z 0)]
    · rw [← h, roundedAbs_of_half_le_abs (by linarith)]
  simp only [turnedGraphs, outerGraphs, mem_union, mem_ofPred_eq, ← hiff, hump,
    abs_eq hp.le]
  constructor <;> rintro (h | h)
  exacts [.inl (by linarith), .inr (by linarith), .inl (by linarith), .inr (by linarith)]

lemma notMem_bandRegion_iff {a b : ℝ} {lo hi : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (h : z 0 ∈ Ioo a b) : z ∉ bandRegion a b lo hi ↔ z 1 ≤ lo (z 0) ∨ hi (z 0) ≤ z 1 := by
  rw [bandRegion, mem_ofPred_eq, and_iff_right h, mem_Ioo, not_and_or, not_lt, not_lt]

namespace PlaneCoords

variable {κ : PlaneCoords S} (hS : CrossingCalculus S) (ht : κ.target = univ)
  (hfree : κ.source ⊆ S.freePoints) {D : CurveDiagram S}

include ht hfree

/-- The finger is isotopic to the turned strands. -/
lemma exists_isIsotopic_outerGraphs (hD : D.image ∩ κ.source = κ.invFun '' fingerGraphs) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.image ∩ κ.source = κ.invFun '' outerGraphs ∧
      D'.image \ κ.source = D.image \ κ.source := by
  have hpF : ∀ x, bendWidth (hump x) ∈ Ioc 0 (1 + |x| + 1 / 16) := fun x => by
    refine ⟨bendWidth_pos _, (bendWidth_le _).trans ?_⟩
    gcongr
    rw [hump, abs_le]
    constructor <;> linarith [roundedAbs_le_abs x, roundedAbs_nonneg x, abs_nonneg x]
  have hI : ∀ x ∈ Icc (-3 / 4 : ℝ) 4, passageInv x ∈ Icc (1 / 4 : ℝ) 3 := fun x hx => by
    have h1 := strictMono_passageInv.monotone hx.1
    have h2 := strictMono_passageInv.monotone hx.2
    rw [passageInv_of_le_zero (by norm_num)] at h1
    rw [passageInv_of_three_le (show (3 : ℝ) ≤ 4 by norm_num)] at h2
    constructor <;> linarith
  have hgerm : (fun x => bendWidth (hump x)) =ᶠ[𝓝 (-3 / 4 : ℝ)] passageInv ∧
      (fun x => bendWidth (hump x)) =ᶠ[𝓝 (4 : ℝ)] passageInv := by
    constructor
    · filter_upwards [Ioo_mem_nhds (show (-7 / 8 : ℝ) < -3 / 4 by norm_num)
        (show (-3 / 4 : ℝ) < -5 / 8 by norm_num)] with x hx
      have h1 : hump x = 1 + x := by
        rw [hump, roundedAbs_of_half_le_abs (by rw [abs_of_neg (by linarith [hx.2])]; linarith
            [hx.2]),
          abs_of_neg (by linarith [hx.2])]
        ring
      rw [h1, bendWidth_of_le_abs (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]),
        abs_of_pos (by linarith [hx.1]), passageInv_of_le_zero (by linarith [hx.2]), add_comm]
    · filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with x hx
      have hx' : 3 < x := hx
      rw [hump, roundedAbs_of_half_le (by linarith), passageInv_of_three_le hx'.le,
        bendWidth_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith),
        abs_of_neg (by linarith), neg_sub]
  -- the two arms over the first coordinate
  have harm : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ∈ Ioo (-3 / 4 : ℝ) 4 →
      (z ∈ fingerGraphs ↔ |z 1| = bendWidth (hump (z 0))) := fun z hz => by
    rcases lt_or_ge (z 0) 0 with h | h
    · have hm : 1 / 4 ≤ |hump (z 0)| := by
        refine le_trans ?_ (le_abs_self _)
        rw [hump]
        linarith [roundedAbs_le_abs (z 0), abs_of_neg h, hz.1]
      simp only [fingerGraphs, mem_ofPred_eq, turnedGraphs, parallelGraphs, h, true_and,
        h.not_ge, false_and, or_false, turned_iff_crossed hm,
        parallel_iff_crossed (le_trans (by norm_num) hm)]
    · simp [fingerGraphs, parallelGraphs, h, h.not_gt]
  have hsm : ContDiff ℝ ∞ fun x => bendWidth (hump x) :=
    contDiff_bendWidth.comp (contDiff_const.sub contDiff_roundedAbs)
  have hb1 : ∀ u ∈ Icc (-3 / 4 : ℝ) 4, bendWidth (hump u) < 20 := fun u hu => by
    have := (hpF u).2
    have : |u| ≤ 4 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
    linarith
  obtain ⟨D₁, i₁, e₁, o₁⟩ := exists_isIsotopic_graph ht hfree
    (show (-3 / 4 : ℝ) < 4 by norm_num) (lo := fun _ => 0) (hi := fun _ => 20) contDiff_const
    contDiff_const hsm contDiff_passageInv (fun u hu => ⟨(hpF u).1, hb1 u hu⟩)
    (fun u hu => ⟨by linarith [(hI u hu).1], by linarith [(hI u hu).2]⟩) hgerm.1 hgerm.2 hD
    (fun z hz => by rw [harm z hz.1, abs_of_pos hz.2.1])
  obtain ⟨D₂, i₂, e₂, o₂⟩ := exists_isIsotopic_graph ht hfree
    (show (-3 / 4 : ℝ) < 4 by norm_num) (lo := fun _ => -20) (hi := fun _ => 0) contDiff_const
    contDiff_const hsm.neg contDiff_passageInv.neg
    (fun u hu => ⟨neg_lt_neg (hb1 u hu), neg_lt_zero.2 (hpF u).1⟩)
    (fun u hu => ⟨by linarith [(hI u hu).2], by linarith [(hI u hu).1]⟩) hgerm.1.neg hgerm.2.neg e₁
    (fun z hz => by
      have hz1 : z 1 < 0 := hz.2.2
      simp only [mem_ofPred_eq, harm z hz.1, abs_of_neg hz1]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h.2.1 hz1.not_gt
        · linarith
      · exact fun h => .inr ⟨fun h' => absurd h'.2.1 hz1.not_gt, by linarith⟩)
  -- the finger has become a graph over the second coordinate
  have hset : {z : EuclideanSpace ℝ (Fin 2) |
      z ∈ bandRegion (-3 / 4) 4 (fun _ => -20) (fun _ => 0) ∧ z 1 = -passageInv (z 0) ∨
      z ∉ bandRegion (-3 / 4) 4 (fun _ => -20) (fun _ => 0) ∧
        (z ∈ bandRegion (-3 / 4) 4 (fun _ => 0) (fun _ => 20) ∧ z 1 = passageInv (z 0) ∨
          z ∉ bandRegion (-3 / 4) 4 (fun _ => 0) (fun _ => 20) ∧ z ∈ fingerGraphs)} =
      {z | z 0 = -1 - bendWidth (z 1) ∨ z 0 = passage (bendWidth (z 1))} := by
    ext z
    have hθ := bendWidth_pos (z 1)
    have hPI : z 0 = passage (bendWidth (z 1)) ↔ bendWidth (z 1) = passageInv (z 0) :=
      ⟨fun h => by rw [h, passageInv_passage], fun h => by rw [h, passage_passageInv]⟩
    simp only [mem_ofPred_eq, hPI]
    by_cases hx : z 0 ∈ Ioo (-3 / 4 : ℝ) 4
    · have hpI := hI (z 0) (Ioo_subset_Icc_self hx)
      have hleft : ¬z 0 = -1 - bendWidth (z 1) := fun h => by linarith [hx.1]
      have hθw : bendWidth (z 1) = passageInv (z 0) ↔ |z 1| = passageInv (z 0) := by
        constructor <;> intro h
        · rw [← h, bendWidth_of_le_abs]
          linarith [bendWidth_le (z 1), hpI.1]
        · rw [← h, bendWidth_of_le_abs (by linarith [hpI.1])]
      rw [or_iff_right hleft, hθw, harm z hx]
      have hF := hpF (z 0)
      have hF20 := hb1 _ (Ioo_subset_Icc_self hx)
      have hlow : z ∈ bandRegion (-3 / 4) 4 (fun _ => -20) (fun _ => 0) ↔ -20 < z 1 ∧ z 1 < 0 :=
        and_iff_right hx
      have hup : z ∈ bandRegion (-3 / 4) 4 (fun _ => 0) (fun _ => 20) ↔ 0 < z 1 ∧ z 1 < 20 :=
        and_iff_right hx
      rw [hlow, hup]
      rcases lt_trichotomy (z 1) 0 with h1 | h1 | h1
      · rw [abs_of_neg h1]
        constructor
        · rintro (⟨-, h⟩ | ⟨hn, ⟨hh, -⟩ | ⟨-, h⟩⟩)
          · linarith
          · linarith [hh.1]
          · exact absurd ⟨by linarith, h1⟩ hn
        · exact fun h => .inl ⟨⟨by linarith [hpI.2], h1⟩, by linarith⟩
      · rw [h1, abs_zero]
        constructor
        · rintro (⟨hh, -⟩ | ⟨-, ⟨hh, -⟩ | ⟨-, h⟩⟩)
          · linarith [hh.2]
          · linarith [hh.1]
          · linarith [hF.1]
        · exact fun h => by linarith [hpI.1]
      · rw [abs_of_pos h1]
        constructor
        · rintro (⟨hh, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hn, h⟩⟩)
          · linarith [hh.2]
          · exact h
          · exact absurd ⟨h1, by linarith⟩ hn
        · exact fun h => .inr ⟨fun hh => by linarith [hh.2],
            .inl ⟨⟨h1, by linarith [hpI.2]⟩, h⟩⟩
    · have h1 : ∀ lo hi : ℝ → ℝ, z ∉ bandRegion (-3 / 4) 4 lo hi := fun _ _ h => hx h.1
      simp only [h1, false_and, false_or, not_false_iff, true_and]
      simp only [fingerGraphs, mem_ofPred_eq, turnedGraphs, parallelGraphs]
      rcases not_and_or.1 hx with h | h <;> rw [not_lt] at h
      · have hz0 : z 0 < 0 := by linarith
        simp only [hz0, true_and, hz0.not_ge, false_and, or_false]
        rw [hump, roundedAbs_of_half_le_abs (by rw [abs_of_neg hz0]; linarith), abs_of_neg hz0,
          sub_neg_eq_add, passageInv_of_le_zero hz0.le, abs_eq hθ.le]
        constructor <;> rintro (h | h)
        exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]
      · have hz0 : 0 ≤ z 0 := by linarith
        simp only [hz0.not_gt, false_and, hz0, true_and, false_or]
        rw [hump, roundedAbs_of_half_le (by linarith), passageInv_of_three_le (by linarith),
          bendWidth_of_le_abs (w := 1 - z 0) (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (show 1 - z 0 < 0 by linarith), neg_sub,
          or_iff_right (show ¬z 0 = -1 - bendWidth (z 1) by linarith)]
        constructor <;> intro h
        · rw [bendWidth_of_le_abs (by linarith)]; exact h
        · rw [← h, bendWidth_of_le_abs]
          linarith [bendWidth_le (z 1)]
  simp only [mem_ofPred_eq] at e₂
  rw [hset] at e₂
  -- move it over the second coordinate
  have hT := contDiff_swapPlane
  have hTT : Function.Involutive swapPlane := swapPlane_swapPlane
  rw [image_involute ht hT hTT] at e₂
  have hpass : ∀ u, bendWidth u - 1 ≤ passage (bendWidth u) ∧
      passage (bendWidth u) ≤ bendWidth u + 1 := fun u => by
    constructor <;> simp only [passage] <;>
      linarith [Real.smoothTransition.nonneg (bendWidth u - 1),
        Real.smoothTransition.le_one (bendWidth u - 1)]
  have hb8 : ∀ u ∈ Icc (-8 : ℝ) 8, bendWidth u ≤ 9 := fun u hu => by
    linarith [bendWidth_le u, abs_le.2 ⟨hu.1, hu.2⟩]
  have hout : ∀ u : ℝ, 2 ≤ |u| → passage (bendWidth u) = 1 + bendWidth u := fun u hu => by
    rw [passage_of_two_le (hu.trans (abs_le_bendWidth u)), add_comm]
  have hgerm' : ∀ e : ℝ, |e| = 8 →
      (passage ∘ bendWidth) =ᶠ[𝓝 e] fun w => 1 + bendWidth w := fun e he => by
    filter_upwards [(continuous_abs.continuousAt.eventually_const_lt
      (show (2 : ℝ) < |e| by rw [he]; norm_num))] with u hu
    exact hout u hu.le
  obtain ⟨D₃, i₃, e₃, o₃⟩ := exists_isIsotopic_graph (κ := κ.involute ht swapPlane hT hTT) rfl hfree
    (show (-8 : ℝ) < 8 by norm_num) (lo := fun _ => -1) (hi := fun _ => 20) contDiff_const
    contDiff_const (contDiff_passage.comp contDiff_bendWidth)
    (contDiff_const.add contDiff_bendWidth)
    (fun u hu => ⟨show -1 < passage (bendWidth u) by linarith [(hpass u).1, bendWidth_pos u],
      show passage (bendWidth u) < 20 by linarith [(hpass u).2, hb8 u hu]⟩)
    (fun u hu => ⟨by linarith [bendWidth_pos u], by linarith [hb8 u hu]⟩)
    (hgerm' _ (by norm_num)) (hgerm' _ (by norm_num)) e₂ (fun z hz => by
      simp only [mem_preimage, mem_ofPred_eq, swapPlane, planePoint_apply_zero,
        planePoint_apply_one, Function.comp_apply]
      exact or_iff_right fun h => by linarith [hz.2.1, bendWidth_pos (z 0)])
  refine ⟨D₃, i₁.trans _ _ _ (i₂.trans _ _ _ i₃), ?_,
    Eq.trans (show D₃.image \ κ.source = D₂.image \ κ.source from o₃) (o₂.trans o₁)⟩
  rw [image_involute ht hT hTT]
  refine Eq.trans (show D₃.image ∩ κ.source = _ from e₃) (congrArg _ ?_)
  ext z
  simp only [mem_preimage, mem_ofPred_eq, outerGraphs, swapPlane, planePoint_apply_zero,
    planePoint_apply_one]
  have hθ := bendWidth_pos (z 0)
  rw [abs_eq (by linarith : (0 : ℝ) ≤ 1 + bendWidth (z 0))]
  by_cases hw : z 0 ∈ Ioo (-8 : ℝ) 8
  · have h9 := hb8 _ (Ioo_subset_Icc_self hw)
    rw [notMem_bandRegion_iff hw]
    have hband : z ∈ bandRegion (-8) 8 (fun _ => -1) (fun _ => 20) ↔ -1 < z 1 ∧ z 1 < 20 :=
      and_iff_right hw
    rw [hband]
    constructor
    · rintro (⟨-, h⟩ | ⟨hn, h | h⟩)
      · exact .inl h
      · exact .inr (by linarith)
      · obtain ⟨p1, p2⟩ := hpass (z 0)
        rcases hn with hn | hn <;> linarith
    · rintro (h | h)
      · exact .inl ⟨⟨by linarith, by linarith⟩, h⟩
      · exact .inr ⟨.inl (by linarith), .inl (by linarith)⟩
  · have h1 : z ∉ bandRegion (-8) 8 (fun _ => -1) (fun _ => 20) := fun h => hw h.1
    have h2 : 2 ≤ |z 0| := by
      by_contra hh
      exact hw ⟨by linarith [(abs_lt.1 (not_le.1 hh)).1], by linarith [(abs_lt.1 (not_le.1 hh)).2]⟩
    simp only [h1, false_and, false_or, not_false_iff, true_and, hout _ h2]
    constructor <;> rintro (h | h)
    exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]

/-- The turned strands with a loop round an empty disc. -/
lemma isLoopRemoval_turnedGraphs {D' : CurveDiagram S}
    (hD : D.image ∩ κ.source = κ.invFun '' turnedGraphs hump)
    (hD' : D'.image ∩ κ.source = κ.invFun '' outerGraphs)
    (ho : D'.image \ κ.source = D.image \ κ.source) : CurveDiagram.IsLoopRemoval 0 D D' := by
  set U : ℝ → ℝ := fun w => roundedAbsInv (1 - bendWidth w)
  have hU : Continuous U := continuous_roundedAbsInv.comp
    (continuous_const.sub contDiff_bendWidth.continuous)
  have hθ : ∀ w, (bendWidth w ≤ 1 ↔ |w| ≤ 1) ∧ (bendWidth w < 1 ↔ |w| < 1) := fun w => by
    rcases le_or_gt (1 / 16) |w| with h | h
    · rw [bendWidth_of_le_abs h]; simp
    · have := bendWidth_le w
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
  have hU0 : ∀ w : ℝ, |w| = 1 → U w = 0 := fun w hw => by
    simp [U, bendWidth_of_le_abs (show 1 / 16 ≤ |w| by linarith), hw, roundedAbsInv_zero]
  have hUpos : ∀ w ∈ Ioo (-1 : ℝ) 1, 0 < U w := fun w hw =>
    roundedAbsInv_pos (sub_pos.2 ((hθ w).2.2 (abs_lt.2 hw)))
  obtain ⟨Φ, hΦ, hedge, hin⟩ := exists_disc_between (show (-1 : ℝ) < 1 by norm_num)
    hU.neg.continuousOn hU.continuousOn (by simp [hU0]) (by simp [hU0])
    (fun w hw => by simp only [Pi.neg_apply]; linarith [hUpos w hw])
  set f := κ.invFun ∘ swapPlane ∘ Φ
  have hfi : Function.Injective f :=
    (injective_invFun ht).comp ((Function.LeftInverse.injective swapPlane_swapPlane).comp
      hΦ.injective)
  have hfc : Continuous f :=
    (contMDiff_invFun ht).continuous.comp (contDiff_swapPlane.continuous.comp hΦ.continuous)
  have hfs : ∀ T, f '' T = κ.invFun '' (swapPlane '' (Φ '' T)) := fun T => by
    simp only [f, image_comp]
  have hsw : ∀ X : Set (EuclideanSpace ℝ (Fin 2)), swapPlane '' X = swapPlane ⁻¹' X := fun X =>
    image_eq_preimage_of_inverse swapPlane_swapPlane swapPlane_swapPlane ▸ rfl
  set L : Set (EuclideanSpace ℝ (Fin 2)) := {z | roundedAbs (z 0) + bendWidth (z 1) = 1}
  have hK : f '' {z | ‖(z : ℂ)‖ = 1} = κ.invFun '' L := by
    rw [hfs, hedge, hsw]
    congr 1
    ext z
    simp only [mem_preimage, mem_ofPred_eq, swapPlane, planePoint_apply_zero,
      planePoint_apply_one, L, Pi.neg_apply]
    constructor
    · rintro ⟨hw, h⟩
      have hw' : |z 1| ≤ 1 := abs_le.2 hw
      have hpos := roundedAbsInv_nonneg (sub_nonneg.2 ((hθ (z 1)).1.2 hw'))
      have : |z 0| = U (z 1) := by
        rcases h with h | h <;> rw [h]
        · rw [abs_neg, abs_of_nonneg hpos]
        · rw [abs_of_nonneg hpos]
      linarith [roundedAbs_eq_iff.2 this]
    · intro h
      have hle : bendWidth (z 1) ≤ 1 := by linarith [roundedAbs_nonneg (z 0)]
      refine ⟨abs_le.1 ((hθ _).1.1 hle), ?_⟩
      have h1 := roundedAbs_eq_iff.1 (show roundedAbs (z 0) = 1 - bendWidth (z 1) by linarith)
      rcases eq_or_eq_neg_of_abs_eq h1 with e | e
      exacts [.inr e, .inl e]
  have hI : f '' {z | ‖(z : ℂ)‖ < 1} =
      κ.invFun '' {z | roundedAbs (z 0) + bendWidth (z 1) < 1} := by
    rw [hfs, hin, hsw]
    congr 1
    ext z
    simp only [mem_preimage, mem_ofPred_eq, swapPlane, planePoint_apply_zero,
      planePoint_apply_one, Pi.neg_apply]
    constructor
    · rintro ⟨-, h⟩
      linarith [roundedAbs_lt_iff.2 (abs_lt.2 h : |z 0| < U (z 1))]
    · intro h
      exact ⟨abs_lt.1 ((hθ _).2.1 (by linarith [roundedAbs_nonneg (z 0)])),
        abs_lt.1 (roundedAbs_lt_iff.1 (show roundedAbs (z 0) < 1 - bendWidth (z 1) by linarith))⟩
  have hsrc : ∀ T, κ.invFun '' T ⊆ κ.source := fun T => by
    rintro _ ⟨z, -, rfl⟩; exact invFun_mem_source ht z
  have hno : ∀ z, roundedAbs (z 0) + bendWidth (z 1) ≤ 1 →
      (z : EuclideanSpace ℝ (Fin 2)) ∉ outerGraphs := fun z hz h => by
    have h' : |z 0| = 1 + bendWidth (z 1) := h
    have := bendWidth_pos (z 1)
    rw [roundedAbs_of_half_le_abs (by linarith)] at hz
    linarith
  refine ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, fun x hx => hfree (hsrc _ (hK ▸ hx)),
    ?_, ?_, ?_⟩
  · rw [hK]
    refine (image_mono ?_).trans (hD.symm.subset.trans inter_subset_left)
    rw [turnedGraphs_hump]; exact subset_union_left
  · rw [hI, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx
    obtain ⟨y, hy, e⟩ := hD.subset ⟨hx, invFun_mem_source ht z⟩
    obtain rfl := injective_invFun ht e
    rw [turnedGraphs_hump] at hy
    rcases hy with hy | hy
    · exact (ne_of_lt hz) hy
    · exact hno y (le_of_lt hz) hy
  · rw [ncard_eq_zero ((Set.toFinite (S.marked : Set S.carrier)).subset inter_subset_right),
      ← disjoint_iff_inter_eq_empty, hI, disjoint_left]
    exact fun x hx => (hfree (hsrc _ hx)).2
  · rw [hK, ← inter_union_sdiff D'.image κ.source, hD', ho]
    conv_rhs => rw [← inter_union_sdiff D.image κ.source, hD]
    rw [union_sdiff_distrib, ← image_sdiff (injective_invFun ht),
      sdiff_eq_left.2 (disjoint_left.2 fun x hx hx' => hx.2 (hsrc _ hx') :
        Disjoint (D.image \ κ.source) (κ.invFun '' L))]
    congr 2
    ext z
    rw [turnedGraphs_hump]
    exact ⟨fun h => ⟨.inr h, fun h' => hno z (le_of_eq h') h⟩,
      fun h => h.1.resolve_left h.2⟩

include hS

/-- **Two crossings of two graphs make the parallel graphs.** -/
theorem exists_parallel_two (hD : D.image ∩ κ.source = κ.invFun '' crossedGraphs hump)
    (hl : κ.invFun (planePoint (-1) 0) ∈ D.crossingPoints)
    (hr : κ.invFun (planePoint 1 0) ∈ D.crossingPoints) :
    ∃ P : CurveDiagram S, D.value = P.value ∧
      P.image ∩ κ.source = κ.invFun '' parallelGraphs hump ∧
      P.image \ κ.source = D.image \ κ.source := by
  obtain ⟨A, B, hv, hA, hB, oA, oB, cA, cB⟩ := exists_smoothings ht hS hfree (σ := 1) (by norm_num)
    (fun t h => hump_near_left h) (fun z _ => Iff.rfl) hD hl
  have hne : κ.invFun (planePoint 1 0) ≠ κ.invFun (planePoint (-1) 0) := fun h => by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (injective_invFun ht h)
    norm_num [planePoint] at this
  have hfar : ∀ x : ℝ, |x - 1| < 1 / 4 → ¬|x - -1| < 1 / 4 := fun x h h' => by
    linarith [(abs_lt.1 h).1, (abs_lt.1 h').2]
  have second : ∀ (X : Set (EuclideanSpace ℝ (Fin 2))) (E : CurveDiagram S),
      E.image ∩ κ.source = κ.invFun '' {z | |z 0 - -1| < 1 / 4 ∧ z ∈ X ∨
        ¬|z 0 - -1| < 1 / 4 ∧ z ∈ crossedGraphs hump} →
      κ.invFun (planePoint 1 0) ∈ E.crossingPoints →
      ∃ EA EB : CurveDiagram S, E.value = EA.value + EB.value ∧
        EA.image \ κ.source = E.image \ κ.source ∧ EB.image \ κ.source = E.image \ κ.source ∧
        EA.image ∩ κ.source = κ.invFun '' {z | |z 0 - -1| < 1 / 4 ∧ z ∈ X ∨
          ¬|z 0 - -1| < 1 / 4 ∧ z ∈ parallelGraphs hump} ∧
        EB.image ∩ κ.source = κ.invFun '' {z | |z 0 - -1| < 1 / 4 ∧ z ∈ X ∨
          ¬|z 0 - -1| < 1 / 4 ∧ z ∈ turnedGraphs hump} := by
    intro X E hE hc
    obtain ⟨EA, EB, hv, hA, hB, oA, oB, -, -⟩ := exists_smoothings ht hS hfree (σ := -1)
      (by norm_num) (fun t h => hump_near_right h) (fun z hz => by
        simp only [mem_ofPred_eq, hfar _ hz, false_and, not_false_iff, true_and, false_or]) hE hc
    refine ⟨EA, EB, hv, oA, oB, hA.trans (congrArg _ ?_), hB.trans (congrArg _ ?_)⟩ <;>
    · ext z
      by_cases h : |z 0 - 1| < 1 / 4
      · simp only [mem_ofPred_eq, hfar _ h, h, not_false_iff, not_true, true_and, false_and,
          false_or, or_false]
      · by_cases h' : |z 0 - -1| < 1 / 4
        · simp only [mem_ofPred_eq, h, h', not_false_iff, not_true, true_and, false_and,
            false_or, or_false]
        · have hq := quarter_le_abs_hump h' h
          simp only [mem_ofPred_eq, h, h', not_false_iff, true_and, false_and, false_or,
            crossedGraphs, parallelGraphs, turnedGraphs, turned_iff_crossed hq,
            parallel_iff_crossed (le_trans (by norm_num) hq : 1 / 8 ≤ |hump (z 0)|)]
  obtain ⟨PP, PT, vA, oPP, oPT, ePP, ePT⟩ := second _ A hA (cA ▸ ⟨hr, hne⟩)
  obtain ⟨TP, TT, vB, oTP, oTT, eTP, eTT⟩ := second _ B hB (cB ▸ ⟨hr, hne⟩)
  have hsame : ∀ G : Set (EuclideanSpace ℝ (Fin 2)),
      {z : EuclideanSpace ℝ (Fin 2) | |z 0 - -1| < 1 / 4 ∧ z ∈ G ∨
        ¬|z 0 - -1| < 1 / 4 ∧ z ∈ G} = G := fun G => by
    ext z; exact ⟨fun h => h.elim And.right And.right, fun h => (em _).imp (⟨·, h⟩) (⟨·, h⟩)⟩
  rw [hsame] at ePP eTT
  -- the finger and its mirror image
  have hmid : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| < 3 / 4 →
      (z ∈ parallelGraphs hump ↔ z ∈ turnedGraphs hump) := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hz
    have hq := quarter_le_abs_hump (x := z 0)
      (fun h => by linarith [(abs_lt.1 h).2]) (fun h => by linarith [(abs_lt.1 h).1])
    simp only [parallelGraphs, turnedGraphs, mem_ofPred_eq, turned_iff_crossed hq,
      parallel_iff_crossed (le_trans (by norm_num) hq : 1 / 8 ≤ |hump (z 0)|)]
  have hfar' : ∀ z : EuclideanSpace ℝ (Fin 2), ¬|z 0 - -1| < 1 / 4 → z 0 < 0 →
      (z ∈ parallelGraphs hump ↔ z ∈ turnedGraphs hump) := fun z h h0 => by
    have hq := quarter_le_abs_hump (x := z 0) h (fun h => by linarith [(abs_lt.1 h).1])
    simp only [parallelGraphs, turnedGraphs, mem_ofPred_eq, turned_iff_crossed hq,
      parallel_iff_crossed (le_trans (by norm_num) hq : 1 / 8 ≤ |hump (z 0)|)]
  have hset1 : {z : EuclideanSpace ℝ (Fin 2) | |z 0 - -1| < 1 / 4 ∧ z ∈ turnedGraphs hump ∨
      ¬|z 0 - -1| < 1 / 4 ∧ z ∈ parallelGraphs hump} = fingerGraphs := by
    ext z
    by_cases h : |z 0 - -1| < 1 / 4
    · have : z 0 < 0 := by linarith [(abs_lt.1 h).2]
      simp only [fingerGraphs, mem_ofPred_eq, h, this, this.not_ge, not_true, true_and, false_and,
        or_false]
    · rcases lt_or_ge (z 0) 0 with h0 | h0
      · simp only [fingerGraphs, mem_ofPred_eq, h, h0, h0.not_ge, hfar' z h h0, not_false_iff,
          true_and, false_and, false_or, or_false]
      · simp only [fingerGraphs, mem_ofPred_eq, h, h0, h0.not_gt, not_false_iff, true_and,
          false_and, false_or]
  rw [hset1] at eTP
  obtain ⟨H, hiH, eH, oH⟩ := exists_isIsotopic_outerGraphs ht hfree eTP
  -- the mirror
  set M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => planePoint (-z 0) (z 1)
  have hM : ContDiff ℝ ∞ M := contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint
    (contDiff_euclidean.1 contDiff_id 0).neg.contDiffAt
    (contDiff_euclidean.1 contDiff_id 1).contDiffAt
  have hMM : Function.Involutive M := fun z => by ext k; fin_cases k <;> simp [M, planePoint]
  have hev : ∀ x, hump (-x) = hump x := fun x => by rw [hump, hump, roundedAbs_neg]
  have hset2 : M ⁻¹' {z : EuclideanSpace ℝ (Fin 2) |
      |z 0 - -1| < 1 / 4 ∧ z ∈ parallelGraphs hump ∨
      ¬|z 0 - -1| < 1 / 4 ∧ z ∈ turnedGraphs hump} = fingerGraphs := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, M, parallelGraphs, turnedGraphs,
      planePoint_apply_zero, planePoint_apply_one, hev, fingerGraphs]
    by_cases h : |-z 0 - -1| < 1 / 4
    · have : 0 < z 0 := by linarith [(abs_lt.1 h).2]
      simp only [h, this.le, this.not_gt, not_true, true_and, false_and, false_or, or_false]
    · rcases lt_or_ge (z 0) 0 with h0 | h0
      · simp only [h, h0, h0.not_ge, not_false_iff, true_and, false_and, false_or, or_false]
      · simp only [h, not_false_iff, true_and, false_and, false_or, h0, h0.not_gt]
        have h' : ¬|z 0 - 1| < 1 / 4 := by
          rwa [show z 0 - 1 = -(-z 0 - -1) by ring, abs_neg]
        have hq := quarter_le_abs_hump (fun hh => by linarith [(abs_lt.1 hh).2] :
          ¬|z 0 - -1| < 1 / 4) h'
        rw [turned_iff_crossed hq,
          parallel_iff_crossed (le_trans (by norm_num) hq : 1 / 8 ≤ |hump (z 0)|)]
  rw [image_involute ht hM hMM, hset2] at ePT
  obtain ⟨H', hiH', eH', oH'⟩ :=
    exists_isIsotopic_outerGraphs (κ := κ.involute ht M hM hMM) rfl hfree ePT
  have hset3 : M ⁻¹' outerGraphs = outerGraphs := by
    ext z; simp [outerGraphs, M]
  have eH'' : H'.image ∩ κ.source = κ.invFun '' outerGraphs := by
    rw [image_involute ht hM hMM, hset3]; exact eH'
  have hHH : H'.image = H.image := by
    rw [← inter_union_sdiff H'.image κ.source, ← inter_union_sdiff H.image κ.source, eH'', eH, oH,
      show H'.image \ κ.source = _ from oH',
      show PT.image \ (κ.involute ht M hM hMM).source = PT.image \ κ.source from rfl, oPT, oTP,
      oA, oB]
  have hloop := hS.value_eq_of_isLoopRemoval_zero
    (isLoopRemoval_turnedGraphs ht hfree eTT eH (oH.trans (oTP.trans oTT.symm)))
  refine ⟨PP, ?_, ePP, oPP.trans oA⟩
  rw [hv, vA, vB, hS.value_eq_of_isIsotopic hiH', hS.value_eq_of_isIsotopic hiH,
    hS.value_eq_of_image_eq hHH, hloop]
  module

end PlaneCoords

end Canon.MarkedSurface

end
