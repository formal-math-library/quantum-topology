import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arcs of a smoothing and the symmetries of the crossing models

An arc of the A-smoothing is parametrised by the sum of its horizontal coordinates. Outside the
middle of the cube the smoothing and the crossing are the same, and near the four ends of the
middle the crossing runs along these arcs. The mirror in the second coordinate keeps the crossing
and exchanges the smoothings.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Skein

lemma smoothingWidth_le {w : ℝ} (h : |w| ≤ 3 / 4) : smoothingWidth w ≤ 3 / 4 := by
  rcases le_or_gt (1 / 2) |w| with h' | h'
  · rwa [smoothingWidth_of_half_le_abs h']
  · rw [smoothingWidth, Real.sqrt_le_left (by norm_num)]
    nlinarith [bend_le (w ^ 2), sq_abs w, abs_nonneg w]

/-- The point of an arc of the A-smoothing at which the first two coordinates sum to `w`. -/
def smoothingPoint (σ w : ℝ) : EuclideanSpace ℝ (Fin 3) := smoothingArc σ ((w + 1) / 2)

@[simp] lemma smoothingPoint_zero (σ w : ℝ) :
    smoothingPoint σ w 0 = (w + σ * smoothingWidth w) / 2 := by
  simp [smoothingPoint, smoothingArc]; ring_nf

@[simp] lemma smoothingPoint_one (σ w : ℝ) :
    smoothingPoint σ w 1 = (w - σ * smoothingWidth w) / 2 := by
  simp [smoothingPoint, smoothingArc]; ring_nf

@[simp] lemma smoothingPoint_two (σ w : ℝ) : smoothingPoint σ w 2 = 0 := rfl

lemma smoothingPoint_injective (σ : ℝ) : Injective (smoothingPoint σ) := fun w v e => by
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  simp only [smoothingPoint_zero, smoothingPoint_one] at h0 h1
  linarith

lemma smoothingPoint_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w v : ℝ) :
    smoothingPoint σ w ≠ smoothingPoint (-σ) v := fun e => by
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  simp only [smoothingPoint_zero, smoothingPoint_one] at h0 h1
  rcases hσ with rfl | rfl <;> linarith [smoothingWidth_pos w, smoothingWidth_pos v]

lemma contDiff_smoothingPoint (σ : ℝ) : ContDiff ℝ ∞ (smoothingPoint σ) := by
  have := contDiff_smoothingWidth
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The middle of the cube, in which the crossing is changed. -/
def smoothingCore : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4 ∧ |p 2| < 1}

lemma smoothingCore_subset : smoothingCore ⊆ modelBox := fun p hp i => by
  fin_cases i
  exacts [hp.1.trans_lt (by norm_num), hp.2.1.trans_lt (by norm_num), hp.2.2]

lemma smoothingPoint_mem_core {σ w : ℝ} (hσ : σ = 1 ∨ σ = -1) (hw : |w| ≤ 3 / 4) :
    smoothingPoint σ w ∈ smoothingCore := by
  have h1 := smoothingWidth_le hw
  have h2 := smoothingWidth_pos w
  obtain ⟨h3, h4⟩ := abs_le.1 hw
  refine ⟨abs_le.2 ?_, abs_le.2 ?_, by simp⟩ <;>
    rcases hσ with rfl | rfl <;> simp <;> constructor <;> linarith

lemma smoothingPoint_mem_modelA {σ w : ℝ} (hσ : σ = 1 ∨ σ = -1) (hw : |w| ≤ 3 / 4) :
    smoothingPoint σ w ∈ smoothingModelA := by
  have hu : (w + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(abs_le.1 hw).1, (abs_le.1 hw).2]
  refine (smoothingModelA_inter_modelBox.symm.subset ?_).1
  rcases hσ with rfl | rfl
  exacts [.inr (mem_image_of_mem _ hu), .inl (mem_image_of_mem _ hu)]

lemma crossingModel_diff_core :
    (crossingModel ∩ modelBox) \ smoothingCore = (smoothingModelA ∩ modelBox) \ smoothingCore := by
  ext p
  refine ⟨fun ⟨⟨hp, hbox⟩, hc⟩ => ⟨⟨?_, hbox⟩, hc⟩, fun ⟨⟨⟨h, h2⟩, hbox⟩, hc⟩ => ⟨⟨?_, hbox⟩, hc⟩⟩
  · rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have h0 : 3 / 4 < |p 0| := lt_of_not_ge fun h => hc
        ⟨h, by rw [h1]; norm_num, hbox 2⟩
      have hb : bend (p 0 ^ 2) = 0 := bend_eq_zero (by nlinarith [sq_abs (p 0)])
      exact ⟨by simp [h1, hb], h2.trans hb⟩
    · have h1 : 3 / 4 < |p 1| := lt_of_not_ge fun h => hc
        ⟨by rw [h0]; norm_num, h, hbox 2⟩
      have hb : bend (p 1 ^ 2) = 0 := bend_eq_zero (by nlinarith [sq_abs (p 1)])
      exact ⟨by simp [h0, hb], h2⟩
  · have hs : 1 / 4 ≤ (p 0 + p 1) ^ 2 := by
      by_contra hlt
      have h' : |p 0 + p 1| < 1 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have hprod := bend_le ((p 0 + p 1) ^ 2)
      obtain h0 | h1 : 3 / 4 < |p 0| ∨ 3 / 4 < |p 1| := by
        by_contra hn
        push Not at hn
        exact hc ⟨hn.1, hn.2, hbox 2⟩
      · rcases lt_abs.1 h0 with h0 | h0 <;> nlinarith [(abs_lt.1 h').1, (abs_lt.1 h').2]
      · rcases lt_abs.1 h1 with h1 | h1 <;> nlinarith [(abs_lt.1 h').1, (abs_lt.1 h').2]
    rw [bend_eq_zero hs, neg_zero] at h
    rcases mul_eq_zero.1 h with h0 | h1
    · exact .inr ⟨h0, h2⟩
    · refine .inl ⟨h1, h2.trans (bend_eq_zero ?_).symm⟩
      simpa [h1] using hs

lemma smoothingModelA_core :
    smoothingModelA ∩ smoothingCore =
      smoothingPoint (-1) '' Icc (-(3 / 4)) (3 / 4) ∪
        smoothingPoint 1 '' Icc (-(3 / 4)) (3 / 4) := by
  refine subset_antisymm (fun p hp => ?_) ?_
  · have h := smoothingModelA_inter_modelBox.subset ⟨hp.1, smoothingCore_subset hp.2⟩
    have key : ∀ σ u, (σ = 1 ∨ σ = -1) → smoothingArc σ u = p →
        p ∈ smoothingPoint σ '' Icc (-(3 / 4)) (3 / 4) := fun σ u hσ e => by
      have e' : smoothingPoint σ (2 * u - 1) = p := by rw [← e, smoothingPoint]; congr 1; ring
      refine ⟨2 * u - 1, abs_le.1 (le_of_not_gt fun hlt => ?_), e'⟩
      have hw := smoothingWidth_of_half_le_abs (show 1 / 2 ≤ |2 * u - 1| by linarith)
      have h0 := hp.2.1
      have h1 := hp.2.2.1
      rw [← e'] at h0 h1
      simp only [smoothingPoint_zero, smoothingPoint_one, hw] at h0 h1
      rcases hσ with rfl | rfl <;> rcases abs_cases (2 * u - 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rw [ha] at hlt h0 h1 <;> linarith [(abs_le.1 h0).1, (abs_le.1 h0).2, (abs_le.1 h1).1,
          (abs_le.1 h1).2]
    rcases h with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
    exacts [.inl (key _ u (.inr rfl) hu), .inr (key _ u (.inl rfl) hu)]
  · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    exacts [⟨smoothingPoint_mem_modelA (.inr rfl) (abs_le.2 hw),
        smoothingPoint_mem_core (.inr rfl) (abs_le.2 hw)⟩,
      ⟨smoothingPoint_mem_modelA (.inl rfl) (abs_le.2 hw),
        smoothingPoint_mem_core (.inl rfl) (abs_le.2 hw)⟩]

/-- Near the four ends of the middle the crossing runs along the arcs of the smoothing. -/
lemma eq_smoothingPoint_of_near_end {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingModel)
    (hnear : ∀ i, |p i - smoothingPoint σ (ε * (3 / 4)) i| < 1 / 4) :
    p = smoothingPoint σ (p 0 + p 1) := by
  have hw : smoothingWidth (ε * (3 / 4)) = 3 / 4 := by
    rw [smoothingWidth_of_half_le_abs] <;> rcases hε with rfl | rfl <;> norm_num
  have h0 := abs_lt.1 (hnear 0)
  have h1 := abs_lt.1 (hnear 1)
  simp only [smoothingPoint_zero, smoothingPoint_one, hw] at h0 h1
  have key : p 2 = 0 ∧ ((p 1 = 0 ∧ smoothingWidth (p 0) = σ * p 0) ∨
      (p 0 = 0 ∧ smoothingWidth (p 1) = -(σ * p 1))) := by
    rcases hp with ⟨e1, e2⟩ | ⟨e0, e2⟩
    · rw [e1] at h1
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;>
        (try (exfalso; linarith [h1.1, h1.2])) <;>
        refine ⟨e2.trans (bend_eq_zero (by nlinarith [h0.1, h0.2])), .inl ⟨e1, ?_⟩⟩ <;>
        rw [smoothingWidth_of_half_le_abs (le_abs.2 (by first | exact .inl (by linarith) |
          exact .inr (by linarith)))] <;>
        first
          | (rw [abs_of_pos (by linarith)]; ring)
          | (rw [abs_of_neg (by linarith)]; ring)
    · rw [e0] at h0
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;>
        (try (exfalso; linarith [h0.1, h0.2])) <;>
        refine ⟨e2, .inr ⟨e0, ?_⟩⟩ <;>
        rw [smoothingWidth_of_half_le_abs (le_abs.2 (by first | exact .inl (by linarith) |
          exact .inr (by linarith)))] <;>
        first
          | (rw [abs_of_pos (by linarith)]; ring)
          | (rw [abs_of_neg (by linarith)]; ring)
  obtain ⟨h2, ⟨e, hwd⟩ | ⟨e, hwd⟩⟩ := key <;> ext i <;> fin_cases i <;>
    rcases hσ with rfl | rfl <;> simp [e, h2, hwd]

/-- The reflection of space in the second coordinate. -/
def mirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flipSecond
      map_add' := fun p q => by ext i; fin_cases i <;> simp [flipSecond]; ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [flipSecond]
      invFun := flipSecond
      left_inv := fun p => by ext i; fin_cases i <;> simp [flipSecond]
      right_inv := fun p => by ext i; fin_cases i <;> simp [flipSecond] }

@[simp] lemma mirror_apply_o (p : EuclideanSpace ℝ (Fin 3)) :
    mirror p = modelPoint (p 0) (-p 1) (p 2) := rfl

lemma mirror_preimage_modelBox : mirror ⁻¹' modelBox = modelBox := by
  ext p; simp [modelBox, Fin.forall_fin_succ]

lemma mirror_preimage_crossingModel : mirror ⁻¹' crossingModel = crossingModel := by
  ext p; simp [crossingModel]

lemma mirror_preimage_smoothingModelB : mirror ⁻¹' smoothingModelB = smoothingModelA := by
  ext p; simp [smoothingModelA, smoothingModelB, neg_eq_iff_eq_neg]

end Canon.Skein
