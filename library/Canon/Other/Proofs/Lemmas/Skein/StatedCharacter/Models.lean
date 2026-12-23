import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# The models of the stated relations as curves

The parts of the local models inside their boxes are images of intervals under explicit curves.
-/

noncomputable section

open Set Real

namespace Canon.Skein.StatedCharacter

/-- The angle at the parameter `u` of a half turn. -/
def halfAngle (u : ℝ) : ℝ := π * (u - 1 / 2)

/-- The turnback in the half box, from its upper to its lower far end. -/
def turnArc : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint (1 - cos (halfAngle u) / 2) (turnY (halfAngle u)) (-turnY (halfAngle u)), by
    have := contDiff_turnY.continuous
    unfold halfAngle
    fun_prop⟩

/-- A strand meeting the edge, from the edge to the far side of the box; `σ = -1` for the higher
one. -/
def strandArc (σ : ℝ) : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint u (σ / 4) (-(σ / 4)), by fun_prop⟩

/-- The cap, from its higher to its lower end. -/
def capArc : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint (cos (halfAngle u) / 2) (sin (halfAngle u) / 2) (-(sin (halfAngle u) / 4)),
    by unfold halfAngle; fun_prop⟩

/-- The trivial loop, once round. -/
def circleArc : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint (cos (2 * π * u - π / 2) / 2) (sin (2 * π * u - π / 2) / 2) 0,
    by fun_prop⟩

lemma halfAngle_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    halfAngle u ∈ Icc (-(π / 2)) (π / 2) := by
  constructor <;> simp only [halfAngle] <;> nlinarith [pi_pos, hu.1, hu.2]

lemma halfAngle_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    halfAngle u ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor <;> simp only [halfAngle] <;> nlinarith [pi_pos, hu.1, hu.2]

lemma halfAngle_inv (θ : ℝ) : halfAngle (θ / π + 1 / 2) = θ := by
  have := pi_ne_zero
  simp only [halfAngle]
  field_simp
  ring

lemma exists_halfAngle_Icc {θ : ℝ} (h : θ ∈ Icc (-(π / 2)) (π / 2)) :
    ∃ u ∈ Icc (0 : ℝ) 1, halfAngle u = θ := by
  have h1 : θ / π ≤ 1 / 2 := by rw [div_le_iff₀ pi_pos]; linarith [h.2]
  have h2 : -(1 / 2) ≤ θ / π := by rw [le_div_iff₀ pi_pos]; linarith [h.1]
  exact ⟨θ / π + 1 / 2, ⟨by linarith, by linarith⟩, halfAngle_inv θ⟩

lemma exists_halfAngle_Ioo {θ : ℝ} (h : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ u ∈ Ioo (0 : ℝ) 1, halfAngle u = θ := by
  have h1 : θ / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith [h.2]
  have h2 : -(1 / 2) < θ / π := by rw [lt_div_iff₀ pi_pos]; linarith [h.1]
  exact ⟨θ / π + 1 / 2, ⟨by linarith, by linarith⟩, halfAngle_inv θ⟩

lemma turnbackModel_inter_halfBox : turnbackModel ∩ halfBox = turnArc '' Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨θ, h0, h1, h2⟩, -, hb⟩
    have hc : 0 < cos θ := by linarith [(abs_lt.1 (hb 0)).2]
    have hs : sin θ ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sin_sq_add_cos_sq θ]
    obtain ⟨u, hu, e⟩ := exists_halfAngle_Ioo
      ⟨(neg_pi_div_two_lt_arcsin (x := sin θ)).2 hs.1, (arcsin_lt_pi_div_two (x := sin θ)).2 hs.2⟩
    have es : sin (halfAngle u) = sin θ := by rw [e, sin_arcsin hs.1.le hs.2.le]
    have ec : cos (halfAngle u) = cos θ := by
      rw [e, cos_arcsin, show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ],
        sqrt_sq hc.le]
    refine ⟨u, hu, ((eq_modelPoint_iff (p := p)).2 ⟨?_, ?_, ?_⟩).symm⟩
    · rw [ec, h0]
    · rw [turnY, es, h1]
    · rw [turnY, es, h2, h1]
  · rintro ⟨u, hu, rfl⟩
    have hc : 0 < cos (halfAngle u) := cos_pos_of_mem_Ioo (halfAngle_mem_Ioo hu)
    have hy := abs_turnWidth_le (2 * sin (halfAngle u))
    have hc' := cos_le_one (halfAngle u)
    refine ⟨⟨halfAngle u, rfl, rfl, rfl⟩, ?_, Fin.forall_fin_succ.2
      ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show 0 ≤ 1 - cos (halfAngle u) / 2
      linarith
    · show |1 - cos (halfAngle u) / 2| < 1
      rw [abs_lt]; constructor <;> linarith
    · show |turnY (halfAngle u)| < 1
      rw [turnY]; linarith
    · show |-turnY (halfAngle u)| < 1
      rw [abs_neg, turnY]; linarith

lemma injOn_turnArc : InjOn turnArc (Icc 0 1) := by
  intro u hu v hv e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp [turnArc] at e0 e1
  set a := halfAngle u with ha
  set b := halfAngle v with hb
  have hs : sin a = sin b := by
    have hsq : sin a ^ 2 = sin b ^ 2 := by rw [sin_sq, sin_sq, e0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    simp only [turnY] at e1
    rcases lt_trichotomy (sin b) 0 with k | k | k
    · nlinarith [turnWidth_neg (show 2 * sin b < 0 by linarith),
        turnWidth_pos (show 0 < 2 * sin a by linarith)]
    · linarith
    · nlinarith [turnWidth_pos (show 0 < 2 * sin b by linarith),
        turnWidth_neg (show 2 * sin a < 0 by linarith)]
  have := injOn_sin (halfAngle_mem_Icc hu) (halfAngle_mem_Icc hv) hs
  simp only [halfAngle] at this
  nlinarith [pi_pos]

lemma turnArc_zero : turnArc 0 = strandArc (-1) 1 := by
  have e : halfAngle 0 = -(π / 2) := by simp only [halfAngle]; ring
  refine (eq_modelPoint_iff (p := turnArc 0)).2 ⟨?_, ?_, ?_⟩ <;>
    simp [turnArc, e, turnY, turnWidth_of_le] <;> norm_num

lemma turnArc_one : turnArc 1 = strandArc 1 1 := by
  have e : halfAngle 1 = π / 2 := by simp only [halfAngle]; ring
  refine (eq_modelPoint_iff (p := turnArc 1)).2 ⟨?_, ?_, ?_⟩ <;>
    simp [turnArc, e, turnY, turnWidth_of_ge]

lemma strandsModel_inter_halfBox : strandsModel ∩ halfBox =
    strandArc (-1) '' Ico 0 1 ∪ strandArc 1 '' Ico 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, h0, hb⟩
    have h0' : p 0 ∈ Ico (0 : ℝ) 1 := ⟨h0, (abs_lt.1 (hb 0)).2⟩
    rcases eq_or_eq_neg_of_sq_eq_sq (p 1) (1 / 4) (by rw [h1]; norm_num) with e | e
    · exact .inr ⟨p 0, h0', ((eq_modelPoint_iff (p := p)).2 ⟨rfl, e, by rw [h2, e]⟩).symm⟩
    · exact .inl ⟨p 0, h0', ((eq_modelPoint_iff (p := p)).2
        ⟨rfl, by rw [e]; ring, by rw [h2, e]; ring⟩).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
      exact ⟨⟨by norm_num [strandArc], by simp [strandArc]⟩, hu.1, modelPoint_mem_modelBox.2
        ⟨abs_lt.2 ⟨by linarith [hu.1], hu.2⟩, by norm_num, by norm_num⟩⟩

lemma strandArc_zero : strandArc (-1) 0 = strandHighEnd ∧ strandArc 1 0 = strandLowEnd := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [strandArc, modelPoint, strandHighEnd, strandLowEnd] <;> norm_num

lemma capModel_inter_halfBox : capModel ∩ halfBox = capArc '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h, h2⟩, h0, -⟩
    have hy : 2 * p 1 ∈ Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    obtain ⟨u, hu, e⟩ := exists_halfAngle_Icc (arcsin_mem_Icc (2 * p 1))
    have es : sin (halfAngle u) = 2 * p 1 := by rw [e, sin_arcsin hy.1 hy.2]
    have ec : cos (halfAngle u) = 2 * p 0 := by
      rw [e, cos_arcsin, show 1 - (2 * p 1) ^ 2 = (2 * p 0) ^ 2 by linarith, sqrt_sq (by linarith)]
    refine ⟨u, hu, ((eq_modelPoint_iff (p := p)).2 ⟨?_, ?_, ?_⟩).symm⟩
    · rw [ec]; ring
    · rw [es]; ring
    · rw [es, h2]; ring
  · rintro ⟨u, hu, rfl⟩
    have hc : 0 ≤ cos (halfAngle u) := cos_nonneg_of_mem_Icc (halfAngle_mem_Icc hu)
    have hc' := cos_le_one (halfAngle u)
    have hs := abs_sin_le_one (halfAngle u)
    refine ⟨⟨?_, ?_⟩, ?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (cos (halfAngle u) / 2) ^ 2 + (sin (halfAngle u) / 2) ^ 2 = 1 / 4
      linarith [sin_sq_add_cos_sq (halfAngle u)]
    · show -(sin (halfAngle u) / 4) = -(sin (halfAngle u) / 2) / 2
      ring
    · show 0 ≤ cos (halfAngle u) / 2
      linarith
    · show |cos (halfAngle u) / 2| < 1
      rw [abs_lt]; constructor <;> linarith
    · show |sin (halfAngle u) / 2| < 1
      rw [abs_div, abs_two]; linarith
    · show |-(sin (halfAngle u) / 4)| < 1
      rw [abs_neg, abs_div, show |(4 : ℝ)| = 4 by norm_num]; linarith

lemma capArc_ends : capArc 0 = capHighEnd ∧ capArc 1 = capLowEnd := by
  have e₀ : halfAngle 0 = -(π / 2) := by simp only [halfAngle]; ring
  have e₁ : halfAngle 1 = π / 2 := by simp only [halfAngle]; ring
  constructor <;> ext i <;> fin_cases i <;>
    simp [capArc, modelPoint, capHighEnd, capLowEnd, e₀, e₁] <;> norm_num

lemma unknotModel_inter_modelBox : unknotModel ∩ modelBox = circleArc '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h, h2⟩, -⟩
    have hy : 2 * p 1 ∈ Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    have hsq : 1 - (2 * p 1) ^ 2 = (2 * p 0) ^ 2 := by linarith
    obtain ⟨hA₁, hA₂⟩ := arcsin_mem_Icc (2 * p 1)
    obtain ⟨θ, hθ, es, ec⟩ : ∃ θ ∈ Icc (-(π / 2)) (3 * π / 2),
        sin θ = 2 * p 1 ∧ cos θ = 2 * p 0 := by
      rcases le_or_gt 0 (p 0) with h0 | h0
      · refine ⟨arcsin (2 * p 1), ⟨hA₁, by linarith [pi_pos]⟩, sin_arcsin hy.1 hy.2, ?_⟩
        rw [cos_arcsin, hsq, sqrt_sq (by linarith)]
      · refine ⟨π - arcsin (2 * p 1), ⟨by linarith [pi_pos], by linarith⟩,
          by rw [sin_pi_sub, sin_arcsin hy.1 hy.2], ?_⟩
        rw [cos_pi_sub, cos_arcsin, hsq, sqrt_sq_eq_abs, abs_of_neg (by linarith), neg_neg]
    have e : 2 * π * ((θ + π / 2) / (2 * π)) - π / 2 = θ := by
      field_simp [pi_ne_zero]
      ring
    refine ⟨(θ + π / 2) / (2 * π), ⟨div_nonneg (by linarith [hθ.1]) (by positivity), ?_⟩,
      ((eq_modelPoint_iff (p := p)).2 ⟨?_, ?_, h2⟩).symm⟩
    · rw [div_le_one (by positivity)]
      linarith [hθ.2]
    · rw [e, ec]; ring
    · rw [e, es]; ring
  · rintro ⟨u, -, rfl⟩
    set θ := 2 * π * u - π / 2 with hθ
    refine ⟨⟨?_, rfl⟩, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (cos θ / 2) ^ 2 + (sin θ / 2) ^ 2 = 1 / 4
      linarith [sin_sq_add_cos_sq θ]
    · show |cos θ / 2| < 1
      rw [abs_div, abs_two]; linarith [abs_cos_le_one θ]
    · show |sin θ / 2| < 1
      rw [abs_div, abs_two]; linarith [abs_sin_le_one θ]
    · show |(0 : ℝ)| < 1
      simp

lemma crossingEnds_notMem_modelBox :
    modelPoint (-1) 0 0 ∉ modelBox ∧ modelPoint 1 0 0 ∉ modelBox ∧
      modelPoint 0 (-1) 0 ∉ modelBox ∧ modelPoint 0 1 0 ∉ modelBox := by
  simp [modelPoint_mem_modelBox]

lemma overArc_ends :
    overArc 0 = modelPoint (-1) 0 0 ∧ overArc 1 = modelPoint 1 0 0 := by
  have hb : bend 1 = 0 := bend_eq_zero (by norm_num)
  constructor <;> refine eq_modelPoint_iff.2 ⟨?_, ?_, ?_⟩ <;> norm_num [overArc, hb]

lemma underArc_ends :
    underArc 0 = modelPoint 0 (-1) 0 ∧ underArc 1 = modelPoint 0 1 0 := by
  constructor <;> refine eq_modelPoint_iff.2 ⟨?_, ?_, ?_⟩ <;> norm_num [underArc]

lemma smoothingArc_ends :
    smoothingArc (-1) 0 = modelPoint (-1) 0 0 ∧ smoothingArc (-1) 1 = modelPoint 0 1 0 ∧
      smoothingArc 1 0 = modelPoint 0 (-1) 0 ∧ smoothingArc 1 1 = modelPoint 1 0 0 := by
  obtain ⟨h₁, h₂⟩ := smoothingWidth_ends
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine eq_modelPoint_iff.2 ⟨?_, ?_, ?_⟩ <;>
    norm_num [smoothingArc, h₁, h₂]

lemma flipSecond_modelPoint (x y z : ℝ) :
    flipSecond (modelPoint x y z) = modelPoint x (-y) z := by
  simp [flipSecond]

lemma injective_overArc : Function.Injective overArc := fun u v e => by
  have := congrArg (· 0) e
  simp [overArc] at this
  linarith

lemma injective_underArc : Function.Injective underArc := fun u v e => by
  have := congrArg (· 1) e
  simp [underArc] at this
  linarith

lemma overArc_ne_underArc (u v : ℝ) : overArc u ≠ underArc v := fun e => by
  have h0 := congrArg (· 0) e
  have h2 := congrArg (· 2) e
  simp [overArc, underArc] at h0 h2
  exact absurd h2 (by rw [h0]; exact (bend_pos (by norm_num)).ne')

end Canon.Skein.StatedCharacter

end
