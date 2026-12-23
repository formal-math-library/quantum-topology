/-
The pressing of the cylinder over the first solid torus.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Picture

/-!
# The pressing of the cylinder

The pressing keeps the heights near the faces and moves along the discs, keeps the discs near the
side and moves along the heights, and fixes the boundary and the inner cylinder.  It is a
bijection of the closed cylinder onto itself.

## Main results

* `BordismPresentation.ModularFunctor.continuous_pressMap`.
* `BordismPresentation.ModularFunctor.bijOn_pressMap`.
* `BordismPresentation.ModularFunctor.pressMap_of_inner`, `pressMap_of_boundary`.
-/

open Set Function Filter RibbonGraphB
open scoped Topology ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The distance from the axis. -/
def axisDist (p : ℝ × ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2.1 ^ 2)

/-- The height, the faces being at `1`. -/
def faceDist (p : ℝ × ℝ × ℝ) : ℝ :=
  |p.2.2| / √3

/-- The cylinder over the first solid torus by the two distances. -/
theorem mem_solidCylinder_iff {p : ℝ × ℝ × ℝ} :
    p ∈ solidCylinder ↔ axisDist p ≤ 1 ∧ faceDist p ≤ 1 := by
  simp only [solidCylinder, axisDist, faceDist, mem_ofPred_eq]
  rw [div_le_one (by positivity), Real.sqrt_le_one]

theorem axisDist_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ axisDist p :=
  Real.sqrt_nonneg _

theorem faceDist_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ faceDist p := by
  unfold faceDist
  positivity

theorem continuous_axisDist : Continuous axisDist := by
  unfold axisDist
  fun_prop

theorem continuous_faceDist : Continuous faceDist := by
  unfold faceDist
  fun_prop

theorem axisDist_mul (k a b s : ℝ) :
    axisDist (k * a, k * b, s) = |k| * axisDist (a, b, s) := by
  rw [axisDist, axisDist, show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]

theorem abs_eq_faceDist_mul (p : ℝ × ℝ × ℝ) : |p.2.2| = faceDist p * √3 := by
  rw [faceDist, div_mul_cancel₀]
  positivity

theorem facePress_eq (p : ℝ × ℝ × ℝ) : facePress p = 1 + smoothStep (4 / 5) (9 / 10) (faceDist p) *
    ((faceDist p)⁻¹ - 1) * pressWeight (axisDist p / faceDist p) :=
  rfl

theorem sidePress_eq (p : ℝ × ℝ × ℝ) : sidePress p = 1 + smoothStep (4 / 5) (9 / 10) (axisDist p) *
    ((axisDist p)⁻¹ - 1) * pressWeight (|p.2.2| / axisDist p) :=
  rfl

section Weight

theorem pressWeight_of_le {c : ℝ} (h : c ≤ 1 / 4) : pressWeight c = 1 :=
  if_pos h

theorem pressWeight_of_ge {c : ℝ} (h : 1 / 2 ≤ c) : pressWeight c = 0 := by
  rw [pressWeight, if_neg (by linarith), max_eq_left]
  have : (2 * c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

theorem pressWeight_nonneg (c : ℝ) : 0 ≤ pressWeight c := by
  unfold pressWeight
  split_ifs
  exacts [zero_le_one, le_max_left _ _]

theorem continuous_pressWeight : Continuous pressWeight := by
  have e : pressWeight = fun c => max 0 (min 1 ((2 * max c (1 / 8))⁻¹ - 1)) := by
    funext c
    rcases le_total c (1 / 4) with h | h
    · rw [pressWeight_of_le h, min_eq_left, max_eq_right zero_le_one]
      have hm : max c (1 / 8) ≤ 1 / 4 := max_le h (by norm_num)
      have h2 : (2 : ℝ) ≤ (2 * max c (1 / 8))⁻¹ := by
        rw [le_inv_comm₀ two_pos (by positivity)]
        linarith
      linarith
    · rcases h.eq_or_lt with h | h
      · subst h
        rw [pressWeight_of_le le_rfl]
        norm_num
      · rw [pressWeight, if_neg (not_le.2 h), max_eq_left (by linarith : 1 / 8 ≤ c)]
        have h2 : (2 * c)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]
          linarith
        rw [min_eq_right (by linarith)]
  rw [e]
  refine continuous_const.max (continuous_const.min ((Continuous.inv₀ ?_ fun c => ?_).sub
    continuous_const))
  · fun_prop
  · positivity

/-- The distance times the weight of the pressing. -/
theorem mul_pressWeight {a r : ℝ} (ha : 0 < a) :
    r * pressWeight (r / a) = min r (max 0 (a / 2 - r)) := by
  rcases le_or_gt r (a / 4) with h | h
  · rw [pressWeight_of_le ((div_le_iff₀ ha).2 (by linarith)), mul_one,
      max_eq_right (by linarith), min_eq_left (by linarith)]
  · rw [pressWeight, if_neg (not_le.2 ((lt_div_iff₀ ha).2 (by linarith))),
      mul_max_of_nonneg _ _ (by linarith : 0 ≤ r), mul_zero,
      show r * ((2 * (r / a))⁻¹ - 1) = a / 2 - r by
        have : r ≠ 0 := by linarith
        field_simp]
    rw [min_eq_right]
    exact max_le (by linarith) (by linarith)

theorem strictMono_add_mul_pressWeight {a k : ℝ} (hk : 0 ≤ k) (hk' : k < 1) (ha : 0 < a) :
    StrictMono fun r => r + k * (r * pressWeight (r / a)) := by
  intro r r' h
  simp only [mul_pressWeight ha]
  have h1 : min r (max 0 (a / 2 - r)) - min r' (max 0 (a / 2 - r')) ≤ r' - r := by
    rcases min_choice r' (max 0 (a / 2 - r')) with e | e <;> rw [e]
    · linarith [min_le_left r (max 0 (a / 2 - r))]
    · rcases le_total (a / 2 - r') 0 with e' | e'
      · rw [max_eq_left e']
        rcases le_total (a / 2 - r) 0 with e'' | e''
        · linarith [min_le_right r (max 0 (a / 2 - r)), max_eq_left e'']
        · linarith [min_le_right r (max 0 (a / 2 - r)), max_eq_right e'']
      · rw [max_eq_right e']
        linarith [min_le_right r (max 0 (a / 2 - r)), max_eq_right (by linarith : 0 ≤ a / 2 - r)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

end Weight

theorem continuous_pressFactor {f g : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p =>
      1 + smoothStep (4 / 5) (9 / 10) (f p) * ((f p)⁻¹ - 1) * pressWeight (g p / f p) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases lt_or_ge (f p) (4 / 5) with h | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with q hq
    simp [smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10) hq.le]
  · have h0 : f p ≠ 0 := by linarith
    exact continuousAt_const.add ((((contDiff_smoothStep _ _).continuous.comp hf).continuousAt.mul
      ((hf.continuousAt.inv₀ h0).sub continuousAt_const)).mul
        (continuous_pressWeight.continuousAt.comp (hg.continuousAt.div hf.continuousAt h0)))

theorem continuous_pressMap : Continuous pressMap := by
  have h1 : Continuous facePress := continuous_pressFactor continuous_faceDist continuous_axisDist
  have h2 : Continuous sidePress :=
    continuous_pressFactor continuous_axisDist (continuous_snd.snd.abs)
  unfold pressMap
  fun_prop

/-- The inner cylinder is fixed. -/
theorem pressMap_of_inner {p : ℝ × ℝ × ℝ} (h₁ : axisDist p ≤ 4 / 5) (h₂ : faceDist p ≤ 4 / 5) :
    pressMap p = p := by
  simp [pressMap, facePress_eq, sidePress_eq, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
    h₁, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10) h₂]

theorem facePress_of_far {p : ℝ × ℝ × ℝ} (h : faceDist p / 2 ≤ axisDist p) :
    facePress p = 1 := by
  rcases (faceDist_nonneg p).eq_or_lt with h0 | h0
  · simp [facePress_eq, ← h0, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  · simp [facePress_eq, pressWeight_of_ge ((le_div_iff₀ h0).2 (by linarith : (1 / 2 : ℝ) *
      faceDist p ≤ axisDist p))]

theorem sidePress_of_far {p : ℝ × ℝ × ℝ} (h : axisDist p / 2 ≤ |p.2.2|) :
    sidePress p = 1 := by
  rcases (axisDist_nonneg p).eq_or_lt with h0 | h0
  · simp [sidePress_eq, ← h0, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  · simp [sidePress_eq, pressWeight_of_ge ((le_div_iff₀ h0).2 (by linarith : (1 / 2 : ℝ) *
      axisDist p ≤ |p.2.2|))]

/-- Where the one factor acts the other is `1`. -/
theorem facePress_eq_one_or (p : ℝ × ℝ × ℝ) : facePress p = 1 ∨ sidePress p = 1 := by
  rcases le_or_gt (faceDist p / 2) (axisDist p) with h | h
  · exact Or.inl (facePress_of_far h)
  · refine Or.inr (sidePress_of_far ?_)
    have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    rw [abs_eq_faceDist_mul]
    nlinarith [faceDist_nonneg p]

theorem pressCoefficient_mem {a : ℝ} (h1 : a ≤ 1) :
    0 ≤ smoothStep (4 / 5) (9 / 10) a * (a⁻¹ - 1) ∧
      smoothStep (4 / 5) (9 / 10) a * (a⁻¹ - 1) < 1 := by
  rcases le_or_gt a (4 / 5) with h | h
  · simp [smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10) h]
  · have h2 : 1 ≤ a⁻¹ := (one_le_inv₀ (by linarith)).2 h1
    have h3 : a⁻¹ < 5 / 4 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    constructor
    · exact mul_nonneg (smoothStep_nonneg _ _ _) (by linarith)
    · nlinarith [smoothStep_le_one (4 / 5) (9 / 10) a, smoothStep_nonneg (4 / 5) (9 / 10) a]

theorem faceDist_pressMap (p : ℝ × ℝ × ℝ) :
    faceDist (pressMap p) = |sidePress p| * faceDist p := by
  simp [pressMap, faceDist, abs_mul, mul_div_assoc]

theorem axisDist_pressMap (p : ℝ × ℝ × ℝ) :
    axisDist (pressMap p) = |facePress p| * axisDist p := by
  rw [pressMap, axisDist_mul]
  rfl

section Cylinder

variable {p q : ℝ × ℝ × ℝ}

theorem one_le_facePress (hp : p ∈ solidCylinder) : 1 ≤ facePress p := by
  rw [facePress_eq, le_add_iff_nonneg_right]
  exact mul_nonneg (pressCoefficient_mem (mem_solidCylinder_iff.1 hp).2).1 (pressWeight_nonneg _)

theorem one_le_sidePress (hp : p ∈ solidCylinder) : 1 ≤ sidePress p := by
  rw [sidePress_eq, le_add_iff_nonneg_right]
  exact mul_nonneg (pressCoefficient_mem (mem_solidCylinder_iff.1 hp).1).1 (pressWeight_nonneg _)

/-- The pressing of one of the two distances at a value `b` of the other one. -/
def pressLine (b r : ℝ) : ℝ :=
  r + smoothStep (4 / 5) (9 / 10) b * (b⁻¹ - 1) * (r * pressWeight (r / b))

theorem strictMono_pressLine {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    StrictMono (pressLine b) := by
  obtain ⟨k0, k1⟩ := pressCoefficient_mem h1
  rcases h0.eq_or_lt with h | h
  · subst h
    intro r r' hr
    simpa [pressLine, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 4 / 5)] using hr
  · exact strictMono_add_mul_pressWeight k0 k1 h

theorem facePress_mul_axisDist (p : ℝ × ℝ × ℝ) :
    facePress p * axisDist p = pressLine (faceDist p) (axisDist p) := by
  rw [facePress_eq, pressLine]
  ring

theorem sidePress_mul_abs (p : ℝ × ℝ × ℝ) :
    sidePress p * |p.2.2| = pressLine (axisDist p) |p.2.2| := by
  rw [sidePress_eq, pressLine]
  ring

theorem pressLine_one {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : pressLine b 1 = 1 := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp [pressLine, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  · have := pressWeight_of_ge (show (1 / 2 : ℝ) ≤ 1 / b by rw [le_div_iff₀ h]; linarith)
    rw [pressLine, this]
    ring

theorem pressLine_sqrt_three {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    pressLine a (√3) = √3 := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp [pressLine, smoothStep_of_le (by norm_num : (4 / 5 : ℝ) < 9 / 10)
      (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  · have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    simp [pressLine, pressWeight_of_ge (show (1 / 2 : ℝ) ≤ √3 / a by
      rw [le_div_iff₀ h]; linarith)]

theorem mapsTo_pressMap : MapsTo pressMap solidCylinder solidCylinder := by
  intro p hp
  rw [mem_solidCylinder_iff]
  constructor
  · rw [axisDist_pressMap, abs_of_pos (one_pos.trans_le (one_le_facePress hp)),
      facePress_mul_axisDist, ← pressLine_one (faceDist_nonneg p) (mem_solidCylinder_iff.1 hp).2]
    exact (strictMono_pressLine (faceDist_nonneg p) (mem_solidCylinder_iff.1 hp).2).monotone
      (mem_solidCylinder_iff.1 hp).1
  · rw [faceDist_pressMap, abs_of_pos (one_pos.trans_le (one_le_sidePress hp)), faceDist,
      ← mul_div_assoc, div_le_one (by positivity), sidePress_mul_abs,
      ← pressLine_sqrt_three (axisDist_nonneg p) (mem_solidCylinder_iff.1 hp).1]
    refine (strictMono_pressLine (axisDist_nonneg p) (mem_solidCylinder_iff.1 hp).1).monotone ?_
    rw [abs_eq_faceDist_mul]
    exact mul_le_of_le_one_left (by positivity) (mem_solidCylinder_iff.1 hp).2

theorem eq_of_mul_eq {k k' : ℝ} {a b a' b' s s' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    (ha : k * a = k' * a') (hb : k * b = k' * b')
    (h : axisDist (a, b, s) = axisDist (a', b', s')) : a = a' ∧ b = b' := by
  have e : k * axisDist (a, b, s) = k' * axisDist (a', b', s') := by
    rw [← abs_of_pos hk, ← abs_of_pos hk', ← axisDist_mul, ← axisDist_mul, ha, hb]
    rfl
  rcases (axisDist_nonneg (a, b, s)).eq_or_lt with h0 | h0
  · have z : ∀ x y z : ℝ, axisDist (x, y, z) = 0 → x = 0 ∧ y = 0 := fun x y z h => by
      have := (Real.sqrt_eq_zero (by positivity)).1 h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    obtain ⟨rfl, rfl⟩ := z a b s h0.symm
    obtain ⟨rfl, rfl⟩ := z a' b' s' (h ▸ h0.symm)
    exact ⟨rfl, rfl⟩
  · rw [← h] at e
    rw [mul_right_cancel₀ h0.ne' e] at ha hb
    exact ⟨mul_left_cancel₀ hk'.ne' ha, mul_left_cancel₀ hk'.ne' hb⟩

theorem injOn_pressMap : InjOn pressMap solidCylinder := by
  rintro ⟨a, b, s⟩ hp ⟨a', b', s'⟩ hq h
  have f0 := one_pos.trans_le (one_le_facePress hp)
  have f0' := one_pos.trans_le (one_le_facePress hq)
  have s0 := one_pos.trans_le (one_le_sidePress hp)
  have s0' := one_pos.trans_le (one_le_sidePress hq)
  have hA := congrArg axisDist h
  have hS := congrArg (fun p : ℝ × ℝ × ℝ => |p.2.2|) h
  simp only [pressMap, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hs⟩ := h
  simp only [axisDist_pressMap, abs_of_pos f0, abs_of_pos f0', facePress_mul_axisDist] at hA
  simp only [pressMap, abs_mul, abs_of_pos s0, abs_of_pos s0'] at hS
  have key : ∀ {p q : ℝ × ℝ × ℝ}, p ∈ solidCylinder → q ∈ solidCylinder →
      pressLine (faceDist p) (axisDist p) = pressLine (faceDist q) (axisDist q) →
      sidePress p * |p.2.2| = sidePress q * |q.2.2| → facePress p = 1 → sidePress q = 1 →
      sidePress p ≠ 1 → facePress q ≠ 1 → False := by
    intro p q hp hq hA hS hf hs' hs hf'
    have h1 : |p.2.2| < axisDist p / 2 := not_le.1 fun h => hs (sidePress_of_far h)
    have h2 : axisDist q < faceDist q / 2 := not_le.1 fun h => hf' (facePress_of_far h)
    rw [← facePress_mul_axisDist, ← facePress_mul_axisDist, hf, one_mul] at hA
    rw [hs', one_mul] at hS
    have h3 : sidePress p < 2 := by
      rw [sidePress_eq]
      obtain ⟨k0, k1⟩ := pressCoefficient_mem (mem_solidCylinder_iff.1 hp).1
      have : pressWeight (|p.2.2| / axisDist p) ≤ 1 := by
        unfold pressWeight
        split_ifs with hc
        · exact le_rfl
        · refine max_le zero_le_one ?_
          have : (2 * (|p.2.2| / axisDist p))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith [not_le.1 hc]) two_pos]
            linarith [not_le.1 hc]
          linarith
      nlinarith [pressWeight_nonneg (|p.2.2| / axisDist p)]
    have h4 : facePress q < 2 := by
      rw [facePress_eq]
      obtain ⟨k0, k1⟩ := pressCoefficient_mem (mem_solidCylinder_iff.1 hq).2
      have : pressWeight (axisDist q / faceDist q) ≤ 1 := by
        unfold pressWeight
        split_ifs with hc
        · exact le_rfl
        · refine max_le zero_le_one ?_
          have : (2 * (axisDist q / faceDist q))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith [not_le.1 hc]) two_pos]
            linarith [not_le.1 hc]
          linarith
      nlinarith [pressWeight_nonneg (axisDist q / faceDist q)]
    have h5 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    have h6 := abs_eq_faceDist_mul q
    nlinarith [axisDist_nonneg q, faceDist_nonneg q, abs_nonneg p.2.2, one_le_sidePress hp,
      one_le_facePress hq]
  have hsame : axisDist (a, b, s) = axisDist (a', b', s') ∧ |s| = |s'| := by
    by_cases h1 : sidePress (a, b, s) = 1 ∧ sidePress (a', b', s') = 1
    · rw [h1.1, h1.2, one_mul, one_mul] at hS
      simp only [faceDist, hS] at hA
      exact ⟨(strictMono_pressLine (faceDist_nonneg (a', b', s'))
        (mem_solidCylinder_iff.1 hq).2).injective hA, hS⟩
    by_cases h2 : facePress (a, b, s) = 1 ∧ facePress (a', b', s') = 1
    · rw [← facePress_mul_axisDist, ← facePress_mul_axisDist, h2.1, h2.2, one_mul, one_mul] at hA
      rw [show sidePress (a, b, s) * |s| = pressLine (axisDist (a, b, s)) |s| from
        sidePress_mul_abs (a, b, s), show sidePress (a', b', s') * |s'| =
        pressLine (axisDist (a', b', s')) |s'| from sidePress_mul_abs (a', b', s'), hA] at hS
      exact ⟨hA, (strictMono_pressLine (axisDist_nonneg _)
        (mem_solidCylinder_iff.1 hq).1).injective hS⟩
    exfalso
    rcases facePress_eq_one_or (a, b, s) with e | e <;>
      rcases facePress_eq_one_or (a', b', s') with e' | e'
    · exact h2 ⟨e, e'⟩
    · exact key hp hq hA hS e e' (fun e'' => h1 ⟨e'', e'⟩) fun e'' => h2 ⟨e, e''⟩
    · exact key hq hp hA.symm hS.symm e' e (fun e'' => h1 ⟨e, e''⟩) fun e'' => h2 ⟨e'', e'⟩
    · exact h1 ⟨e, e'⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mul_eq f0 f0' ha hb hsame.1
  have : s = s' := by
    rcases abs_eq_abs.1 hsame.2 with h | h
    · exact h
    · subst h
      have e : sidePress (a, b, -s') = sidePress (a, b, s') := by
        simp [sidePress_eq, axisDist]
      rw [e] at hs
      linarith [mul_left_cancel₀ s0'.ne' hs]
  rw [this]

theorem surjOn_pressMap : SurjOn pressMap solidCylinder solidCylinder := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_solidCylinder_iff.1 hq
  have hcw : ∀ a, Continuous (pressLine a) := fun a => by
    unfold pressLine
    have := continuous_pressWeight
    fun_prop
  rcases le_or_gt (faceDist q / 2) (axisDist q) with hfar | hnear
  · obtain ⟨h, ⟨h0, h3⟩, hh⟩ := intermediate_value_Icc (Real.sqrt_nonneg 3)
      (hcw (axisDist q)).continuousOn (show |q.2.2| ∈ Icc (pressLine (axisDist q) 0)
        (pressLine (axisDist q) (√3)) from ⟨by simp [pressLine],
          le_of_le_of_eq (b := √3) (by
            rw [abs_eq_faceDist_mul]; exact mul_le_of_le_one_left (Real.sqrt_nonneg 3) h2)
            (pressLine_sqrt_three (axisDist_nonneg q) h1).symm⟩)
    set p : ℝ × ℝ × ℝ := (q.1, q.2.1, if q.2.2 < 0 then -h else h) with hp
    have hap : axisDist p = axisDist q := rfl
    have habs : |p.2.2| = h := by
      simp only [hp]
      split_ifs <;> simp [abs_of_nonneg h0]
    have hle : h ≤ |q.2.2| := by
      refine (strictMono_pressLine (axisDist_nonneg q) h1).le_iff_le.1 (hh.le.trans ?_)
      refine le_add_of_nonneg_right ?_
      exact mul_nonneg (pressCoefficient_mem h1).1
        (mul_nonneg (abs_nonneg _) (pressWeight_nonneg _))
    have hfp : facePress p = 1 := by
      refine facePress_of_far ?_
      rw [hap]
      refine le_trans ?_ hfar
      rw [faceDist, faceDist, habs]
      gcongr
    refine ⟨p, mem_solidCylinder_iff.2 ⟨hap ▸ h1, ?_⟩, ?_⟩
    · rw [faceDist, habs, div_le_one (by positivity)]
      exact h3
    · have e : sidePress p * h = |q.2.2| := by
        rw [← habs, sidePress_mul_abs, hap, habs]
        exact hh
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show facePress p * q.1 = q.1
        rw [hfp, one_mul]
      · show facePress p * q.2.1 = q.2.1
        rw [hfp, one_mul]
      show sidePress p * p.2.2 = q.2.2
      simp only [hp] at e ⊢
      split_ifs at e ⊢ with hs
      · rw [mul_neg, e, abs_of_neg hs, neg_neg]
      · rw [e, abs_of_nonneg (not_lt.1 hs)]
  · obtain ⟨r, ⟨r0, r1⟩, hr⟩ := intermediate_value_Icc zero_le_one
      (hcw (faceDist q)).continuousOn (show axisDist q ∈ Icc (pressLine (faceDist q) 0)
        (pressLine (faceDist q) 1) from ⟨by simp [pressLine, axisDist_nonneg],
          by rwa [pressLine_one (faceDist_nonneg q) h2]⟩)
    rcases (axisDist_nonneg q).eq_or_lt with h0 | h0
    · refine ⟨q, mem_solidCylinder_iff.2 ⟨h1, h2⟩, ?_⟩
      have hz := (Real.sqrt_eq_zero (by positivity)).1 h0.symm
      have e1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
      have e2 : q.2.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
      simp [pressMap, e1, e2, sidePress_of_far (by
        rw [← h0]; simp : axisDist q / 2 ≤ |q.2.2|)]
      exact Prod.ext e1.symm (Prod.ext e2.symm rfl)
    set p : ℝ × ℝ × ℝ := (r / axisDist q * q.1, r / axisDist q * q.2.1, q.2.2) with hp
    have hap : axisDist p = r := by
      rw [hp, axisDist_mul, abs_of_nonneg (by positivity)]
      exact div_mul_cancel₀ r h0.ne'
    have hfd : faceDist p = faceDist q := rfl
    have hle : r ≤ axisDist q := by
      refine (strictMono_pressLine (faceDist_nonneg q) h2).le_iff_le.1 (hr.le.trans ?_)
      exact le_add_of_nonneg_right (mul_nonneg (pressCoefficient_mem h2).1
        (mul_nonneg (axisDist_nonneg q) (pressWeight_nonneg _)))
    have hsp : sidePress p = 1 := by
      refine sidePress_of_far ?_
      rw [hap, abs_eq_faceDist_mul, hfd]
      have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith [faceDist_nonneg q]
    refine ⟨p, mem_solidCylinder_iff.2 ⟨hap ▸ r1, h2⟩, ?_⟩
    have e : facePress p * r = axisDist q := by
      conv_lhs => rw [← hap, facePress_mul_axisDist, hap, hfd]
      exact hr
    have e' : facePress p * (r / axisDist q) = 1 := by
      rw [← mul_div_assoc, e, div_self h0.ne']
    refine Prod.ext ?_ (Prod.ext ?_ ((congrArg (· * q.2.2) hsp).trans (one_mul _)))
    · show facePress p * p.1 = q.1
      rw [show p.1 = r / axisDist q * q.1 from rfl, ← mul_assoc, e', one_mul]
    · show facePress p * p.2.1 = q.2.1
      rw [show p.2.1 = r / axisDist q * q.2.1 from rfl, ← mul_assoc, e', one_mul]

/-- **The pressing is a bijection of the cylinder.** -/
theorem bijOn_pressMap : BijOn pressMap solidCylinder solidCylinder :=
  ⟨mapsTo_pressMap, injOn_pressMap, surjOn_pressMap⟩

/-- The boundary of the cylinder is fixed. -/
theorem pressMap_of_boundary (hp : p ∈ solidCylinder) (h : axisDist p = 1 ∨ faceDist p = 1) :
    pressMap p = p := by
  obtain ⟨h1, h2⟩ := mem_solidCylinder_iff.1 hp
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  rcases h with h | h
  · have hs : sidePress p = 1 := by simp [sidePress_eq, h]
    simp [pressMap, facePress_of_far (by linarith : faceDist p / 2 ≤ axisDist p), hs]
  · have hf : facePress p = 1 := by simp [facePress_eq, h]
    simp [pressMap, hf, sidePress_of_far (show axisDist p / 2 ≤ |p.2.2| by
      rw [abs_eq_faceDist_mul, h]; linarith [axisDist_nonneg p])]

end Cylinder

end BordismPresentation.ModularFunctor

end
