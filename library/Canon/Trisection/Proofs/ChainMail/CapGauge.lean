/-
The functions of the coordinates where three given coordinates lead.
-/
import Canon.Trisection.Proofs.ChainMail.Ranking

/-!
# The functions of the coordinates where a triangle leads

Where three coordinates lead all others the height is a gauge of their vector in the plane, and
the mean of the three greatest less the fourth falls short of a third by a size of the other
coordinates.

## Main definitions

* `HandleCalculus.ChainMail.triangleGauge`: the gauge;
* `HandleCalculus.ChainMail.outsidePart`, `outsideSize`: the other coordinates and their size.

## Main results

* `HandleCalculus.ChainMail.height_eq_triangleGauge`;
* `HandleCalculus.ChainMail.topMean_eq_sub_outsideSize`.
-/

open Set Function
open Canon.CraneYetter (ranked height drop triangleVector le_ranked_iff ranked_le_iff
  height_eq_of_top ranked_smul_add)

noncomputable section

namespace HandleCalculus.ChainMail

/-- The height of three coordinates as a function of their vector in the plane. -/
def triangleGauge (z : ℂ) : ℝ :=
  max (-2 * z.re) (max (z.re - √3 * z.im) (z.re + √3 * z.im))

/-- The gauge is continuous. -/
theorem continuous_triangleGauge : Continuous triangleGauge := by
  unfold triangleGauge
  fun_prop

/-- The gauge is positively homogeneous. -/
theorem triangleGauge_smul (t : ℝ) (z : ℂ) (ht : 0 ≤ t) :
    triangleGauge (t • z) = t * triangleGauge z := by
  simp only [triangleGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_max_of_nonneg _ _ ht]
  congr 1
  · ring
  · congr 1 <;> ring

/-- The gauge lies between the norm and twice the norm. -/
theorem triangleGauge_mem (z : ℂ) : ‖z‖ ≤ triangleGauge z ∧ triangleGauge z ≤ 2 * ‖z‖ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
    rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  have hn0 := norm_nonneg z
  have hre := abs_le.1 (Complex.abs_re_le_norm z)
  constructor
  · by_contra h
    obtain ⟨h0, h1, h2⟩ := max_lt_iff.1 (not_le.1 h) |>.imp id max_lt_iff.1
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hre.2)
      (by linarith : 0 ≤ ‖z‖ + 2 * z.re)]
  · refine max_le (by linarith) (max_le ?_ ?_)
    · nlinarith [sq_nonneg (√3 * z.re + z.im), sq_nonneg (z.re - √3 * z.im - 2 * ‖z‖)]
    · nlinarith [sq_nonneg (√3 * z.re - z.im), sq_nonneg (z.re + √3 * z.im - 2 * ‖z‖)]

variable {ι : Type*} [Fintype ι] (p : Fin 3 → ι)

open Classical in
/-- The coordinates off the triangle. -/
def outsidePart (x : ι → ℝ) (v : ι) : ℝ := if v ∈ range p then 0 else x v

/-- A third of the sum of the coordinates off the triangle and the greatest of them. -/
def outsideSize (x : ι → ℝ) : ℝ :=
  (∑ v, outsidePart p x v) / 3 + ranked 0 (outsidePart p x)

variable {p}

/-- The size depends only on the coordinates off the triangle. -/
theorem outsideSize_congr {x y : ι → ℝ} (h : ∀ v, v ∉ range p → x v = y v) :
    outsideSize p x = outsideSize p y := by
  have : outsidePart p x = outsidePart p y := funext fun v => by
    unfold outsidePart
    split_ifs with hv
    exacts [rfl, h v hv]
  rw [outsideSize, outsideSize, this]

/-- The size is positively homogeneous. -/
theorem outsideSize_smul [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) (x : ι → ℝ) :
    outsideSize p (t • x) = t * outsideSize p x := by
  have he : outsidePart p (t • x) = fun v => t * outsidePart p x v + 0 := funext fun v => by
    simp [outsidePart]
  rw [outsideSize, he, ranked_smul_add (Fintype.card_pos (α := ι)) ht, outsideSize]
  simp only [add_zero, ← Finset.mul_sum]
  ring

/-- The greatest coordinate moves at most by the norm. -/
theorem abs_ranked_zero_sub_le [Nonempty ι] (x y : ι → ℝ) :
    |ranked 0 x - ranked 0 y| ≤ ‖x - y‖ := by
  obtain ⟨hx, u, hu⟩ := ranked_zero_spec x
  obtain ⟨hy, v, hv⟩ := ranked_zero_spec y
  have h := fun w => abs_le.1 ((Real.norm_eq_abs ((x - y) w)).symm.trans_le (norm_le_pi_norm _ w))
  simp only [Pi.sub_apply] at h
  exact abs_le.2 ⟨by linarith [hx v, h v], by linarith [hy u, h u]⟩

/-- The size is Lipschitz. -/
theorem abs_outsideSize_sub_le [Nonempty ι] (x y : ι → ℝ) :
    |outsideSize p x - outsideSize p y| ≤ (Fintype.card ι + 1) * ‖x - y‖ := by
  have h1 : ‖outsidePart p x - outsidePart p y‖ ≤ ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v => by
      simp only [Pi.sub_apply, outsidePart]
      split_ifs
      · simp
      · exact norm_le_pi_norm (x - y) v
  have h2 : |∑ v, outsidePart p x v - ∑ v, outsidePart p y v| ≤ Fintype.card ι * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
      ((norm_le_pi_norm (outsidePart p x - outsidePart p y) v).trans h1))
  have h3 := (abs_ranked_zero_sub_le (outsidePart p x) (outsidePart p y)).trans h1
  rw [abs_le] at h2 h3 ⊢
  have : 0 ≤ (Fintype.card ι : ℝ) * ‖x - y‖ := by positivity
  simp only [outsideSize]
  constructor <;> linarith

/-- Where the coordinates off the triangle are not negative the size bounds them and their sum. -/
theorem le_outsideSize [Nonempty ι] {x : ι → ℝ} (hx : ∀ v, v ∉ range p → 0 ≤ x v) {v : ι}
    (hv : v ∉ range p) : x v ≤ outsideSize p x ∧ ∑ u, outsidePart p x u ≤ 3 * outsideSize p x := by
  have h0 : ∀ u, 0 ≤ outsidePart p x u := fun u => by
    unfold outsidePart
    split_ifs with hu
    exacts [le_rfl, hx u hu]
  have h1 := (ranked_zero_spec (outsidePart p x)).1
  have hs := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => h0 u
  have h2 := h1 v
  simp only [outsidePart, if_neg hv] at h2
  unfold outsideSize
  constructor <;> linarith [(h0 v).trans (h1 v)]

/-- The sum of the coordinates off the triangle. -/
theorem sum_outsidePart (hp : Injective p) (x : ι → ℝ) :
    ∑ v, outsidePart p x v = ∑ v, x v - (x (p 0) + x (p 1) + x (p 2)) := by
  classical
  have h : ∀ v, x v = outsidePart p x v + if v ∈ Finset.univ.image p then x v else 0 := fun v => by
    simp only [outsidePart, Finset.mem_image, Finset.mem_univ, true_and, mem_range]
    split_ifs <;> simp
  rw [eq_sub_iff_add_eq, Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h v,
    Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three]

variable {x : ι → ℝ} (hp : Injective p) (hι : 4 ≤ Fintype.card ι)
  (hlead : ∀ i, ∀ v, v ∉ range p → x v < x (p i))

include hp hι hlead in
/-- **The height where a triangle leads.** -/
theorem height_eq_triangleGauge : height x = triangleGauge (triangleVector p x) := by
  classical
  set s := Finset.univ.image p
  have hs : s.card = 3 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ v, v ∈ s ↔ v ∈ range p := fun v => by simp [s]
  rw [height_eq_of_top hs fun u hu i hi => by
    obtain ⟨k, rfl⟩ := (hmem i).1 hi
    exact (hlead k u fun h => hu ((hmem u).2 h)).le,
    Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three]
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => x (p i))
    Finset.univ_nonempty
  have hr : ranked 2 x = x (p k) := by
    refine le_antisymm ((ranked_le_iff (by omega)).2 fun t ht => ?_) ((le_ranked_iff (by omega)).2
      ⟨s, hs, fun i hi => ?_⟩)
    · by_cases hts : t ⊆ s
      · rw [Finset.eq_of_subset_of_card_le hts (by omega)]
        exact ⟨p k, Finset.mem_image_of_mem p (Finset.mem_univ k), le_rfl⟩
      · obtain ⟨u, hu, hus⟩ := Finset.not_subset.1 hts
        exact ⟨u, hu, (hlead k u fun h => hus ((hmem u).2 h)).le⟩
    · obtain ⟨i, rfl⟩ := (hmem i).1 hi
      exact hk i (Finset.mem_univ i)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e1 : √3 * (√3 / 2 * (x (p 1) - x (p 2))) = 3 / 2 * (x (p 1) - x (p 2)) := by
    linear_combination (x (p 1) - x (p 2)) / 2 * h3
  rw [hr, triangleGauge, triangleVector]
  simp only [e1]
  have h0 := hk 0 (Finset.mem_univ 0)
  have h1 := hk 1 (Finset.mem_univ 1)
  have h2 := hk 2 (Finset.mem_univ 2)
  refine le_antisymm ?_ (max_le (by linarith) (max_le (by linarith) (by linarith)))
  fin_cases k
  · exact le_max_of_le_left (by simp only [Fin.zero_eta]; linarith)
  · exact le_max_of_le_right (le_max_of_le_left (by simp only [Fin.mk_one]; linarith))
  · exact le_max_of_le_right (le_max_of_le_right (by
      simp only [Fin.reduceFinMk]; linarith))

include hp hι hlead in
/-- **The mean of the three greatest less the fourth where a triangle leads.** -/
theorem topMean_eq_sub_outsideSize (hx : x ∈ stdSimplex ℝ ι) :
    topMean x = 1 / 3 - outsideSize p x := by
  classical
  set s := Finset.univ.image p
  have hs : s.card = 3 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ v, v ∈ s ↔ v ∈ range p := fun v => by simp [s]
  have : Nonempty ι := ⟨p 0⟩
  have hh := height_eq_of_top hs fun u hu i hi => by
    obtain ⟨k, rfl⟩ := (hmem i).1 hi
    exact (hlead k u fun h => hu ((hmem u).2 h)).le
  have hsum : ∑ v, outsidePart p x v = 1 - ∑ i ∈ s, x i := by
    rw [sum_outsidePart hp, hx.2, Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three]
  obtain ⟨hle, w, hw⟩ := ranked_zero_spec (outsidePart p x)
  obtain ⟨u, hu⟩ : sᶜ.Nonempty := Finset.card_pos.1 (by rw [Finset.card_compl]; omega)
  have hup : u ∉ range p := fun h => Finset.mem_compl.1 hu ((hmem u).2 h)
  have huo : x u ≤ ranked 0 (outsidePart p x) := by
    have := hle u
    rwa [outsidePart, if_neg hup] at this
  -- a coordinate off the triangle attains the greatest
  obtain ⟨v, hv, hve⟩ : ∃ v, v ∉ range p ∧ x v = ranked 0 (outsidePart p x) := by
    by_cases hwp : w ∈ range p
    · rw [outsidePart, if_pos hwp] at hw
      exact ⟨u, hup, le_antisymm huo (hw.symm.trans_le (hx.1 u))⟩
    · rw [outsidePart, if_neg hwp] at hw
      exact ⟨w, hwp, hw⟩
  have hr : ranked 3 x = x v := by
    refine le_antisymm ((ranked_le_iff hι).2 fun t ht => ?_) ((le_ranked_iff hι).2
      ⟨insert v s, by rw [Finset.card_insert_of_notMem fun h => hv ((hmem v).1 h), hs],
        fun i hi => ?_⟩)
    · obtain ⟨i, hi, his⟩ := Finset.not_subset.1 fun h : t ⊆ s => by
        have := Finset.card_le_card h
        omega
      refine ⟨i, hi, hve.symm ▸ ?_⟩
      have := hle i
      rwa [outsidePart, if_neg fun h => his ((hmem i).2 h)] at this
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · obtain ⟨k, rfl⟩ := (hmem i).1 hi
        exact (hlead k v hv).le
  rw [topMean, hh, drop, hr, hve, outsideSize, hsum]
  ring

end HandleCalculus.ChainMail

end
