import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Pushing a graph below the axis

In an open set of the plane, the part of a strip above an interval of the real axis and under a
graph over it is pushed below the axis, column by column, by a motion which is the identity outside
the open set and outside the strip and which fixes a given closed set above the axis that misses
that part.
-/

noncomputable section

open Set Filter Metric
open scoped unitInterval Topology

namespace Canon

/-- The weight of a column shift: one at height `c`, falling to zero at the heights `a` and `b`. -/
private def shiftWeight (a c b y : ℝ) : ℝ := max 0 (min ((y - a) / (c - a)) ((b - y) / (b - c)))

/-- The weight is between zero and one. -/
private lemma shiftWeight_mem {a c b : ℝ} (hac : a < c) (hcb : c < b) (y : ℝ) :
    shiftWeight a c b y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rcases le_total y c with h | h
  · exact (min_le_left _ _).trans ((div_le_one (by linarith)).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (by linarith)).2 (by linarith))

/-- The weight vanishes outside its interval. -/
private lemma shiftWeight_eq_zero {a c b y : ℝ} (hac : a < c) (hcb : c < b) (hy : y ≤ a ∨ b ≤ y) :
    shiftWeight a c b y = 0 := by
  refine max_eq_left ?_
  rcases hy with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Lowering the point at height `c` to a height above `a` keeps the order of a column. -/
private lemma strictMono_column {a c b A : ℝ} (hac : a < c) (hcb : c < b) (hA : A ≤ 0)
    (hA' : -A < c - a) : StrictMono fun y => y + A * shiftWeight a c b y := by
  intro y y' hy
  rcases le_or_gt (shiftWeight a c b y') (shiftWeight a c b y) with h | h
  · show y + _ < y' + _
    nlinarith [mul_le_mul_of_nonpos_left h hA]
  · have hpos : 0 < shiftWeight a c b y' := (le_max_left _ _).trans_lt h
    have h' : shiftWeight a c b y' = min ((y' - a) / (c - a)) ((b - y') / (b - c)) :=
      max_eq_right (by
        by_contra hn
        rw [shiftWeight, max_eq_left (le_of_not_ge hn)] at hpos
        exact lt_irrefl _ hpos)
    have hle : (y - a) / (c - a) ≤ shiftWeight a c b y := by
      by_contra hn
      have hmin : (b - y) / (b - c) ≤ shiftWeight a c b y := by
        rcases min_cases ((y - a) / (c - a)) ((b - y) / (b - c)) with ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd (e.symm.le.trans (le_max_right 0 _)) hn
        · exact e.symm.le.trans (le_max_right 0 _)
      have h₁ : (b - y') / (b - c) ≤ (b - y) / (b - c) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith [h'.le.trans (min_le_right _ _)]
    have hd : shiftWeight a c b y' - shiftWeight a c b y ≤ (y' - y) / (c - a) := by
      rw [show (y' - y) / (c - a) = (y' - a) / (c - a) - (y - a) / (c - a) by
        rw [← sub_div]; ring_nf]
      linarith [h'.le.trans (min_le_left _ _)]
    rw [le_div_iff₀ (sub_pos.2 hac)] at hd
    have := mul_lt_mul_of_pos_left hA' (sub_pos.2 h)
    show y + _ < y' + _
    nlinarith

/-- **Pushing below the axis**: in an open set `D` which contains the strip part
`α < x < β, 0 ≤ y ≤ h x`, a motion supported in `D` and in the strip pushes this part and all below
it in `D` under the axis and fixes the points of the closed set `U` above the axis. -/
theorem exists_pushBelow {D U : Set ℂ} (hD : IsOpen D) (hDne : Dᶜ.Nonempty) (hU : IsClosed U)
    {α β : ℝ} (hαβ : α < β) {h : ℝ → ℝ} (hh : Continuous h) (hα : h α = 0) (hβ : h β = 0)
    (hh₀ : ∀ x ∈ Ioo α β, 0 ≤ h x)
    (hmem : ∀ x ∈ Ioo α β, ∀ y ∈ Icc 0 (h x), (⟨x, y⟩ : ℂ) ∈ D)
    (hfree : ∀ x ∈ Ioo α β, ∀ y ∈ Icc 0 (h x), (⟨x, y⟩ : ℂ) ∉ U) :
    ∃ H : I → ℂ → ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ (∀ t, Function.Bijective (H t)) ∧
      (∀ z, H 0 z = z) ∧ (∀ t z, z ∉ D → H t z = z) ∧
      (∀ z ∈ U, 0 ≤ z.im → H 1 z = z) ∧ (∀ z, z.im < 0 → (H 1 z).im < 0) ∧
      ∀ z ∈ D, z.re ∈ Ioo α β → z.im ≤ h z.re → (H 1 z).im < 0 := by
  set c : ℝ → ℝ := fun x => h (projIcc α β hαβ.le x)
  have hc : Continuous c := hh.comp (continuous_subtype_val.comp continuous_projIcc)
  set bd : ℝ → ℝ := fun x => max 0 (min (x - α) (β - x)) with hbd
  have hbdc : Continuous bd := by fun_prop
  set lowDist : ℝ → ℝ := fun x => infDist (⟨x, 0⟩ : ℂ) Dᶜ
  set topDist : ℝ → ℝ := fun x => infDist (⟨x, c x⟩ : ℂ) (Dᶜ ∪ U)
  set a : ℝ → ℝ := fun x => -(min (bd x) (lowDist x) / 2)
  set b : ℝ → ℝ := fun x => c x + min (bd x) (topDist x) / 2
  set A : ℝ → ℝ := fun x => a x / 2 - c x
  have hmk : ∀ {g : ℝ → ℝ}, Continuous g → Continuous fun x => (⟨x, g x⟩ : ℂ) := fun hg =>
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hg) :)
  have hac : Continuous a :=
    ((hbdc.min ((continuous_infDist_pt _).comp (hmk continuous_const))).div_const 2).neg
  have hbc : Continuous b :=
    hc.add ((hbdc.min ((continuous_infDist_pt _).comp (hmk hc))).div_const 2)
  have hAc : Continuous A := (hac.div_const 2).sub hc
  have hin : ∀ x ∈ Ioo α β, c x = h x ∧ a x < c x ∧ c x < b x ∧ a x < 0 ∧ A x ≤ 0 ∧
      -A x < c x - a x := fun x hx => by
    have hcx : c x = h x := congrArg h (congrArg Subtype.val
      (projIcc_of_mem hαβ.le (Ioo_subset_Icc_self hx)))
    have hpos : 0 < bd x := lt_max_of_lt_right (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    have hl : 0 < lowDist x := (hD.isClosed_compl.notMem_iff_infDist_pos hDne).1 fun hn =>
      hn (hmem x hx 0 (left_mem_Icc.2 (hh₀ x hx)))
    have ht : 0 < topDist x := ((hD.isClosed_compl.union hU).notMem_iff_infDist_pos
      (hDne.mono subset_union_left)).1 fun hn => by
        rw [hcx] at hn
        have hy : h x ∈ Icc 0 (h x) := right_mem_Icc.2 (hh₀ x hx)
        exact hn.elim (fun h' => h' (hmem x hx _ hy)) (hfree x hx _ hy)
    have h0 := hh₀ x hx
    have h1 := lt_min hpos hl
    have h2 := lt_min hpos ht
    refine ⟨hcx, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [A, a, b] <;> linarith
  have hout : ∀ x ∉ Ioo α β, A x = 0 := fun x hx => by
    have hb0 : bd x = 0 := max_eq_left (by
      by_contra hn
      rw [not_le, lt_min_iff] at hn
      exact hx ⟨by linarith [hn.1], by linarith [hn.2]⟩)
    have hcx : c x = 0 := by
      rcases le_or_gt x α with hxa | hxa
      · exact (congrArg h (congrArg Subtype.val (projIcc_of_le_left hαβ.le hxa))).trans hα
      · exact (congrArg h (congrArg Subtype.val (projIcc_of_right_le hαβ.le
          (not_lt.1 fun hn => hx ⟨hxa, hn⟩)))).trans hβ
    simp [A, a, hb0, hcx, min_eq_left (show 0 ≤ lowDist x from infDist_nonneg)]
  set sh : ℂ → ℝ := fun z => A z.re * shiftWeight (a z.re) (c z.re) (b z.re) z.im
  have hsh : Continuous sh := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.re ∈ Ioo α β
    · obtain ⟨-, h₁, h₂, -⟩ := hin _ hz
      have hre := Complex.continuous_re.continuousAt (x := z)
      have him := Complex.continuous_im.continuousAt (x := z)
      refine (hAc.continuousAt.comp hre).mul
        (continuous_const.continuousAt.max (Filter.Tendsto.min ?_ ?_))
      · exact (him.sub (hac.continuousAt.comp hre)).div
          ((hc.continuousAt.comp hre).sub (hac.continuousAt.comp hre)) (sub_ne_zero.2 h₁.ne')
      · exact ((hbc.continuousAt.comp hre).sub him).div
          ((hbc.continuousAt.comp hre).sub (hc.continuousAt.comp hre)) (sub_ne_zero.2 h₂.ne')
    · have hz0 : sh z = 0 := by simp [sh, hout _ hz]
      rw [ContinuousAt, hz0]
      refine squeeze_zero_norm (a := fun y : ℂ => ‖A y.re‖) (fun y => ?_) ?_
      · by_cases hy : y.re ∈ Ioo α β
        · obtain ⟨-, h₁, h₂, -⟩ := hin _ hy
          rw [norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [Real.norm_of_nonneg (shiftWeight_mem h₁ h₂ _).1]
          exact (shiftWeight_mem h₁ h₂ _).2
        · simp [sh, hout _ hy]
      · simpa [hout _ hz] using ((hAc.comp Complex.continuous_re).norm.tendsto z)
  have hmono : ∀ (t : I) (x : ℝ), StrictMono fun y : ℝ => y + (t : ℝ) * sh ⟨x, y⟩ := fun t x => by
    by_cases hx : x ∈ Ioo α β
    · obtain ⟨-, h₁, h₂, -, h₄, h₅⟩ := hin x hx
      have := strictMono_column h₁ h₂ (A := (t : ℝ) * A x)
        (mul_nonpos_of_nonneg_of_nonpos t.2.1 h₄) (by nlinarith [t.2.1, t.2.2])
      simpa only [sh, mul_assoc] using this
    · intro y y' hy
      simpa [sh, hout x hx] using hy
  have hfix : ∀ z : ℂ, (z.re ∈ Ioo α β → z.im ≤ a z.re ∨ b z.re ≤ z.im) → sh z = 0 := fun z hz => by
    by_cases hzr : z.re ∈ Ioo α β
    · obtain ⟨-, h₁, h₂, -⟩ := hin _ hzr
      simp [sh, shiftWeight_eq_zero h₁ h₂ (hz hzr)]
    · simp [sh, hout _ hzr]
  have hfar : ∀ z : ℂ, z.re ∈ Ioo α β → a z.re < z.im → z.im < b z.re →
      z ∈ D ∧ (0 ≤ z.im → z ∉ U) := fun z hz ha hb => by
    obtain ⟨hcx, h₁, h₂, h₃, -⟩ := hin _ hz
    rcases le_or_gt z.im (c z.re) with hle | hgt
    · rcases le_or_gt 0 z.im with h0 | h0
      · have hy : z.im ∈ Icc 0 (h z.re) := ⟨h0, hcx ▸ hle⟩
        exact ⟨hmem _ hz _ hy, fun _ => hfree _ hz _ hy⟩
      · refine ⟨not_not.1 fun hn => ?_, fun h => absurd h h0.not_ge⟩
        have hle' : lowDist z.re ≤ |z.im| := (infDist_le_dist_of_mem hn).trans (by
          rw [Complex.dist_of_re_eq (z := ⟨z.re, 0⟩) (w := z) rfl, Real.dist_eq, zero_sub, abs_neg])
        rw [abs_of_neg h0] at hle'
        have : min (bd z.re) (lowDist z.re) ≤ lowDist z.re := min_le_right _ _
        simp only [a] at ha
        linarith
    · have key : z ∉ Dᶜ ∪ U := fun hn => by
        have hle' : topDist z.re ≤ |c z.re - z.im| := (infDist_le_dist_of_mem hn).trans (by
          rw [Complex.dist_of_re_eq (z := ⟨z.re, c z.re⟩) (w := z) rfl, Real.dist_eq])
        rw [abs_of_neg (by linarith)] at hle'
        have : min (bd z.re) (topDist z.re) ≤ topDist z.re := min_le_right _ _
        simp only [b] at hb
        linarith
      exact ⟨not_not.1 fun hn => key (.inl hn), fun _ hn => key (.inr hn)⟩
  have hsel : ∀ z : ℂ, sh z ≠ 0 → z ∈ D ∧ (0 ≤ z.im → z ∉ U) := fun z hz => by
    have := mt (hfix z) hz
    push Not at this
    exact hfar z this.1 this.2.1 this.2.2
  refine ⟨fun t z => ⟨z.re, z.im + (t : ℝ) * sh z⟩, ?_, fun t => ?_, fun z => ?_, fun t z hz => ?_,
    fun z hz hz' => ?_, fun z hz => ?_, fun z hzD hz hz' => ?_⟩
  · exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_snd).prodMk
        ((Complex.continuous_im.comp continuous_snd).add
          ((continuous_subtype_val.comp continuous_fst).mul (hsh.comp continuous_snd)))) :)
  · refine ⟨fun z w e => ?_, fun w => ?_⟩
    · obtain ⟨x, y⟩ := z
      obtain ⟨x', y'⟩ := w
      simp only [Complex.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [(hmono t x).injective e]
    · obtain ⟨x, y⟩ := w
      have hcont : Continuous fun s : ℝ => s + (t : ℝ) * sh ⟨x, s⟩ := continuous_id.add
        (continuous_const.mul (hsh.comp (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk continuous_id) :)))
      obtain ⟨s, hs⟩ : y ∈ range fun s : ℝ => s + (t : ℝ) * sh ⟨x, s⟩ := by
        have key : ∀ s : ℝ, s ≤ a x ∨ b x ≤ s → s + (t : ℝ) * sh ⟨x, s⟩ = s := fun s hs => by
          rw [hfix ⟨x, s⟩ fun _ => hs, mul_zero, add_zero]
        exact mem_range_of_exists_le_of_exists_ge hcont
          ⟨min y (a x), by rw [key _ (.inl (min_le_right _ _))]; exact min_le_left _ _⟩
          ⟨max y (b x), by rw [key _ (.inr (le_max_right _ _))]; exact le_max_left _ _⟩
      exact ⟨⟨x, s⟩, by simpa using hs⟩
  · simp
  · simp [show sh z = 0 from not_not.1 fun h => hz (hsel z h).1]
  · simp [show sh z = 0 from not_not.1 fun h => (hsel z h).2 hz' hz]
  · show z.im + ((1 : I) : ℝ) * sh z < 0
    by_cases hzr : z.re ∈ Ioo α β
    · obtain ⟨-, h₁, h₂, -, h₄, -⟩ := hin _ hzr
      have : sh z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h₄ (shiftWeight_mem h₁ h₂ _).1
      simp only [Icc.coe_one, one_mul]
      linarith
    · simp [sh, hout _ hzr, hz]
  · obtain ⟨hcx, h₁, h₂, h₃, -⟩ := hin _ hz
    show z.im + ((1 : I) : ℝ) * sh z < 0
    refine lt_of_le_of_lt ((hmono 1 z.re).monotone (hcx.symm ▸ hz' : z.im ≤ c z.re)) ?_
    have : shiftWeight (a z.re) (c z.re) (b z.re) (c z.re) = 1 := by
      simp [shiftWeight, div_self (sub_ne_zero.2 h₁.ne'), div_self (sub_ne_zero.2 h₂.ne')]
    simp only [sh, this, A, Icc.coe_one, one_mul, mul_one]
    linarith

end Canon

end
