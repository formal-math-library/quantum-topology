import Canon.TangleGeneral.Higher.Proofs.Charts.Centre
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Regular

/-!
# Trimmed intervals and the gaps of a point

Each interval shrinks about its middle to a share of its length, down to the middles, which bound
the centred box.  The cuts stay submersive and a horizontal point of the last time, lying in no
interval, stays in every trimmed box.  The gap of a point in a direction is the least distance by
which it avoids the intervals there: it is continuous and, off the intervals, positive.

## Main definitions

* `TangleGeneral.Higher.trimTimes I η`: the intervals with half lengths `η` times the lengths.
* `TangleGeneral.Higher.trimLower I η`, `trimUpper I η`: the ends of the outer ones.
* `TangleGeneral.Higher.rowGap I c s i`: the gap.

## Main results

* `TangleGeneral.Higher.surjectsFrom_of_mem_trimTimes`: inner intervals are regular.
* `TangleGeneral.Higher.mem_boxFamily_trimTimes_of_horizontal`: horizontal points stay.
* `TangleGeneral.Higher.isSmooth_horizontalCentre`: the centres of one horizontal point are smooth.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {r n d l m : ℕ} {K : Fin d → ℕ}

section Trim

variable (I : ∀ i, IntSimplex (K i) l) (η : ExtSimplex l → ℝ) (hη : ExtSimplex.IsSmooth η)
  (hpos : ∀ s, 0 < η s) (hle : ∀ s, η s ≤ 1 / 2)

/-- **The trimmed intervals**: about the middle of each, of half length `η` times the length. -/
def trimTimes : ∀ i, IntSimplex (K i) l := fun i ↦
  { a := fun j s ↦ (1 / 2 + η s) * (I i).a j s + (1 / 2 - η s) * (I i).b j s
    b := fun j s ↦ (1 / 2 - η s) * (I i).a j s + (1 / 2 + η s) * (I i).b j s
    smooth_a := fun j ↦ ((((ExtSimplex.isSmooth_const (1 / 2 : ℝ)).add hη).mul
      ((I i).smooth_a j)).add (((ExtSimplex.isSmooth_const (1 / 2 : ℝ)).sub hη).mul
        ((I i).smooth_b j)))
    smooth_b := fun j ↦ ((((ExtSimplex.isSmooth_const (1 / 2 : ℝ)).sub hη).mul
      ((I i).smooth_a j)).add (((ExtSimplex.isSmooth_const (1 / 2 : ℝ)).add hη).mul
        ((I i).smooth_b j)))
    lt := fun j s ↦ by
      nlinarith [(I i).lt j s, hpos s]
    a_mono := fun j j' h s ↦ add_le_add
      (mul_le_mul_of_nonneg_left ((I i).a_mono j j' h s) (by linarith [hpos s]))
      (mul_le_mul_of_nonneg_left ((I i).b_mono j j' h s) (by linarith [hle s]))
    b_mono := fun j j' h s ↦ add_le_add
      (mul_le_mul_of_nonneg_left ((I i).a_mono j j' h s) (by linarith [hle s]))
      (mul_le_mul_of_nonneg_left ((I i).b_mono j j' h s) (by linarith [hpos s])) }

/-- The left ends: below the middle by `η` times the length. -/
theorem trimTimes_a (i : Fin d) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (trimTimes I η hη hpos hle i).a j s =
      ((I i).a j s + (I i).b j s) / 2 - η s * ((I i).b j s - (I i).a j s) := by
  simp only [trimTimes]
  ring

/-- The right ends: above the middle by `η` times the length. -/
theorem trimTimes_b (i : Fin d) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (trimTimes I η hη hpos hle i).b j s =
      ((I i).a j s + (I i).b j s) / 2 + η s * ((I i).b j s - (I i).a j s) := by
  simp only [trimTimes]
  ring

/-- The trimmed intervals lie in the given ones, around their middles. -/
theorem trimTimes_mem_Icc (i : Fin d) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (trimTimes I η hη hpos hle i).a j s ∈ Ico ((I i).a j s) (((I i).a j s + (I i).b j s) / 2) ∧
      (trimTimes I η hη hpos hle i).b j s ∈
        Ioc (((I i).a j s + (I i).b j s) / 2) ((I i).b j s) := by
  rw [trimTimes_a, trimTimes_b]
  have h := (I i).lt j s
  exact ⟨⟨by nlinarith [hle s], by nlinarith [hpos s]⟩, by nlinarith [hpos s], by nlinarith [hle s]⟩

/-- The trimmed boxes lie in the given ones. -/
theorem boxFamily_trimTimes_subset : boxFamily (trimTimes I η hη hpos hle) ⊆ boxFamily I :=
  fun q hq i ↦ ⟨(trimTimes_mem_Icc I η hη hpos hle i 0 q.2).1.1.trans_lt (hq i).1,
    (hq i).2.trans_le (trimTimes_mem_Icc I η hη hpos hle i _ q.2).2.2⟩

/-- At one half nothing changes. -/
theorem trimTimes_of_forall_eq_half (h : ∀ s, η s = 1 / 2) :
    trimTimes I η hη hpos hle = I := funext fun i ↦ by
  ext j s <;> simp only [trimTimes, h] <;> ring

/-- The lower end of the first trimmed interval of each direction. -/
def trimLower (s : ExtSimplex l) (i : Fin d) : ℝ :=
  (1 / 2 + η s) * (I i).a 0 s + (1 / 2 - η s) * (I i).b 0 s

/-- The upper end of the last trimmed interval of each direction. -/
def trimUpper (s : ExtSimplex l) (i : Fin d) : ℝ :=
  (1 / 2 - η s) * (I i).a (Fin.last _) s + (1 / 2 + η s) * (I i).b (Fin.last _) s

variable {I η}

omit hη hpos hle in
/-- The trimmed ends move continuously. -/
theorem continuous_trimLower_trimUpper (hη : Continuous η) :
    Continuous (trimLower I η) ∧ Continuous (trimUpper I η) := by
  constructor <;> refine continuous_pi fun i ↦ ?_
  · exact ((continuous_const.add hη).mul ((I i).continuous_a 0)).add
      ((continuous_const.sub hη).mul ((I i).continuous_b 0))
  · exact ((continuous_const.sub hη).mul ((I i).continuous_a _)).add
      ((continuous_const.add hη).mul ((I i).continuous_b _))

omit hη hpos hle in
/-- Trimmed by less than a half they lie in the open boxes, around the middles. -/
theorem trimLower_trimUpper_mem {s : ExtSimplex l} (h : η s < 1 / 2) (i : Fin d) :
    (I i).a 0 s < trimLower I η s i ∧ trimUpper I η s i < (I i).b (Fin.last _) s := by
  have h₀ := (I i).lt 0 s
  have h₁ := (I i).lt (Fin.last _) s
  constructor <;> simp only [trimLower, trimUpper] <;> nlinarith

/-- **Inner intervals are regular**: over a trimmed interval of a direction the member has every
value from this direction on. -/
theorem surjectsFrom_of_mem_trimTimes (σ : PBordSimplex r n d K l) {x : Total r d l}
    (hx : x ∈ σ.M) {i : Fin d} {j : Fin (K i + 1)}
    (h₁ : (trimTimes σ.I η hη hpos hle i).a j x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (trimTimes σ.I η hη hpos hle i).b j x.2.2) : SurjectsFrom σ.M x i := fun f ↦
  exists_vertical_of_mem_interval σ hx
    ((trimTimes_mem_Icc σ.I η hη hpos hle i j x.2.2).1.1.trans h₁)
    (h₂.trans (trimTimes_mem_Icc σ.I η hη hpos hle i j x.2.2).2.2) f

end Trim

/-- A horizontal point of the last time is in every trimmed box. -/
theorem mem_boxFamily_trimTimes_of_horizontal {K : Fin (d + 1) → ℕ}
    (σ : PBordSimplex r n (d + 1) K l) (η : ExtSimplex l → ℝ) (hη : ExtSimplex.IsSmooth η)
    (hpos : ∀ s, 0 < η s) (hle : ∀ s, η s ≤ 1 / 2) {x : Total r (d + 1) l} (hx : x ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) :
    x.2 ∈ boxFamily (trimTimes σ.I η hη hpos hle) := fun i ↦ by
  obtain ⟨h₁, h₂⟩ : (σ.I i).a 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b (Fin.last _) x.2.2 :=
    σ.subset_box x hx i
  have hnot := fun c ↦ not_mem_interval_of_horizontal σ hx (Fin.le_last i) hh c
  have h₀ : (σ.I i).b 0 x.2.2 < x.2.1 i := not_le.1 fun h ↦ hnot 0 ⟨h₁.le, h⟩
  have h₃ : x.2.1 i < (σ.I i).a (Fin.last _) x.2.2 := not_le.1 fun h ↦ hnot _ ⟨h, h₂.le⟩
  obtain ⟨⟨-, ha⟩, -, hb⟩ := trimTimes_mem_Icc σ.I η hη hpos hle i 0 x.2.2
  obtain ⟨⟨ha', -⟩, hb', -⟩ := trimTimes_mem_Icc σ.I η hη hpos hle i (Fin.last _) x.2.2
  have := (σ.I i).lt 0 x.2.2
  have := (σ.I i).lt (Fin.last _) x.2.2
  constructor <;> linarith

section Gap

variable (I : ∀ i, IntSimplex (K i) l) (c : ExtSimplex l → Fin d → ℝ)

/-- **The gap** of a moving point: the least, over the intervals of a direction, of the amount by
which it is outside. -/
def rowGap (s : ExtSimplex l) (i : Fin d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ max ((I i).a j s - c s i) (c s i - (I i).b j s)

/-- The gap is at most the amount for each interval. -/
theorem rowGap_le (s : ExtSimplex l) (i : Fin d) (j : Fin (K i + 1)) :
    rowGap I c s i ≤ max ((I i).a j s - c s i) (c s i - (I i).b j s) :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Off the intervals the gap is positive. -/
theorem rowGap_pos {s : ExtSimplex l} {i : Fin d}
    (h : ∀ j, ¬ ((I i).a j s ≤ c s i ∧ c s i ≤ (I i).b j s)) : 0 < rowGap I c s i := by
  refine (Finset.lt_inf'_iff _).2 fun j _ ↦ lt_max_iff.2 ?_
  rcases not_and_or.1 (h j) with h' | h' <;> rw [not_le] at h'
  · exact Or.inl (sub_pos.2 h')
  · exact Or.inr (sub_pos.2 h')

/-- The gap moves continuously. -/
theorem continuous_rowGap (hc : Continuous c) : Continuous (rowGap I c) :=
  continuous_pi fun i ↦ Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
    ((IntSimplex.continuous_a (I i) j).sub ((continuous_apply i).comp hc)).max
      (((continuous_apply i).comp hc).sub (IntSimplex.continuous_b (I i) j))

end Gap

/-- **The centres are smooth**: when each member has its only horizontal point of a coordinate at
`c` and near each parameter smooth sections consist of horizontal points, as at points with
nondegenerate Hessians, every coordinate of `c` is smooth. -/
theorem isSmooth_horizontalCentre (σ : PBordSimplex 0 n d K l) {i : Fin d}
    (c : ExtSimplex l → Fin d → ℝ)
    (hhor : ∀ x ∈ σ.M, (∀ v ∈ verticalSpace σ.M x, v.2 i = 0) → x.2.1 = c x.2.2)
    (hsec : ∀ s : ExtSimplex l, ∃ (ρ : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin d → ℝ)),
      0 < ρ ∧ ContDiffOn ℝ ∞ p (ball s.1 ρ) ∧ ∀ t : ExtSimplex l, t.1 ∈ ball s.1 ρ →
        ((p t.1).1, (p t.1).2, t) ∈ σ.M ∧
          ∀ v ∈ verticalSpace σ.M ((p t.1).1, (p t.1).2, t), v.2 i = 0)
    (a : Fin d) : ExtSimplex.IsSmooth fun s ↦ c s a := by
  obtain ⟨C, hC, hCc⟩ := isSmooth_centre (M := σ.M) (i := i) (fun s ↦ ((0 : Fin 0 → ℝ), c s))
    (fun x hx hh ↦ Prod.ext (Subsingleton.elim _ _) (hhor x hx hh)) hsec
  exact ⟨fun w ↦ (C w).2 a, contDiff_pi.1 hC.snd a, fun s ↦ congrArg (fun p ↦ p.2 a) (hCc s)⟩

end TangleGeneral.Higher
