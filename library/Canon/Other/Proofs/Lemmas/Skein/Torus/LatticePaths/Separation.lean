import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceLink
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Constants of finitely many closed curves in the thickened torus

Embedded closed curves keep a positive distance between points with separated parameters, and on
short intervals of the parameter some coordinate of the velocity keeps a sign and a positive size.
Their samples may be moved slightly to be in general position for the two angles.
-/

noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Canon.Skein.Torus.Lattice

variable {n : ℕ} {V : Fin n → ℝ → (ℝ × ℝ) × ℝ}
  (hV : ∀ i, Continuous (V i)) (hper : ∀ i, ∃ w ∈ periods, ∀ t, V i (t + 1) = V i t + w)

include hper in
/-- Whole periods move a lifted curve by periods. -/
lemma sub_mem_periods_of_int (i : Fin n) (t : ℝ) (k : ℤ) : V i (t + k) - V i t ∈ periods := by
  obtain ⟨w, hw, hV⟩ := hper i
  induction k using Int.induction_on with
  | zero => simp [periods.zero_mem]
  | succ j hj =>
    rw [show t + ((j + 1 : ℤ) : ℝ) = t + j + 1 by push_cast; ring, hV, add_sub_right_comm]
    exact periods.add_mem (by simpa using hj) hw
  | pred j hj =>
    have := hV (t + ((-j - 1 : ℤ) : ℝ))
    rw [show t + ((-(j : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-j : ℤ) : ℝ) by push_cast; ring] at this
    rw [show V i (t + ((-(j : ℤ) - 1 : ℤ) : ℝ)) = V i (t + ((-j : ℤ) : ℝ)) - w from
      eq_sub_of_add_eq this.symm, sub_right_comm]
    exact periods.sub_mem hj hw

include hV hper in
/-- Points with parameters a fixed distance apart keep a distance, whatever translates are
taken. -/
lemma exists_gap {w : ℝ} (hw : 0 < w)
    (hinj : ∀ i j s t, V j t - V i s ∈ periods → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∃ δ > 0, ∀ i j (s t : ℝ), (i = j → ∀ k : ℤ, w ≤ |t - s - k|) →
      ∀ g ∈ periods, δ ≤ ‖V j t - V i s - g‖ := by
  classical
  have hP : (periods : Set ((ℝ × ℝ) × ℝ)).Nonempty := ⟨0, periods.zero_mem⟩
  have hex : ∀ q : Fin n × Fin n, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (q.1 = q.2 → ∀ k : ℤ, w ≤ |t - s - k|) → ∀ g ∈ periods, δ ≤ ‖V q.2 t - V q.1 s - g‖ := by
    intro q
    set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ∩ {p | q.1 = q.2 → ∀ k : ℤ, w ≤ |p.2 - p.1 - k|}
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases h : q.1 = q.2
      · have : {p : ℝ × ℝ | q.1 = q.2 → ∀ k : ℤ, w ≤ |p.2 - p.1 - k|} =
            ⋂ k : ℤ, {p : ℝ × ℝ | w ≤ |p.2 - p.1 - k|} := by
          ext p; simp [h]
        rw [this]
        exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
      · have : {p : ℝ × ℝ | q.1 = q.2 → ∀ k : ℤ, w ≤ |p.2 - p.1 - k|} = univ := by
          ext p; simp [h]
        rw [this]
        exact isClosed_univ
    set d : ℝ × ℝ → ℝ := fun p =>
      Metric.infDist (V q.2 p.2 - V q.1 p.1) (periods : Set ((ℝ × ℝ) × ℝ))
    have hd : Continuous d := (Metric.continuous_infDist_pt _).comp
      (((hV q.2).comp continuous_snd).sub ((hV q.1).comp continuous_fst))
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨1, one_pos, fun s hs t ht h g _ =>
        absurd (show (s, t) ∈ K from ⟨⟨hs, ht⟩, h⟩) (by simp [hK0])⟩
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hK0 hd.continuousOn
      refine ⟨d p, (isClosed_periods.notMem_iff_infDist_pos hP).1 fun hmem => ?_,
        fun s hs t ht h g hg => ?_⟩
      · obtain ⟨hij, k, hk⟩ := hinj _ _ _ _ hmem
        have := hp.2 hij k
        rw [hk, add_sub_cancel_left, sub_self, abs_zero] at this
        linarith
      · refine (hmin (show (s, t) ∈ K from ⟨⟨hs, ht⟩, h⟩)).trans ?_
        exact (Metric.infDist_le_dist_of_mem hg).trans (dist_eq_norm _ g).le
  choose δ hδ hle using hex
  rcases isEmpty_or_nonempty (Fin n × Fin n) with he | he
  · exact ⟨1, one_pos, fun i j => (he.false (i, j)).elim⟩
  obtain ⟨q₀, -, hmin⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ q₀, hδ q₀, fun i j s t h g hg => ?_⟩
  have hs := sub_mem_periods_of_int hper i (s - ⌊s⌋) ⌊s⌋
  have ht := sub_mem_periods_of_int hper j (t - ⌊t⌋) ⌊t⌋
  rw [sub_add_cancel] at hs ht
  have h' := hle (i, j) (s - ⌊s⌋) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (t - ⌊t⌋)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (fun hij k => by
      refine le_of_le_of_eq (h hij (k - ⌊s⌋ + ⌊t⌋)) ?_
      push_cast; ring_nf)
    (g + (V i s - V i (s - ⌊s⌋)) - (V j t - V j (t - ⌊t⌋)))
    (periods.sub_mem (periods.add_mem hg hs) ht)
  refine ((hmin (i, j) (Finset.mem_univ _)).trans h').trans_eq ?_
  congr 1
  abel

include hV hper in
/-- Curves that miss the puncture keep a distance from it in the angles. -/
lemma exists_puncture_gap (hne : ∀ i t, angleMap 1 (V i t).1 ≠ puncture) :
    ∃ δ > 0, ∀ i t (j l : ℤ),
      δ ≤ |(V i t).1.1 - (π + j * (2 * π))| ∨ δ ≤ |(V i t).1.2 - (π + l * (2 * π))| := by
  classical
  have hP : (periods : Set ((ℝ × ℝ) × ℝ)).Nonempty := ⟨0, periods.zero_mem⟩
  have hex : ∀ i, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ periods,
      δ ≤ ‖(((V i t).1.1 - π, (V i t).1.2 - π), (0 : ℝ)) - g‖ := by
    intro i
    set d : ℝ → ℝ := fun t => Metric.infDist (((V i t).1.1 - π, (V i t).1.2 - π), (0 : ℝ))
      (periods : Set ((ℝ × ℝ) × ℝ))
    have hd : Continuous d := (Metric.continuous_infDist_pt _).comp (by
      have := hV i; fun_prop)
    obtain ⟨p, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hd.continuousOn
    refine ⟨d p, (isClosed_periods.notMem_iff_infDist_pos hP).1 fun hmem => hne i p ?_,
      fun t ht g hg => (hmin ht).trans
        ((Metric.infDist_le_dist_of_mem hg).trans (dist_eq_norm _ g).le)⟩
    obtain ⟨-, a, b, hab⟩ := hmem
    simp only [Prod.mk.injEq] at hab
    rw [show puncture = angleMap 1 ((π, π) : ℝ × ℝ) by simp [puncture, angleMap]]
    exact angleMap_one_eq_iff.2 ⟨⟨a, by linarith [hab.1]⟩, b, by linarith [hab.2]⟩
  choose δ hδ hle using hex
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨1, one_pos, fun i => (he.false i).elim⟩
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ i₀, hδ i₀, fun i t j l => ?_⟩
  have hs := sub_mem_periods_of_int hper i (t - ⌊t⌋) ⌊t⌋
  rw [sub_add_cancel] at hs
  obtain ⟨h2, a, b, hab⟩ := hs
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff] at hab
  have h := (hmin i (Finset.mem_univ _)).trans (hle i (t - ⌊t⌋)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    (((((j - a : ℤ) : ℝ) * (2 * π)), (((l - b : ℤ) : ℝ) * (2 * π))), (0 : ℝ)) ⟨rfl, _, _, rfl⟩)
  simp only [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, le_max_iff,
    Real.norm_eq_abs] at h
  rcases h with (h | h) | h
  · left; refine h.trans_eq ?_; congr 1; push_cast; linarith [hab.1]
  · right; refine h.trans_eq ?_; congr 1; push_cast; linarith [hab.2]
  · linarith [hδ i₀]

/-- The three coordinates of a vector. -/
def coord (c : Fin 3) (v : (ℝ × ℝ) × ℝ) : ℝ := ![v.1.1, v.1.2, v.2] c

/-- Coordinates are bounded by the norm. -/
lemma abs_coord_le (c : Fin 3) (v : (ℝ × ℝ) × ℝ) : |coord c v| ≤ ‖v‖ := by
  have h1 := norm_fst_le v
  have h2 := norm_snd_le v
  have h3 := norm_fst_le v.1
  have h4 := norm_snd_le v.1
  simp only [Real.norm_eq_abs] at h2 h3 h4
  fin_cases c <;> simp [coord] <;> linarith

/-- The largest coordinate is the norm. -/
lemma exists_coord_eq (v : (ℝ × ℝ) × ℝ) : ∃ c, |coord c v| = ‖v‖ := by
  rcases max_choice ‖v.1‖ ‖v.2‖ with h | h
  · rcases max_choice ‖v.1.1‖ ‖v.1.2‖ with h' | h'
    · exact ⟨0, by rw [Prod.norm_def (x := v), h, Prod.norm_def (x := v.1), h']; rfl⟩
    · exact ⟨1, by rw [Prod.norm_def (x := v), h, Prod.norm_def (x := v.1), h']; rfl⟩
  · exact ⟨2, by rw [Prod.norm_def (x := v), h]; rfl⟩

include hper in
/-- On short intervals one coordinate of the velocity has one sign and a positive size. -/
lemma exists_dominant (hs : ∀ i, ContDiff ℝ ∞ (V i)) (h0 : ∀ i t, deriv (V i) t ≠ 0) :
    ∃ w > 0, ∃ μ > 0, ∀ i t₀, ∃ c : Fin 3, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ t, |t - t₀| ≤ w → μ ≤ σ * coord c (deriv (V i) t) := by
  classical
  have hd : ∀ i, Continuous (deriv (V i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (hs i)).2.continuous
  have hp : ∀ i (t : ℝ) (k : ℤ), deriv (V i) (t + k) = deriv (V i) t := by
    intro i t k
    obtain ⟨w, -, hV⟩ := hper i
    have : Function.Periodic (deriv (V i)) 1 := fun u => by
      rw [← deriv_comp_add_const, funext hV, deriv_add_const]
    simpa using this.int_mul k t
  have hex : ∀ i, ∃ w > 0, ∃ μ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t, |t - t₀| ≤ w →
      2 * μ ≤ ‖deriv (V i) t₀‖ ∧ ‖deriv (V i) t - deriv (V i) t₀‖ ≤ μ := by
    intro i
    obtain ⟨p, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hd i).norm.continuousOn (s := Icc (0 : ℝ) 1)
    have hμ : 0 < ‖deriv (V i) p‖ / 2 := half_pos (norm_pos_iff.2 (h0 i p))
    obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
        (hd i).continuousOn) _ hμ
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, _, hμ, fun t₀ ht t hle => ?_⟩
    refine ⟨by linarith [show ‖deriv (V i) p‖ ≤ ‖deriv (V i) t₀‖ from hmin ht], ?_⟩
    obtain ⟨a, b⟩ := abs_le.1 (hle.trans (min_le_right _ _))
    exact (dist_eq_norm (deriv (V i) t) _).symm.trans_le (hu t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
      t₀ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by rw [Real.dist_eq]; linarith [hle.trans (min_le_left _ _)])).le
  choose w hw μ hμ hle using hex
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨1, one_pos, 1, one_pos, fun i => (he.false i).elim⟩
  obtain ⟨i₁, -, hwmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨i₂, -, hμmin⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  refine ⟨w i₁, hw i₁, μ i₂, hμ i₂, fun i t₀ => ?_⟩
  have hf : t₀ - ⌊t₀⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t₀, (Int.fract_lt_one t₀).le⟩
  obtain ⟨c, hc⟩ := exists_coord_eq (deriv (V i) (t₀ - ⌊t₀⌋))
  have hbound : ∀ t, |t - t₀| ≤ w i₁ →
      |coord c (deriv (V i) t) - coord c (deriv (V i) (t₀ - ⌊t₀⌋))| ≤ μ i := fun t ht => by
    have := (hle i _ hf (t - ⌊t₀⌋) (by
      rw [sub_sub_sub_cancel_right]; exact ht.trans (hwmin i (Finset.mem_univ _)))).2
    have e := hp i (t - ⌊t₀⌋) ⌊t₀⌋
    rw [sub_add_cancel] at e
    rw [← e] at this
    refine le_trans (le_of_eq ?_) ((abs_coord_le c _).trans this)
    congr 1
    fin_cases c <;> simp [coord]
  have h2 := (hle i _ hf (t₀ - ⌊t₀⌋) (by simpa using (hw i).le)).1
  rcases le_total 0 (coord c (deriv (V i) (t₀ - ⌊t₀⌋))) with hpos | hneg
  · refine ⟨c, 1, .inl rfl, fun t ht => ?_⟩
    rw [abs_of_nonneg hpos] at hc
    have := abs_le.1 (hbound t ht)
    push_cast
    linarith [hμmin i (Finset.mem_univ _)]
  · refine ⟨c, -1, .inr rfl, fun t ht => ?_⟩
    rw [abs_of_nonpos hneg] at hc
    have := abs_le.1 (hbound t ht)
    push_cast
    linarith [hμmin i (Finset.mem_univ _)]

/-- Finitely many angles are moved slightly so that they are distinct modulo `2π` and avoid
`π`. -/
lemma exists_generic_angles {ι : Type*} [Finite ι] (a : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ι → ℝ, (∀ p, |b p - a p| < η) ∧ (∀ p (j : ℤ), b p ≠ π + j * (2 * π)) ∧
      ∀ p q (j : ℤ), b p = b q + j * (2 * π) → p = q := by
  classical
  cases nonempty_fintype ι
  set e := Fintype.equivFin ι
  set r : ι → ℝ := fun p => (e p : ℝ) + 1
  have hr : ∀ p, 0 < r p ∧ r p ≤ Fintype.card ι + 1 := fun p =>
    ⟨by positivity, by
      have : ((e p : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast (e p).isLt.le
      show (e p : ℝ) + 1 ≤ _
      linarith⟩
  set bad : Set ℝ := (⋃ p : ι, ⋃ j : ℤ, {(π + j * (2 * π) - a p) / r p}) ∪
    ⋃ p : ι, ⋃ q : ι, ⋃ j : ℤ, {(a q + j * (2 * π) - a p) / (r p - r q)}
  have hc : bad.Countable :=
    (countable_iUnion fun p => countable_iUnion fun j => countable_singleton _).union
      (countable_iUnion fun p => countable_iUnion fun q => countable_iUnion fun j =>
        countable_singleton _)
  have hu : 0 < η / (Fintype.card ι + 2) := by positivity
  obtain ⟨u, ⟨u1, u2⟩, hub⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2 hu)
  refine ⟨fun p => a p + u * r p, fun p => ?_, fun p j h => hub (.inl ?_), fun p q j h => ?_⟩
  · rw [add_sub_cancel_left, abs_of_pos (mul_pos u1 (hr p).1)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 2)).1 u2
    nlinarith [(hr p).2, u1]
  · refine mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨j, ?_⟩⟩
    rw [mem_singleton_iff, eq_div_iff (hr p).1.ne']
    linarith
  · by_contra hne
    have hrne : r p - r q ≠ 0 := fun h0 => hne (e.injective (Fin.ext (by
      exact_mod_cast (show (e p : ℝ) = (e q : ℝ) by simp only [r] at h0; linarith))))
    refine hub (.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨j, ?_⟩⟩⟩))
    rw [mem_singleton_iff, eq_div_iff hrne]
    linarith

end Canon.Skein.Torus.Lattice

end
