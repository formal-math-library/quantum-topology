import Canon.Other.Proofs.Lemmas.Analysis.AxisSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalStrands
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The motions spreading the lines over the holes into legs

Functions of the line by which the plane is moved so that straight lines over short intervals
about the centres of the holes become legs standing upright on a level below the holes: the
intervals are stretched, the plane beside the holes is lowered, the ends of the lines along a
linear ramp, and the slanted ends are sheared upright.

## Main definitions

* `Canon.BHMVPlanar.ramp`: a step which is the identity on a middle interval.
* `Canon.BHMVPlanar.holeShare`: a weight of the first coordinate copied to every hole.
* `Canon.BHMVPlanar.legAt`: the legs at given distances from the centres, in the order of a row.

## Main results

* `Canon.BHMVPlanar.exists_stretch`
* `Canon.BHMVPlanar.exists_sideSign`
* `Canon.BHMVPlanar.strictMono_legAt`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalPlace petalEquiv)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- A step from zero to one between zero and one which is the identity on `[1/8, 7/8]`. -/
def ramp (t : ℝ) : ℝ :=
  (1 - smoothTransition (8 * t - 7)) * smoothTransition (8 * t) * t + smoothTransition (8 * t - 7)

lemma contDiff_ramp : ContDiff ℝ ∞ ramp := by
  have h : ∀ b : ℝ, ContDiff ℝ ∞ fun t : ℝ => smoothTransition (8 * t - b) := fun b =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((((contDiff_const.sub (h 7)).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id))).mul contDiff_id).add (h 7))

lemma ramp_spec (t : ℝ) : (t ≤ 0 → ramp t = 0) ∧ (1 ≤ t → ramp t = 1) ∧ ramp t ∈ Icc (0 : ℝ) 1 ∧
    (t ∈ Icc (1 / 8 : ℝ) (7 / 8) → ramp t = t) ∧
    (ramp t ∈ Ioo (1 / 8 : ℝ) (7 / 8) → t ∈ Icc (1 / 8 : ℝ) (7 / 8)) := by
  have lo : t ≤ 7 / 8 → ramp t = smoothTransition (8 * t) * t := fun h => by
    rw [ramp, smoothTransition.zero_of_nonpos (show 8 * t - 7 ≤ 0 by linarith)]; ring
  have hi : 1 / 8 ≤ t → ramp t = t + smoothTransition (8 * t - 7) * (1 - t) := fun h => by
    rw [ramp, smoothTransition.one_of_one_le (show 1 ≤ 8 * t by linarith)]; ring
  have a0 := smoothTransition.nonneg (8 * t)
  have a1 := smoothTransition.le_one (8 * t)
  have b0 := smoothTransition.nonneg (8 * t - 7)
  have b1 := smoothTransition.le_one (8 * t - 7)
  have h0 : t ≤ 0 → ramp t = 0 := fun h => by
    rw [lo (by linarith), smoothTransition.zero_of_nonpos (show 8 * t ≤ 0 by linarith), zero_mul]
  have h1 : 1 ≤ t → ramp t = 1 := fun h => by
    rw [hi (by linarith), smoothTransition.one_of_one_le (show 1 ≤ 8 * t - 7 by linarith)]; ring
  have hmid : t ∈ Icc (1 / 8 : ℝ) (7 / 8) → ramp t = t := fun h => by
    rw [lo h.2, smoothTransition.one_of_one_le (show 1 ≤ 8 * t by linarith [h.1]), one_mul]
  refine ⟨h0, h1, ?_, hmid, fun hr => ?_⟩
  · rcases le_total t 0 with h | h
    · rw [h0 h]; exact ⟨le_rfl, zero_le_one⟩
    rcases le_total 1 t with h' | h'
    · rw [h1 h']; exact ⟨zero_le_one, le_rfl⟩
    rw [ramp]
    constructor
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 b1) a0) h]
    · nlinarith [mul_le_one₀ a1 h h', mul_nonneg a0 h]
  · rcases lt_or_ge t (1 / 8) with h | h
    · rcases le_total t 0 with h' | h'
      · rw [h0 h'] at hr; linarith [hr.1]
      · rw [lo (by linarith)] at hr
        linarith [hr.1, mul_le_of_le_one_left h' a1]
    rcases le_or_gt t (7 / 8) with h' | h'
    · exact ⟨h, h'⟩
    rcases le_total 1 t with h'' | h''
    · rw [h1 h''] at hr; linarith [hr.2]
    · rw [hi h] at hr
      linarith [hr.2, mul_nonneg b0 (sub_nonneg.2 h'')]

/-- A weight about the origin copied to the centre of each hole, one away from all of them. -/
def holeShare (g : ℕ) (θ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - ∑ j : Fin g, (1 - θ (x - petalCentre j))

lemma holeShare_spec {θ : ℝ → ℝ} {d : ℝ} (hd : d ≤ 3 / 2) (hθ : ∀ u, θ u ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ u, d ≤ |u| → θ u = 1) (x : ℝ) :
    holeShare g θ x ∈ Icc (0 : ℝ) 1 ∧
      (∀ j : Fin g, |x - petalCentre j| < 3 / 2 → holeShare g θ x = θ (x - petalCentre j)) ∧
      ((∀ j : Fin g, d ≤ |x - petalCentre j|) → holeShare g θ x = 1) := by
  have hone : ∀ j : Fin g, |x - petalCentre j| < 3 / 2 →
      holeShare g θ x = θ (x - petalCentre j) := fun j hj => by
    rw [holeShare, Finset.sum_eq_single j (fun k _ hk => by
      rw [h1 _ (hd.trans (le_of_not_gt fun h => hk (eq_of_abs_sub_petalCentre_lt h hj))), sub_self])
      (by simp)]
    ring
  have hall : (∀ j : Fin g, d ≤ |x - petalCentre j|) → holeShare g θ x = 1 := fun h => by
    rw [holeShare, Finset.sum_eq_zero fun j _ => by rw [h1 _ (h j), sub_self], sub_zero]
  refine ⟨?_, hone, hall⟩
  by_cases h : ∃ j : Fin g, |x - petalCentre j| < 3 / 2
  · obtain ⟨j, hj⟩ := h
    rw [hone j hj]
    exact hθ _
  · push Not at h
    rw [hall fun j => hd.trans (h j)]
    exact ⟨zero_le_one, le_rfl⟩

lemma contDiff_holeShare {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (holeShare g θ) :=
  contDiff_const.sub (ContDiff.sum fun _ _ =>
    contDiff_const.sub (hθ.comp (contDiff_id.sub contDiff_const)))

/-- The stops of the stretch: the two ends and, for each hole, its centre and two points beside
it. -/
private def stops (g : ℕ) (e a b : ℝ) (k : Fin (3 * g + 1 + 1)) : ℝ :=
  if (k : ℕ) = 0 then a else if (k : ℕ) ≤ 3 * g then
    3 * ((((k : ℕ) - 1) / 3 : ℕ) + 1) + ((((k : ℕ) - 1) % 3 : ℕ) - 1) * e
  else b

private lemma strictMono_stops {e a b : ℝ} (he : 0 < e) (he' : 2 * e < 3) (ha : a < 3 - e)
    (hb : 3 * g + e < b) (hab : a < b) : StrictMono (stops g e a b) := by
  refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
  have hk := k.isLt
  simp only [stops, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel,
    Nat.add_one_ne_zero, if_false]
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · rw [if_pos h0, h0]
    split_ifs <;> simp <;> linarith
  obtain ⟨j, m, hm, hkm⟩ : ∃ j m, m < 3 ∧ (k : ℕ) = 3 * j + m + 1 :=
    ⟨((k : ℕ) - 1) / 3, ((k : ℕ) - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [if_neg h0.ne', if_pos (by omega)]
  rw [show ((k : ℕ) - 1) / 3 = j by omega, show ((k : ℕ) - 1) % 3 = m by omega]
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast (show j + 1 ≤ g by omega)
  split_ifs with h1
  · interval_cases m
    · rw [show (k : ℕ) / 3 = j by omega, show (k : ℕ) % 3 = 1 by omega]; push_cast; linarith
    · rw [show (k : ℕ) / 3 = j by omega, show (k : ℕ) % 3 = 2 by omega]; push_cast; linarith
    · rw [show (k : ℕ) / 3 = j + 1 by omega, show (k : ℕ) % 3 = 0 by omega]; push_cast; linarith
  · obtain rfl : m = 2 := by omega
    push_cast
    linarith

/-- Short intervals about the centres stretched to longer ones, and the row with them into a
shorter one. -/
theorem exists_stretch (hg : 0 < g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      (∀ x ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10), φ x ∈ Icc (8 / 5 : ℝ) (3 * g + 27 / 20)) ∧
      ∀ j : Fin g, φ (petalCentre j - ε) = petalCentre j - 127 / 100 ∧
        φ (petalCentre j) = petalCentre j ∧ φ (petalCentre j + ε) = petalCentre j + 127 / 100 := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨φ, hφ, hφ', hv⟩ := exists_increasing_through _ (stops g ε 1 (3 * g + 2))
    (stops g (127 / 100) (8 / 5) (3 * g + 27 / 20))
    (strictMono_stops hε (by linarith) (by linarith) (by linarith) (by linarith))
    (strictMono_stops (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith))
  have hm := strictMono_of_deriv_pos hφ'
  refine ⟨φ, hφ, hφ', fun x hx => ?_, fun j => ?_⟩
  · have h₀ := hv ⟨0, by omega⟩
    have h₁ := hv ⟨3 * g + 1, by omega⟩
    simp [stops] at h₀ h₁
    exact ⟨h₀ ▸ hm.monotone (by linarith [hx.1]), h₁ ▸ hm.monotone (by linarith [hx.2])⟩
  · have hj := j.isLt
    have key : ∀ m, m < 3 → φ (petalCentre j + ((m : ℕ) - 1 : ℝ) * ε) =
        petalCentre j + ((m : ℕ) - 1 : ℝ) * (127 / 100) := fun m hm => by
      have := hv ⟨3 * (j : ℕ) + m + 1, by omega⟩
      simp only [stops] at this
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show (3 * (j : ℕ) + m + 1 - 1) / 3 = j by omega,
        show (3 * (j : ℕ) + m + 1 - 1) % 3 = m by omega] at this
      simpa [petalCentre] using this
    have k2 := key 2 (by norm_num)
    norm_num at k2
    refine ⟨?_, by simpa using key 1 (by norm_num), k2⟩
    have := key 0 (by norm_num)
    simpa [← sub_eq_add_neg] using this

/-- A smooth periodic sign of the side of the nearest centre beside the holes, of bounded slope. -/
theorem exists_sideSign (g : ℕ) : ∃ (σ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ σ ∧ 0 < M ∧
    (∀ x, |deriv σ x| ≤ M) ∧ (∀ x, |σ x| ≤ 1) ∧
    ∀ (j : Fin g) (u : ℝ), |u| ∈ Icc (11 / 10 : ℝ) (13 / 10) →
      σ (petalCentre j + u) = if 0 ≤ u then 1 else -1 := by
  set σ : ℝ → ℝ := fun x => 2 * smoothTransition (5 * sin (2 * π * x / 3) + 1 / 2) - 1 with hσdef
  have hσ : ContDiff ℝ ∞ σ := (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _))).add
      contDiff_const))).sub contDiff_const
  have hper : Periodic σ 3 := fun x => by
    simp only [σ, show 2 * π * (x + 3) / 3 = 2 * π * x / 3 + 2 * π by ring, sin_add_two_pi]
  have hperd : Periodic (deriv σ) 3 := fun x => by
    rw [← deriv_comp_add_const]
    exact congrFun (congrArg deriv (funext hper)) x
  obtain ⟨M, hM⟩ := ((hperd.compact_of_continuous (by norm_num)
    (hσ.continuous_deriv (by simp))).image continuous_abs).bddAbove
  refine ⟨σ, max M 1, hσ, by positivity, fun x =>
    (hM ⟨_, mem_range_self x, rfl⟩).trans (le_max_left _ _), fun x => ?_, fun j u hu => ?_⟩
  · have := smoothTransition.nonneg (5 * sin (2 * π * x / 3) + 1 / 2)
    have := smoothTransition.le_one (5 * sin (2 * π * x / 3) + 1 / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsin : sin (2 * π * (petalCentre j + u) / 3) = sin (2 * π * u / 3) := by
    rw [show 2 * π * (petalCentre j + u) / 3 = 2 * π * u / 3 + ((j + 1 : ℕ) : ℝ) * (2 * π) by
      simp only [petalCentre]; push_cast; ring, sin_add_nat_mul_two_pi]
  have hlow : ∀ v ∈ Icc (11 / 10 : ℝ) (13 / 10), 1 / 10 ≤ sin (2 * π * v / 3) := fun v hv => by
    have hpi := pi_pos
    have hpi' := pi_gt_three
    rw [← sin_pi_sub]
    set t := π - 2 * π * v / 3
    have ht : π / 10 ≤ t := by simp only [t]; nlinarith [hv.2]
    have ht' : t ≤ π / 2 := by simp only [t]; nlinarith [hv.1]
    have := mul_le_sin (by linarith) ht'
    nlinarith [mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 2 / π by positivity),
      show 2 / π * (π / 10) = 1 / 5 by field_simp; ring]
  simp only [σ, hsin]
  split_ifs with h
  · rw [abs_of_nonneg h] at hu
    rw [smoothTransition.one_of_one_le (by linarith [hlow u hu])]
    norm_num
  · rw [abs_of_neg (not_le.1 h)] at hu
    have := hlow (-u) hu
    rw [show 2 * π * -u / 3 = -(2 * π * u / 3) by ring, sin_neg] at this
    rw [smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

variable {a : Fin g → ℕ}

/-- The legs at given distances from the centres, in the order of a row of petals: the strand `i`
of a petal has its left leg in place `i` and its right leg in the place nested with it. -/
def legAt (a : Fin g → ℕ) (d : (j : Fin g) → Fin (a j) → ℝ) (r : Fin (petalSize a)) : ℝ :=
  if ((petalEquiv a).symm r).2.1 then
    petalCentre ((petalEquiv a).symm r).1 +
      d ((petalEquiv a).symm r).1 ((petalEquiv a).symm r).2.2.rev
  else petalCentre ((petalEquiv a).symm r).1 -
    d ((petalEquiv a).symm r).1 ((petalEquiv a).symm r).2.2

@[simp] lemma legAt_place (d : (j : Fin g) → Fin (a j) → ℝ) (j : Fin g) (s : Bool) (i : Fin (a j)) :
    legAt a d (petalPlace a j s i) =
      if s then petalCentre j + d j i.rev else petalCentre j - d j i := by
  rw [legAt, ← PlanarMatching.petalEquiv_apply a ⟨j, s, i⟩, Equiv.symm_apply_apply]

/-- The legs stand in the order of the row when the distances decrease along each petal. -/
theorem strictMono_legAt {d : (j : Fin g) → Fin (a j) → ℝ} (hd : ∀ j, StrictAnti (d j))
    (hd' : ∀ j i, d j i ∈ Ioo (0 : ℝ) (3 / 2)) : StrictMono (legAt a d) := by
  intro r r' h
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  obtain ⟨j', s', i', rfl⟩ := PlanarMatching.exists_petalPlace a r'
  rw [legAt_place, legAt_place]
  rcases lt_trichotomy j j' with hj | rfl | hj
  · have := petalCentre_add_three_le hj
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
      linarith [(hd' j i).1, (hd' j i).2, (hd' j i.rev).1, (hd' j i.rev).2, (hd' j' i').1,
        (hd' j' i').2, (hd' j' i'.rev).1, (hd' j' i'.rev).2]
  · have hlt : ∀ {s}, petalPlace a j s i < petalPlace a j s i' → i < i' := fun {s} h => by
      rcases lt_trichotomy i i' with hi | rfl | hi
      · exact hi
      · exact absurd h (lt_irrefl _)
      · exact absurd h (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).not_gt
    cases s <;> cases s' <;> simp only [Bool.false_eq_true, if_true, if_false]
    · linarith [hd j (hlt h)]
    · linarith [(hd' j i).1, (hd' j i'.rev).1]
    · exact absurd h (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inl rfl⟩)).not_gt
    · linarith [hd j (Fin.rev_lt_rev.2 (hlt h))]
  · exact absurd h (PlanarMatching.petalPlace_lt a (.inl hj)).not_gt

end Canon.BHMVPlanar

end
