import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Generators
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Twists of the standard surface along planar circles

An annulus of the plane about consecutive holes, turned by whole turns that fade out across it,
lifts to a diffeomorphism of the upper sheet and so of the surface, the Dehn twists along the
circle in the middle.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ} {i j : ℕ}

/-- The centre of the annulus about the holes from the `i`-th to before the `j`-th. -/
def centreBetween (i j : ℕ) : ℝ := 3 * ((i : ℝ) + j + 1) / 2

/-- The inner radius of the annulus. -/
def innerRadius (i j : ℕ) : ℝ := centreBetween i j - 3 * i - 7 / 4

/-- The outer radius of the annulus. -/
def outerRadius (i j : ℕ) : ℝ := centreBetween i j - 3 * i - 5 / 4

/-- The squared distance from the centre of the annulus. -/
def sqDist (i j : ℕ) (w : ℝ × ℝ) : ℝ := (w.1 - centreBetween i j) ^ 2 + w.2 ^ 2

/-- The angle by which a point turns. -/
def angle (i j : ℕ) (n : ℤ) (w : ℝ × ℝ) : ℝ :=
  2 * Real.pi * n * Real.smoothTransition
    ((sqDist i j w - innerRadius i j ^ 2) / (outerRadius i j ^ 2 - innerRadius i j ^ 2))

/-- The turn of the plane about the centre of the annulus. -/
def turn (i j : ℕ) (n : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween i j + ((w.1 - centreBetween i j) * Real.cos (angle i j n w) -
      w.2 * Real.sin (angle i j n w)),
    (w.1 - centreBetween i j) * Real.sin (angle i j n w) + w.2 * Real.cos (angle i j n w))

/-- The turn is smooth. -/
theorem contDiff_turn (i j : ℕ) (n : ℤ) : ContDiff ℝ ∞ (turn i j n) := by
  have : ContDiff ℝ ∞ (angle i j n) := by
    unfold angle sqDist
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  unfold turn; fun_prop

/-- The turn keeps the distance from the centre. -/
theorem sqDist_turn (n : ℤ) (w : ℝ × ℝ) : sqDist i j (turn i j n w) = sqDist i j w := by
  simp only [sqDist, turn, add_sub_cancel_left]
  linear_combination (((w.1 - centreBetween i j) ^ 2 + w.2 ^ 2)) *
    Real.sin_sq_add_cos_sq (angle i j n w)

/-- Turning by `n` and then by `-n` does nothing. -/
theorem turn_neg_turn (n : ℤ) (w : ℝ × ℝ) : turn i j (-n) (turn i j n w) = w := by
  have e : angle i j (-n) (turn i j n w) = -angle i j n w := by
    simp only [angle, sqDist_turn]; push_cast; ring
  ext
  · simp only [turn, add_sub_cancel_left] at e ⊢
    rw [e, Real.cos_neg, Real.sin_neg]
    linear_combination (w.1 - centreBetween i j) * Real.sin_sq_add_cos_sq (angle i j n w)
  · simp only [turn, add_sub_cancel_left] at e ⊢
    rw [e, Real.cos_neg, Real.sin_neg]
    linear_combination w.2 * Real.sin_sq_add_cos_sq (angle i j n w)

/-- The radii of the annulus. -/
theorem radius_lt (h : i < j) :
    0 < innerRadius i j ∧ innerRadius i j < outerRadius i j := by
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  constructor <;> simp only [innerRadius, outerRadius, centreBetween] <;> linarith

/-- Off the open annulus the turn does nothing. -/
theorem turn_eq_self (h : i < j) (n : ℤ) {w : ℝ × ℝ}
    (hw : sqDist i j w ≤ innerRadius i j ^ 2 ∨ outerRadius i j ^ 2 ≤ sqDist i j w) :
    turn i j n w = w := by
  obtain ⟨h0, h1⟩ := radius_lt h
  have hd : 0 < outerRadius i j ^ 2 - innerRadius i j ^ 2 := by nlinarith
  have ha : Real.cos (angle i j n w) = 1 ∧ Real.sin (angle i j n w) = 0 := by
    rcases hw with hw | hw
    · rw [angle, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
      simp
    · rw [angle, Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith)), mul_one,
        show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      refine ⟨Real.cos_int_mul_two_pi n, ?_⟩
      have := Real.sin_int_mul_pi (2 * n)
      rw [← this]; push_cast; ring_nf
  ext <;> simp [turn, ha.1, ha.2]

/-- A point of a circle is at distance more than one from a point far off the circle. -/
theorem one_lt_of_far {r u d : ℝ} (hu0 : -r ≤ u) (hu1 : u ≤ r)
    (h : 5 / 4 ≤ r - |d| ∨ 5 / 4 ≤ |d| - r) : 1 < r ^ 2 - 2 * u * d + d ^ 2 := by
  have hud : u * d ≤ r * |d| := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]; nlinarith
    · rw [abs_of_nonpos hd]; nlinarith
  have h2 : 1 < (r - |d|) ^ 2 := by rcases h with h | h <;> nlinarith
  nlinarith [sq_abs d]

/-- The closed annulus lies inside the planar domain, away from the boundary circles. -/
theorem profile_pos_of_annulus (h : i < j) (hj : j ≤ g) {w : ℝ × ℝ}
    (h₀ : innerRadius i j ^ 2 ≤ sqDist i j w) (h₁ : sqDist i j w ≤ outerRadius i j ^ 2) :
    0 < profile g !₂[w.1, w.2, 0] := by
  obtain ⟨hr0, hr1⟩ := radius_lt h
  have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
  set m := centreBetween i j with hm
  have hm' : m = 3 * ((i : ℝ) + j + 1) / 2 := rfl
  simp only [innerRadius, outerRadius, ← hm] at h₀ h₁ hr0 hr1
  unfold sqDist at h₀ h₁
  rw [← hm] at h₀ h₁
  set u := w.1 - m with hu
  set r := √(u ^ 2 + w.2 ^ 2) with hr
  have hrr : r ^ 2 = u ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hrl : m - 3 * i - 7 / 4 ≤ r := Real.le_sqrt_of_sq_le h₀
  have hru : r ≤ m - 3 * i - 5 / 4 := (Real.sqrt_le_left (by linarith)).2 h₁
  have hur : |u| ≤ r := by rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨hu0, hu1⟩ := abs_le.1 hur
  refine profile_pos_iff.2 fun k => ?_
  cases k with
  | none =>
    simp [factor]
    have hm0 : 0 ≤ m := by rw [hm']; positivity
    have hlt : r + m < 3 * g + 2 := by linarith
    nlinarith
  | some k =>
    simp [factor]
    set d : ℝ := 3 * (((k : ℕ) : ℝ) + 1) - m with hd
    have e : (w.1 - 3 * (((k : ℕ) : ℝ) + 1)) ^ 2 + w.2 ^ 2 = r ^ 2 - 2 * u * d + d ^ 2 := by
      rw [hrr, hu, hd]; ring
    rw [e]
    refine one_lt_of_far hu0 hu1 ?_
    rcases Nat.lt_or_ge (k : ℕ) i with hk | hk
    · have : ((k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hk
      exact Or.inr (le_trans (by linarith) (sub_le_sub_right (neg_le_abs d) r))
    rcases Nat.lt_or_ge (k : ℕ) j with hk' | hk'
    · have h1 : ((k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hk'
      have h2 : (i : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
      exact Or.inl (by rw [le_sub_comm, abs_le]; constructor <;> linarith)
    · have : (j : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk'
      exact Or.inr (le_trans (by linarith) (sub_le_sub_right (le_abs_self d) r))

open scoped Classical in
variable (g) in
/-- The twist of the surface on the upper sheet. -/
def twistMap (i j : ℕ) (n : ℤ) (p : Surface g) : Surface g :=
  if 0 < incl p 2 then lift g true (turn i j n (plane p)) else p

/-- Turned points of the upper sheet stay over the open planar domain. -/
theorem profile_turn_pos (h : i < j) (hj : j ≤ g) (n : ℤ) {p : Surface g} (hp : 0 < incl p 2) :
    0 < profile g !₂[(turn i j n (plane p)).1, (turn i j n (plane p)).2, 0] := by
  by_cases hw : sqDist i j (plane p) ≤ innerRadius i j ^ 2 ∨
      outerRadius i j ^ 2 ≤ sqDist i j (plane p)
  · rw [turn_eq_self h n hw, profile_congr (q' := incl p) (by simp [plane]) (by simp [plane]),
      ← sq_height p]
    positivity
  · rw [not_or, not_le, not_le] at hw
    exact profile_pos_of_annulus h hj (by rw [sqDist_turn]; exact hw.1.le)
      (by rw [sqDist_turn]; exact hw.2.le)

/-- Turned points of the upper sheet stay in the planar region. -/
theorem inRegion_turn (h : i < j) (hj : j ≤ g) (n : ℤ) {p : Surface g} (hp : 0 < incl p 2) :
    InRegion g (turn i j n (plane p)) :=
  fun k => (profile_pos_iff.1 (profile_turn_pos h hj n hp) k).le

/-- Off the upper open annulus the twist does nothing. -/
theorem twistMap_eq_self (h : i < j) (n : ℤ) {p : Surface g}
    (hp : incl p 2 ≤ 0 ∨ sqDist i j (plane p) ≤ innerRadius i j ^ 2 ∨
      outerRadius i j ^ 2 ≤ sqDist i j (plane p)) : twistMap g i j n p = p := by
  unfold twistMap
  split_ifs with hz
  · rw [turn_eq_self h n (hp.resolve_left (not_le.2 hz))]
    exact lift_plane (by simp [sign, hz.le])
  · rfl

/-- The twist by `-n` undoes that by `n`. -/
theorem twistMap_neg_twistMap (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    twistMap g i j (-n) (twistMap g i j n p) = p := by
  by_cases hz : 0 < incl p 2
  · have hr := inRegion_turn h hj n hz
    have hpos := profile_turn_pos h hj n hz
    simp only [twistMap, hz, if_true]
    have he : incl (lift g true (turn i j n (plane p))) 2 =
        √(profile g !₂[(turn i j n (plane p)).1, (turn i j n (plane p)).2, 0]) := by
      simp [incl_lift true hr, sign]
    have hpl : plane (lift g true (turn i j n (plane p))) = turn i j n (plane p) := by
      rw [plane, incl_lift true hr]; simp
    rw [if_pos (he ▸ Real.sqrt_pos.2 hpos), hpl, turn_neg_turn]
    exact lift_plane (by simp [sign, hz.le])
  · simp [twistMap, hz]

/-- The twist is smooth. -/
theorem contMDiff_twistMap (h : i < j) (hj : j ≤ g) (n : ℤ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (twistMap g i j n) := by
  refine contMDiff_of_incl fun p => ?_
  have hc : Continuous (incl : Surface g → Space) := isEmbedding_incl.continuous
  by_cases hz : 0 < incl p 2
  · let F : Space → Space := fun q =>
      !₂[(turn i j n (q 0, q 1)).1, (turn i j n (q 0, q 1)).2,
        √(profile g !₂[(turn i j n (q 0, q 1)).1, (turn i j n (q 0, q 1)).2, 0])]
    have ht := contDiff_turn i j n
    have hπ : ContDiff ℝ ∞ fun q : Space => turn i j n (q 0, q 1) := ht.comp (by fun_prop)
    have hq : ContDiff ℝ ∞ fun q : Space =>
        (!₂[(turn i j n (q 0, q 1)).1, (turn i j n (q 0, q 1)).2, 0] : Space) := by
      refine contDiff_piLp' 2 fun k => ?_
      fin_cases k
      · simpa using hπ.fst
      · simpa using hπ.snd
      · simpa using contDiff_const
    have hF : ContDiffAt ℝ ∞ F (incl p) := by
      refine contDiffAt_piLp _ |>.2 fun k => ?_
      fin_cases k
      · simpa [F] using hπ.fst.contDiffAt
      · simpa [F] using hπ.snd.contDiffAt
      · simpa [F] using ((contDiff_profile g).comp hq).contDiffAt.sqrt
          (profile_turn_pos h hj n hz).ne'
    refine (ContMDiffAt.comp p hF.contMDiffAt (contMDiff_incl p)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (show Continuous fun q : Surface g => incl q 2 by
      fun_prop)).mem_nhds hz] with q hq
    simp only [Function.comp_apply, twistMap, if_pos (show 0 < incl q 2 from hq),
      incl_lift true (inRegion_turn h hj n hq)]
    ext k
    fin_cases k <;> simp [F, plane, sign]
  · let K : Set (Surface g) := {q | 0 ≤ incl q 2 ∧
      innerRadius i j ^ 2 ≤ sqDist i j (plane q) ∧ sqDist i j (plane q) ≤ outerRadius i j ^ 2}
    have hd : Continuous fun q : Surface g => sqDist i j (plane q) := by
      have := continuous_plane (g := g); unfold sqDist; fun_prop
    have hK : IsClosed K :=
      (isClosed_le continuous_const (show Continuous fun q : Surface g => incl q 2 by
        fun_prop)).inter ((isClosed_le continuous_const hd).inter
          (isClosed_le hd continuous_const))
    have hpK : p ∉ K := fun ⟨h0, h1, h2⟩ => by
      have h3 := profile_pos_of_annulus h hj h1 h2
      rw [profile_congr (q' := incl p) (by simp [plane]) (by simp [plane]), ← sq_height p,
        le_antisymm (not_lt.1 hz) h0] at h3
      norm_num at h3
    refine (contMDiff_incl p).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with q hq
    refine congrArg incl (twistMap_eq_self h n ?_)
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hq ⟨hcon.1.le, hcon.2.1.le, hcon.2.2.le⟩

variable (g) in
/-- The twist as a diffeomorphism. -/
def twist (h : i < j) (hj : j ≤ g) (n : ℤ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toFun := twistMap g i j n
  invFun := twistMap g i j (-n)
  left_inv := twistMap_neg_twistMap h hj n
  right_inv p := by simpa using twistMap_neg_twistMap h hj (-n) p
  contMDiff_toFun := contMDiff_twistMap h hj n
  contMDiff_invFun := contMDiff_twistMap h hj (-n)

/-- The surface is connected. -/
instance : PathConnectedSpace (Surface g) where
  nonempty := ⟨base g⟩
  joined p q := by
    have h : ∀ p : Surface g, Joined (base g) p := fun p => by
      obtain ⟨m, hm⟩ : ∃ m, p ∈ quarter g m := by
        refine ⟨(decide (0 ≤ incl p 1), decide (0 ≤ incl p 2)), ?_⟩
        by_cases h1 : 0 ≤ incl p 1 <;> by_cases h2 : 0 ≤ incl p 2 <;>
          simp [quarter, sign, h1, h2] <;> simp only [not_le] at * <;> (try constructor) <;>
          linarith
      exact (joinedIn_base hm).joined
    exact (h p).symm.trans (h q)

/-- A diffeomorphism of the surface that is the identity near the base point preserves
orientations. -/
theorem isOrientationPreserving_of_eventuallyEq_id (o : ManifoldOrientation (𝓡 2) (Surface g))
    (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hφ : ⇑φ =ᶠ[𝓝 (base g)] id) :
    IsOrientationPreserving o o φ := fun p =>
  PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (φ.contMDiff.of_le (by simp)) y)
    (fun y _ => bijective_differential (φ.isLocalDiffeomorph y) (by simp))
    (mem_univ (base g)) ((preservesOrientationAt_id (base g)).congr hφ) (mem_univ p)

/-- The twist is the identity near the base point. -/
theorem twist_eventuallyEq_id (h : i < j) (hj : j ≤ g) (n : ℤ) :
    ⇑(twist g h hj n) =ᶠ[𝓝 (base g)] id := by
  have hd : Continuous fun q : Surface g => sqDist i j (plane q) := by
    have := continuous_plane (g := g); unfold sqDist; fun_prop
  have h0 : outerRadius i j ^ 2 < sqDist i j (plane (base g)) := by
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
    obtain ⟨hr0, hr1⟩ := radius_lt h
    have : outerRadius i j < centreBetween i j + (3 * (g : ℝ) + 2) := by
      simp only [outerRadius]; linarith [Nat.cast_nonneg (α := ℝ) i]
    simp [sqDist, plane]
    nlinarith
  filter_upwards [hd.continuousAt.eventually (eventually_gt_nhds h0)] with q hq
  exact twistMap_eq_self h n (Or.inr (Or.inr hq.le))

end Canon.StandardSurface

end
