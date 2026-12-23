import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squares flattened round their centres

An embedded square with centre at the origin of space is changed inside a small ball so that at
the centre its differential is a given frame: the frames of a path from that one to the
differential of the square are put into shells, which grow so slowly that the new map still does
not bring points together. This is done on the double cone round the vertical axis of the square
in which the legs of a coupon run, and uniformly in a compact family of squares.

## Main definitions

* `Canon.Skein.RibbonLevel.ShellData`: a family of squares with paths of frames at their centres.
* `Canon.Skein.RibbonLevel.ShellData.map`: the flattened squares.

## Main statements

* `Canon.Skein.RibbonLevel.ShellData.exists_isFine`
-/

noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Canon.Skein.RibbonLevel

/-- The linear map of a frame. -/
def frameMap (f : Point × Point) (q : ℝ × ℝ) : Point := q.1 • f.1 + q.2 • f.2

lemma norm_frameMap_le (f : Point × Point) (q : ℝ × ℝ) : ‖frameMap f q‖ ≤ 2 * ‖f‖ * ‖q‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  nlinarith [norm_fst_le q, norm_snd_le q, norm_fst_le f, norm_snd_le f, norm_nonneg q.1,
    norm_nonneg q.2, norm_nonneg f.1, norm_nonneg f.2, norm_nonneg q, norm_nonneg f]

lemma continuous_frameMap : Continuous fun p : (Point × Point) × (ℝ × ℝ) => frameMap p.1 p.2 := by
  unfold frameMap; fun_prop

lemma frameMap_ne_zero {f : Point × Point} (h : LinearIndependent ℝ ![f.1, f.2]) {q : ℝ × ℝ}
    (hq : q ≠ 0) : frameMap f q ≠ 0 := fun he =>
  hq (Prod.ext (LinearIndependent.pair_iff.1 h _ _ he).1 (LinearIndependent.pair_iff.1 h _ _ he).2)

lemma frameMap_sub (f : Point × Point) (q q' : ℝ × ℝ) :
    frameMap f (q - q') = frameMap f q - frameMap f q' := by
  simp only [frameMap, Prod.fst_sub, Prod.snd_sub, sub_smul]; abel

lemma frameMap_sub_left (f g : Point × Point) (q : ℝ × ℝ) :
    frameMap (f - g) q = frameMap f q - frameMap g q := by
  simp only [frameMap, Prod.fst_sub, Prod.snd_sub, smul_sub]; abel

/-- The shell of a height: `0` near zero and `1` from `ε` on, so slow that it changes little
when the height changes by a small multiple of itself. -/
def shellTime (δ ε y : ℝ) : ℝ :=
  if y = 0 then 0 else Real.smoothTransition (1 + δ * Real.log (y ^ 2 / ε ^ 2))

/-- The height from which the square is left as it is. -/
def shellBlend (ε y : ℝ) : ℝ := Real.smoothTransition (y ^ 2 / ε ^ 2 - 1)

section Profile

variable {δ ε y : ℝ}

lemma shellTime_mem : shellTime δ ε y ∈ Icc (0 : ℝ) 1 := by
  unfold shellTime
  split_ifs
  · simp
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma shellTime_eq_one (hδ : 0 < δ) (hε : 0 < ε) (h : ε ^ 2 ≤ y ^ 2) : shellTime δ ε y = 1 := by
  have hy : y ≠ 0 := fun h0 => by simp [h0] at h; exact hε.ne' h
  rw [shellTime, if_neg hy]
  refine Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right ?_)
  exact mul_nonneg hδ.le (Real.log_nonneg ((one_le_div (pow_pos hε 2)).2 h))

lemma shellTime_eventually_eq_zero (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : ℝ), shellTime δ ε z = 0 := by
  have hr : 0 < ε * Real.exp (-1 / δ) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with z hz
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [shellTime]
  rw [shellTime, if_neg hz0]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : z ^ 2 / ε ^ 2 ≤ Real.exp (-1 / δ) := by
    rw [div_le_iff₀ (pow_pos hε 2), ← sq_abs z]
    have he : Real.exp (-1 / δ) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by norm_num) hδ.le)
    nlinarith [abs_nonneg z, Real.exp_pos (-1 / δ), mul_pos hε hr]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
  rw [show δ * (-1 / δ) = -1 by field_simp] at h3
  linarith

lemma shellBlend_eq_zero (hε : 0 < ε) (h : y ^ 2 ≤ ε ^ 2) : shellBlend ε y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_one (pow_pos hε 2)).2 h])

lemma shellBlend_eq_one (hε : 0 < ε) (h : 2 * ε ^ 2 ≤ y ^ 2) : shellBlend ε y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ (pow_pos hε 2)).2 h])

lemma exists_lipschitz_smoothTransition :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x - y| := by
  obtain ⟨K, hK⟩ := ((Real.smoothTransition.contDiff (n := 1)).contDiffOn (s := Icc (0 : ℝ) 1))
    |>.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K + 1, by positivity, fun x y => ?_⟩
  rw [← Real.smoothTransition.projIcc (x := x), ← Real.smoothTransition.projIcc (x := y)]
  have h := hK.dist_le_mul _ (projIcc (0 : ℝ) 1 zero_le_one x).2 _
    (projIcc (0 : ℝ) 1 zero_le_one y).2
  rw [Real.dist_eq, Real.dist_eq] at h
  refine h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (abs_nonneg _) (by positivity))
  exact abs_projIcc_sub_projIcc zero_le_one

/-- Between two heights on one side, or on both, the shell changes at most in proportion to the
change relative to the smaller one. -/
lemma abs_shellTime_sub_mul_le {C : ℝ} (hC : 0 < C)
    (hφ : ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x - y|)
    (hδ : 0 < δ) (hε : 0 < ε) {y' : ℝ} (h : |y'| ≤ |y|) :
    |shellTime δ ε y - shellTime δ ε y'| * |y'| ≤ 2 * C * δ * |y - y'| := by
  rcases eq_or_ne y' 0 with rfl | hy'
  · simp only [abs_zero, mul_zero]; positivity
  have hy : y ≠ 0 := fun h0 =>
    hy' (abs_eq_zero.1 (le_antisymm (by simpa [h0] using h) (abs_nonneg _)))
  have hp : 0 < |y'| := abs_pos.2 hy'
  have hlog : |Real.log (y ^ 2 / ε ^ 2) - Real.log (y' ^ 2 / ε ^ 2)| ≤ 2 * (|y - y'| / |y'|) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      sub_sub_sub_cancel_right, Real.log_pow, Real.log_pow, ← Real.log_abs y, ← Real.log_abs y']
    have h0 : 0 ≤ Real.log |y| - Real.log |y'| := sub_nonneg.2 (Real.log_le_log hp h)
    have h1 : Real.log |y| - Real.log |y'| ≤ |y - y'| / |y'| := by
      rw [← Real.log_div (abs_ne_zero.2 hy) hp.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (abs_pos.2 hy) hp)).trans ?_
      rw [div_sub_one hp.ne']
      exact div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub _ _) hp.le
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg h0, abs_two]
    linarith
  simp only [shellTime, if_neg hy, if_neg hy']
  refine (mul_le_mul_of_nonneg_right (hφ _ _) hp.le).trans ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hδ]
  calc C * (δ * |Real.log (y ^ 2 / ε ^ 2) - Real.log (y' ^ 2 / ε ^ 2)|) * |y'|
      ≤ C * (δ * (2 * (|y - y'| / |y'|))) * |y'| := by gcongr
    _ = 2 * C * δ * |y - y'| := by field_simp

lemma abs_shellBlend_sub_le {C : ℝ}
    (hC : 0 < C) (hφ : ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x - y|)
    (hε : 0 < ε) {y' r : ℝ} (hy : |y| ≤ r) (hy' : |y'| ≤ r) :
    |shellBlend ε y - shellBlend ε y'| ≤ 2 * C * r / ε ^ 2 * |y - y'| := by
  refine (hφ _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos (pow_pos hε 2), sq_sub_sq, abs_mul]
  calc C * (|y + y'| * |y - y'| / ε ^ 2) ≤ C * ((2 * r) * |y - y'| / ε ^ 2) := by
        gcongr
        exact (abs_add_le y y').trans (by linarith)
    _ = 2 * C * r / ε ^ 2 * |y - y'| := by ring

lemma contDiff_shellTime (hδ : 0 < δ) (hε : 0 < ε) : ContDiff ℝ 1 (shellTime δ ε) :=
  contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact contDiffAt_const.congr_of_eventuallyEq (shellTime_eventually_eq_zero hδ hε)
    · refine ContDiffAt.congr_of_eventuallyEq ?_
        ((eventually_ne_nhds hy).mono fun z hz => if_neg hz)
      refine (Real.smoothTransition.contDiff.contDiffAt).comp y ?_
      refine contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.log ?_ ?_))
      · exact ((contDiffAt_id.pow 2).div_const _)
      · exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hε.ne')

lemma contDiff_shellBlend : ContDiff ℝ 1 (shellBlend ε) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).div_const _).sub contDiff_const)

end Profile

/-- The double cone in the square round the origin in which the legs of a coupon run. -/
def legCone : Set (ℝ × ℝ) :=
  {q | q ∈ Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2) ∧ |q.1| ≤ 2 * |q.2|}

lemma norm_le_of_mem_legCone {q : ℝ × ℝ} (hq : q ∈ legCone) : ‖q‖ ≤ 2 * |q.2| :=
  max_le hq.2 (by rw [Real.norm_eq_abs]; linarith [abs_nonneg q.2])

/-- A family of embedded squares with the origin as centre, and for each a path of frames to its
differential there. -/
structure ShellData (A : Type*) [TopologicalSpace A] where
  /-- The squares. -/
  square : A → ℝ × ℝ → Point
  /-- Their differentials. -/
  squareDeriv : A → ℝ × ℝ → ℝ × ℝ →L[ℝ] Point
  /-- The paths of frames. -/
  frame : A → ℝ → Point × Point
  /-- Their derivatives. -/
  frameDeriv : A → ℝ → Point × Point
  hasFDerivAt_square : ∀ a q, HasFDerivAt (square a) (squareDeriv a q) q
  continuous_square : Continuous fun p : A × (ℝ × ℝ) => square p.1 p.2
  continuous_squareDeriv : Continuous fun p : A × (ℝ × ℝ) => squareDeriv p.1 p.2
  square_zero : ∀ a, square a 0 = 0
  injOn_square : ∀ a, InjOn (square a) (Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2))
  injective_squareDeriv : ∀ a, ∀ q ∈ Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2),
    Function.Injective (squareDeriv a q)
  hasDerivAt_frame : ∀ a ρ, HasDerivAt (frame a) (frameDeriv a ρ) ρ
  continuous_frame : Continuous fun p : A × ℝ => frame p.1 p.2
  continuous_frameDeriv : Continuous fun p : A × ℝ => frameDeriv p.1 p.2
  independent_frame : ∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![(frame a ρ).1, (frame a ρ).2]
  frame_one : ∀ a, frame a 1 = (squareDeriv a 0 (1, 0), squareDeriv a 0 (0, 1))

namespace ShellData

variable {A : Type*} [TopologicalSpace A] (S : ShellData A)

/-- What the square differs by from its differential at the centre. -/
def rest (a : A) (q : ℝ × ℝ) : Point := S.square a q - frameMap (S.frame a 1) q

/-- The square with the shells of frames round its centre. -/
def map (δ ε : ℝ) (a : A) (q : ℝ × ℝ) : Point :=
  frameMap (S.frame a (shellTime δ ε q.2)) q + shellBlend ε q.2 • S.rest a q

/-- The differential of the square with shells, along a vector. -/
def mapDeriv (δ ε : ℝ) (a : A) (q v : ℝ × ℝ) : Point :=
  frameMap (S.frame a (shellTime δ ε q.2)) v +
    (v.2 * deriv (shellTime δ ε) q.2) • frameMap (S.frameDeriv a (shellTime δ ε q.2)) q +
    ((v.2 * deriv (shellBlend ε) q.2) • S.rest a q +
      shellBlend ε q.2 • (S.squareDeriv a q v - frameMap (S.frame a 1) v))

lemma squareDeriv_zero_apply (a : A) (v : ℝ × ℝ) :
    S.squareDeriv a 0 v = frameMap (S.frame a 1) v := by
  rw [S.frame_one]
  conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) by ext <;> simp]
  rw [map_add, map_smul, map_smul]
  rfl

variable {δ ε : ℝ}

lemma map_zero (a : A) : S.map δ ε a 0 = 0 := by simp [map, rest, frameMap, S.square_zero]

lemma map_eq_square (hδ : 0 < δ) (hε : 0 < ε) {a : A} {q : ℝ × ℝ} (h : 2 * ε ^ 2 ≤ q.2 ^ 2) :
    S.map δ ε a q = S.square a q := by
  rw [map, shellTime_eq_one hδ hε (by nlinarith), shellBlend_eq_one hε h, one_smul, rest]
  abel

lemma mapDeriv_zero (hδ : 0 < δ) (hε : 0 < ε) (a : A) (v : ℝ × ℝ) :
    S.mapDeriv δ ε a 0 v = frameMap (S.frame a 0) v := by
  have h := shellBlend_eq_zero (y := (0 : ℝ)) hε (by nlinarith)
  have h' : deriv (shellTime δ ε) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (shellTime_eventually_eq_zero hδ hε)]
    simp
  simp [mapDeriv, shellTime, h, h', rest, S.square_zero, frameMap]

lemma mapDeriv_eq_square (hδ : 0 < δ) (hε : 0 < ε) {a : A} {q : ℝ × ℝ}
    (h : 2 * ε ^ 2 < q.2 ^ 2) (v : ℝ × ℝ) : S.mapDeriv δ ε a q v = S.squareDeriv a q v := by
  have hnear : ∀ᶠ y in 𝓝 q.2, 2 * ε ^ 2 < y ^ 2 :=
    (continuous_pow 2).continuousAt.eventually (Ioi_mem_nhds h)
  have h1 : deriv (shellTime δ ε) q.2 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      (hnear.mono fun y hy => shellTime_eq_one hδ hε (by nlinarith))]
    simp
  have h2 : deriv (shellBlend ε) q.2 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      (hnear.mono fun y hy => shellBlend_eq_one hε hy.le)]
    simp
  rw [mapDeriv, h1, h2, shellBlend_eq_one hε h.le,
    shellTime_eq_one hδ hε (show ε ^ 2 ≤ q.2 ^ 2 by nlinarith)]
  simp

lemma hasDerivAt_rest {a : A} {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hc : HasDerivAt c v t) :
    HasDerivAt (fun u => S.rest a (c u))
      (S.squareDeriv a (c t) v - frameMap (S.frame a 1) v) t := by
  refine ((S.hasFDerivAt_square a (c t)).comp_hasDerivAt t hc).sub ?_
  have h1 : HasDerivAt (fun u => (c u).1) v.1 t := hc.fst
  have h2 : HasDerivAt (fun u => (c u).2) v.2 t := hc.snd
  exact (h1.smul_const _).add (h2.smul_const _)

lemma hasDerivAt_map (hδ : 0 < δ) (hε : 0 < ε) {a : A} {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c v t) :
    HasDerivAt (fun u => S.map δ ε a (c u)) (S.mapDeriv δ ε a (c t) v) t := by
  have h1 : HasDerivAt (fun u => (c u).1) v.1 t := hc.fst
  have h2 : HasDerivAt (fun u => (c u).2) v.2 t := hc.snd
  have hθ := ((contDiff_shellTime hδ hε).differentiable one_ne_zero (c t).2).hasDerivAt.comp t h2
  have hχ := ((contDiff_shellBlend (ε := ε)).differentiable one_ne_zero (c t).2).hasDerivAt.comp
    t h2
  have hR := (S.hasDerivAt_frame a (shellTime δ ε (c t).2)).scomp t hθ
  have hRq := (h1.smul hR.fst).add (h2.smul hR.snd)
  refine (hRq.add (hχ.smul (S.hasDerivAt_rest (a := a) hc))).congr_deriv ?_
  simp only [mapDeriv, frameMap, Function.comp_apply, Prod.smul_fst, Prod.smul_snd, smul_add,
    smul_smul]
  module

lemma continuous_rest : Continuous fun p : A × (ℝ × ℝ) => S.rest p.1 p.2 :=
  S.continuous_square.sub (continuous_frameMap.comp ((S.continuous_frame.comp
    (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))

lemma continuous_map (hδ : 0 < δ) (hε : 0 < ε) :
    Continuous fun p : A × (ℝ × ℝ) => S.map δ ε p.1 p.2 :=
  (continuous_frameMap.comp ((S.continuous_frame.comp (continuous_fst.prodMk
    ((contDiff_shellTime hδ hε).continuous.comp continuous_snd.snd))).prodMk continuous_snd)).add
    (((contDiff_shellBlend).continuous.comp continuous_snd.snd).smul S.continuous_rest)

lemma continuous_mapDeriv (hδ : 0 < δ) (hε : 0 < ε) :
    Continuous fun p : (A × (ℝ × ℝ)) × (ℝ × ℝ) => S.mapDeriv δ ε p.1.1 p.1.2 p.2 := by
  have hθ := (contDiff_shellTime hδ hε).continuous
  have hθ' := (contDiff_shellTime hδ hε).continuous_deriv le_rfl
  have hχ := (contDiff_shellBlend (ε := ε)).continuous
  have hχ' := (contDiff_shellBlend (ε := ε)).continuous_deriv le_rfl
  have hR := S.continuous_frame
  have hR' := S.continuous_frameDeriv
  have hD := S.continuous_squareDeriv
  have hr := S.continuous_rest
  unfold mapDeriv frameMap
  fun_prop

/-- The shells are so small and slow that the square with shells is embedded on the cone of the
legs and differs from the square only in a small ball. -/
structure IsFine (δ ε r : ℝ) : Prop where
  delta_pos : 0 < δ
  eps_pos : 0 < ε
  injOn : ∀ a, InjOn (S.map δ ε a) legCone
  mapDeriv_ne_zero : ∀ a, ∀ q ∈ Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2),
    |q.1| < 2 * |q.2| ∨ q = 0 → ∀ v, v ≠ 0 → S.mapDeriv δ ε a q v ≠ 0
  eq_or_lt : ∀ a, ∀ q ∈ legCone, S.map δ ε a q = S.square a q ∨ ‖S.map δ ε a q‖ < r
  eps_lt : 2 * ε ^ 2 < 1 / 4

variable [CompactSpace A]

lemma exists_frame_bounds : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ a, ∀ ρ ∈ Icc (0 : ℝ) 1,
    (∀ q, m * ‖q‖ ≤ ‖frameMap (S.frame a ρ) q‖) ∧ ‖S.frame a ρ‖ ≤ M ∧
      ‖S.frameDeriv a ρ‖ ≤ M := by
  have hK : IsCompact ((univ : Set A) ×ˢ Icc (0 : ℝ) 1) := isCompact_univ.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn S.continuous_frame.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn S.continuous_frameDeriv.continuousOn
  have hKs : IsCompact (((univ : Set A) ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : ℝ × ℝ) 1) :=
    hK.prod (isCompact_sphere _ _)
  let g : (A × ℝ) × (ℝ × ℝ) → ℝ := fun p => ‖frameMap (S.frame p.1.1 p.1.2) p.2‖
  have hg : Continuous g := (continuous_frameMap.comp
    ((S.continuous_frame.comp continuous_fst).prodMk continuous_snd)).norm
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ p ∈ ((univ : Set A) ×ˢ Icc (0 : ℝ) 1) ×ˢ
      Metric.sphere (0 : ℝ × ℝ) 1, m ≤ g p := by
    rcases (((univ : Set A) ×ˢ Icc (0 : ℝ) 1) ×ˢ
      Metric.sphere (0 : ℝ × ℝ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by simp [h] at hp⟩
    obtain ⟨p, hp, hmin⟩ := hKs.exists_isMinOn h hg.continuousOn
    refine ⟨g p, norm_pos_iff.2 (frameMap_ne_zero (S.independent_frame _ _ hp.1.2) ?_),
      fun p' hp' => hmin hp'⟩
    exact Metric.ne_of_mem_sphere hp.2 one_ne_zero
  refine ⟨m, max (max M₁ M₂) 1, hm, lt_max_of_lt_right one_pos, fun a ρ hρ => ⟨fun q => ?_,
    (hM₁ (a, ρ) ⟨mem_univ _, hρ⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hM₂ (a, ρ) ⟨mem_univ _, hρ⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have h := hmle ((a, ρ), ‖q‖⁻¹ • q) ⟨⟨mem_univ _, hρ⟩, by simp [norm_smul, hq]⟩
  have e : frameMap (S.frame a ρ) (‖q‖⁻¹ • q) = ‖q‖⁻¹ • frameMap (S.frame a ρ) q := by
    simp [frameMap, smul_add, smul_smul]
  simp only [g, e, norm_smul, norm_inv, norm_norm] at h
  rwa [← le_div_iff₀ (norm_pos_iff.2 hq), div_eq_inv_mul]

lemma exists_rest_lipschitz {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a, ∀ q q' : ℝ × ℝ, ‖q‖ ≤ r → ‖q'‖ ≤ r →
      ‖S.rest a q - S.rest a q'‖ ≤ η * ‖q - q'‖ := by
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ a, a ∈ (univ : Set A) →
      ‖S.squareDeriv a q - S.squareDeriv a 0‖ < η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × A =>
        ‖S.squareDeriv z.2 z.1 - S.squareDeriv z.2 0‖ := by
      have := S.continuous_squareDeriv
      fun_prop
    exact (hc.continuousAt (x := (0, a))).eventually (Iio_mem_nhds (by simpa using hη))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨r, hr, fun a q q' hq hq' => ?_⟩
  have h := (convex_closedBall (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := S.squareDeriv a 0) (fun x _ => (S.hasFDerivAt_square a x).hasFDerivWithinAt)
    (fun x hx => (hball hx a (mem_univ _)).le) (mem_closedBall_zero_iff.2 hq')
    (mem_closedBall_zero_iff.2 hq)
  rw [S.squareDeriv_zero_apply, frameMap_sub] at h
  simpa [rest, sub_sub_sub_comm] using h

lemma exists_square_bound : ∃ κ > 0, ∀ a, ∀ q ∈ Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2),
    κ * ‖q‖ ≤ ‖S.square a q‖ := by
  obtain ⟨m, M, hm, -, hmM⟩ := S.exists_frame_bounds
  obtain ⟨r, hr, hlip⟩ := S.exists_rest_lipschitz (half_pos hm)
  have hnear : ∀ a q, ‖q‖ ≤ r → m / 2 * ‖q‖ ≤ ‖S.square a q‖ := fun a q hq => by
    have h1 := (hmM a 1 ⟨zero_le_one, le_rfl⟩).1 q
    have h2 := hlip a q 0 hq (by simpa using hr.le)
    simp only [rest, S.square_zero, frameMap, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero,
      sub_zero] at h2 h1
    have := norm_le_norm_add_norm_sub' (q.1 • (S.frame a 1).1 + q.2 • (S.frame a 1).2)
      (S.square a q)
    rw [norm_sub_rev] at this
    linarith
  let Q := Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2) ∩ {q | r ≤ ‖q‖}
  have hQ : IsCompact ((univ : Set A) ×ˢ Q) :=
    isCompact_univ.prod (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_norm))
  obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ p ∈ (univ : Set A) ×ˢ Q, c ≤ ‖S.square p.1 p.2‖ := by
    rcases ((univ : Set A) ×ˢ Q).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by simp [h] at hp⟩
    obtain ⟨p, hp, hmin⟩ := hQ.exists_isMinOn h S.continuous_square.norm.continuousOn
    refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun p' hp' => hmin hp'⟩
    have := S.injOn_square p.1 hp.2.1 (x₂ := 0)
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      (h0.trans (S.square_zero _).symm)
    exact absurd hp.2.2 (by simp [this, hr])
  refine ⟨min (m / 2) (2 * c), lt_min (half_pos hm) (by linarith), fun a q hq => ?_⟩
  rcases le_total ‖q‖ r with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hnear a q h)
  · have hq1 : ‖q‖ ≤ 1 / 2 := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      rw [Prod.norm_def]
      exact max_le (abs_le.2 ⟨by linarith, h3⟩) (abs_le.2 ⟨by linarith, h4⟩)
    calc min (m / 2) (2 * c) * ‖q‖ ≤ 2 * c * (1 / 2) :=
          mul_le_mul (min_le_right _ _) hq1 (norm_nonneg _) (by linarith)
      _ = c := by ring
      _ ≤ _ := hcle (a, q) ⟨mem_univ _, hq, h⟩

omit [CompactSpace A] in
/-- No two points of the small cone are brought together by small slow shells. -/
lemma le_norm_map_sub {C m M η K ρ : ℝ} (hC : 0 < C)
    (hφ : ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x - y|)
    (hmM : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, (∀ q, m * ‖q‖ ≤ ‖frameMap (S.frame a τ) q‖) ∧
      ‖S.frame a τ‖ ≤ M ∧ ‖S.frameDeriv a τ‖ ≤ M)
    (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε) (hη : 0 < η) (hK : 0 < K) (hKε : K * ε ≤ ρ)
    (hlip : ∀ a, ∀ q q' : ℝ × ℝ, ‖q‖ ≤ ρ → ‖q'‖ ≤ ρ →
      ‖S.rest a q - S.rest a q'‖ ≤ η * ‖q - q'‖)
    (hrest : ∀ a q, ‖q‖ ≤ K * ε → ‖S.rest a q‖ ≤ η * ‖q‖)
    (hδle : 8 * M * C * δ ≤ m / 4) (hηle : η * (1 + 2 * C * K ^ 2) ≤ m / 4)
    {a : A} {q q' : ℝ × ℝ} (hc : |q.1| ≤ 2 * |q.2|) (hc' : |q'.1| ≤ 2 * |q'.2|)
    (hq : ‖q‖ ≤ K * ε) (hq' : ‖q'‖ ≤ K * ε) :
    m / 2 * ‖q - q'‖ ≤ ‖S.map δ ε a q - S.map δ ε a q'‖ := by
  wlog hle : |q'.2| ≤ |q.2| generalizing q q' with H
  · rw [norm_sub_rev q, norm_sub_rev (S.map δ ε a q)]
    exact H hc' hc hq' hq (le_of_not_ge hle)
  set d := ‖q - q'‖
  have hd2 : |q.2 - q'.2| ≤ d := norm_snd_le (q - q')
  have hmain := (hmM a (shellTime δ ε q.2) shellTime_mem).1 (q - q')
  -- the turning of the frame
  have hturn : ‖frameMap (S.frame a (shellTime δ ε q.2) - S.frame a (shellTime δ ε q'.2)) q'‖ ≤
      8 * M * C * δ * d := by
    refine (norm_frameMap_le _ _).trans ?_
    have hmv : ‖S.frame a (shellTime δ ε q.2) - S.frame a (shellTime δ ε q'.2)‖ ≤
        M * |shellTime δ ε q.2 - shellTime δ ε q'.2| :=
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (S.hasDerivAt_frame a x).hasDerivWithinAt)
        (fun x hx => (hmM a x hx).2.2) shellTime_mem shellTime_mem
    have hn : ‖q'‖ ≤ 2 * |q'.2| :=
      max_le hc' (by rw [Real.norm_eq_abs]; linarith [abs_nonneg q'.2])
    calc 2 * ‖S.frame a (shellTime δ ε q.2) - S.frame a (shellTime δ ε q'.2)‖ * ‖q'‖
        ≤ 2 * (M * |shellTime δ ε q.2 - shellTime δ ε q'.2|) * (2 * |q'.2|) := by gcongr
      _ = 4 * M * (|shellTime δ ε q.2 - shellTime δ ε q'.2| * |q'.2|) := by ring
      _ ≤ 4 * M * (2 * C * δ * |q.2 - q'.2|) :=
          mul_le_mul_of_nonneg_left (abs_shellTime_sub_mul_le hC hφ hδ hε hle) (by positivity)
      _ ≤ 4 * M * (2 * C * δ * d) := by gcongr
      _ = 8 * M * C * δ * d := by ring
  -- the blending
  have hblend : ‖shellBlend ε q.2 • S.rest a q - shellBlend ε q'.2 • S.rest a q'‖ ≤
      η * (1 + 2 * C * K ^ 2) * d := by
    have h1 : ‖shellBlend ε q.2 • (S.rest a q - S.rest a q')‖ ≤ η * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by exact Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (hlip a q q' (hq.trans hKε) (hq'.trans hKε))
    have h2 : ‖(shellBlend ε q.2 - shellBlend ε q'.2) • S.rest a q'‖ ≤
        η * (2 * C * K ^ 2) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |shellBlend ε q.2 - shellBlend ε q'.2| * ‖S.rest a q'‖
          ≤ (2 * C * (K * ε) / ε ^ 2 * |q.2 - q'.2|) * (η * (K * ε)) :=
            mul_le_mul (abs_shellBlend_sub_le hC hφ hε ((norm_snd_le q).trans hq)
              ((norm_snd_le q').trans hq'))
              ((hrest a q' hq').trans (mul_le_mul_of_nonneg_left hq' hη.le)) (norm_nonneg _)
              (by positivity)
        _ = η * (2 * C * K ^ 2) * |q.2 - q'.2| := by field_simp
        _ ≤ η * (2 * C * K ^ 2) * d := by gcongr
    have := norm_add_le (shellBlend ε q.2 • (S.rest a q - S.rest a q'))
      ((shellBlend ε q.2 - shellBlend ε q'.2) • S.rest a q')
    rw [show shellBlend ε q.2 • (S.rest a q - S.rest a q') +
        (shellBlend ε q.2 - shellBlend ε q'.2) • S.rest a q' =
      shellBlend ε q.2 • S.rest a q - shellBlend ε q'.2 • S.rest a q' by module] at this
    linarith
  have e : S.map δ ε a q - S.map δ ε a q' = frameMap (S.frame a (shellTime δ ε q.2)) (q - q') +
      (frameMap (S.frame a (shellTime δ ε q.2) - S.frame a (shellTime δ ε q'.2)) q' +
        (shellBlend ε q.2 • S.rest a q - shellBlend ε q'.2 • S.rest a q')) := by
    rw [frameMap_sub, frameMap_sub_left]; simp only [map]; abel
  rw [e]
  have hd : 0 ≤ d := norm_nonneg _
  generalize frameMap (S.frame a (shellTime δ ε q.2)) (q - q') = u at hmain ⊢
  generalize frameMap (S.frame a (shellTime δ ε q.2) - S.frame a (shellTime δ ε q'.2)) q' = v
    at hturn ⊢
  generalize shellBlend ε q.2 • S.rest a q - shellBlend ε q'.2 • S.rest a q' = w at hblend ⊢
  have h1 := norm_sub_le (u + (v + w)) (v + w)
  rw [add_sub_cancel_right] at h1
  linarith [norm_add_le v w, mul_le_mul_of_nonneg_right hδle hd,
    mul_le_mul_of_nonneg_right hηle hd]

omit [CompactSpace A] in
/-- Where the shells bring no points together their differential kills no vector. -/
lemma mapDeriv_ne_zero_of_le {m R : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hε : 0 < ε) {a : A}
    (hlow : ∀ q q' : ℝ × ℝ, |q.1| ≤ 2 * |q.2| → |q'.1| ≤ 2 * |q'.2| → ‖q‖ ≤ R → ‖q'‖ ≤ R →
      m * ‖q - q'‖ ≤ ‖S.map δ ε a q - S.map δ ε a q'‖)
    {q v : ℝ × ℝ} (hcone : |q.1| < 2 * |q.2|) (hn : ‖q‖ < R) (hv : v ≠ 0) :
    S.mapDeriv δ ε a q v ≠ 0 := by
  have hc : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hd := S.hasDerivAt_map hδ hε (a := a) hc
  simp only [zero_smul, add_zero] at hd
  intro h0
  rw [h0] at hd
  have hlim : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) := by
    simpa using hc.continuousAt.tendsto
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), |(q + t • v).1| < 2 * |(q + t • v).2| :=
    hlim.eventually ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1|) (g := fun p => 2 * |p.2|)
      (by fun_prop) (by fun_prop)).mem_nhds hcone)
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖q + t • v‖ < R :=
    hlim.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hn)
  have hpos : 0 < m * ‖v‖ := mul_pos hm (norm_pos_iff.2 hv)
  have hsmallo := (hasDerivAt_iff_isLittleO.1 hd).def (half_pos hpos)
  obtain ⟨t, ⟨ht1, ht2, ht3⟩, hne⟩ := (((hev1.and (hev2.and hsmallo)).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).and self_mem_nhdsWithin).exists
  have h := hlow (q + t • v) q ht1.le hcone.le ht2.le hn.le
  simp only [zero_smul, add_zero, smul_zero, sub_zero, Real.norm_eq_abs] at ht3
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  have : 0 < |t| := abs_pos.2 hne
  nlinarith

omit [CompactSpace A] in
/-- The shells take points near the centre near it. -/
lemma norm_map_le {M η K : ℝ} (hM : 0 < M)
    (hmM : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, ‖S.frame a τ‖ ≤ M) (hε : 0 < ε) (hη : η ≤ 1 / 4)
    (hK : 4 ≤ K) (hrest : ∀ a q, ‖q‖ ≤ K * ε → ‖S.rest a q‖ ≤ η * ‖q‖) {a : A} {q : ℝ × ℝ}
    (hq : q ∈ legCone) (h2 : q.2 ^ 2 < 2 * ε ^ 2) :
    ‖q‖ ≤ 3 * ε ∧ ‖S.map δ ε a q‖ ≤ (6 * M + 1) * ε := by
  have hy : |q.2| ≤ 3 / 2 * ε := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have hn : ‖q‖ ≤ 3 * ε := (norm_le_of_mem_legCone hq).trans (by linarith)
  refine ⟨hn, (norm_add_le _ _).trans ?_⟩
  have h1 := norm_frameMap_le (S.frame a (shellTime δ ε q.2)) q
  have h2 : ‖shellBlend ε q.2 • S.rest a q‖ ≤ 1 / 4 * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by exact Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((hrest a q (hn.trans ?_)).trans ?_)
    · gcongr; linarith
    · gcongr
  have h3 : 2 * ‖S.frame a (shellTime δ ε q.2)‖ * ‖q‖ ≤ 2 * M * (3 * ε) := by
    gcongr
    exact hmM a _ shellTime_mem
  linarith

/-- Small slow shells are fine. -/
theorem exists_isFine {r : ℝ} (hr : 0 < r) : ∃ δ ε, S.IsFine δ ε r := by
  obtain ⟨C, hC, hφ⟩ := exists_lipschitz_smoothTransition
  obtain ⟨m, M, hm, hM, hmM⟩ := S.exists_frame_bounds
  obtain ⟨κ, hκ, hκle⟩ := S.exists_square_bound
  -- the ball outside which the square is far from the centre
  set K : ℝ := max 4 ((8 * M + 1) / κ + 1) with hKdef
  have hK4 : (4 : ℝ) ≤ K := le_max_left _ _
  set δ : ℝ := m / (4 * (1 + 8 * M * C)) with hδdef
  have hδ : 0 < δ := by positivity
  set η : ℝ := min (1 / 4) (m / (4 * (1 + 2 * C * K ^ 2))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ, hρ, hlip⟩ := S.exists_rest_lipschitz hη
  set ε : ℝ := min (min (ρ / K) (1 / 4)) (r / (8 * M + 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (div_pos hρ (by linarith)) (by norm_num)) (by positivity)
  have hKε : K * ε ≤ ρ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < K)).1 ((min_le_left _ _).trans (min_le_left _ _) :
      ε ≤ ρ / K)
    linarith
  have hεr : ε * (8 * M + 2) ≤ r := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hε4 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hrest : ∀ a q, ‖q‖ ≤ K * ε → ‖S.rest a q‖ ≤ η * ‖q‖ := fun a q hq => by
    simpa [rest, S.square_zero, frameMap] using hlip a q 0 (hq.trans hKε) (by simpa using hρ.le)
  have hδle : 8 * M * C * δ ≤ m / 4 := by
    calc 8 * M * C * δ ≤ (1 + 8 * M * C) * δ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = m / 4 := by rw [hδdef]; field_simp
  have hηle : η * (1 + 2 * C * K ^ 2) ≤ m / 4 := by
    calc η * (1 + 2 * C * K ^ 2)
        ≤ m / (4 * (1 + 2 * C * K ^ 2)) * (1 + 2 * C * K ^ 2) := by
          gcongr; exact min_le_right _ _
      _ = m / 4 := by field_simp
  have hlow : ∀ a, ∀ q q' : ℝ × ℝ, |q.1| ≤ 2 * |q.2| → |q'.1| ≤ 2 * |q'.2| → ‖q‖ ≤ K * ε →
      ‖q'‖ ≤ K * ε → m / 2 * ‖q - q'‖ ≤ ‖S.map δ ε a q - S.map δ ε a q'‖ :=
    fun _ _ _ => S.le_norm_map_sub hC hφ hmM hM hδ hε hη (by linarith) hKε hlip hrest hδle hηle
  have hK3 : (8 * M + 1) / κ < K := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  -- points that the shells move are near the centre and go near it
  have hsmall : ∀ a, ∀ q ∈ legCone, q.2 ^ 2 < 2 * ε ^ 2 →
      ‖q‖ ≤ 3 * ε ∧ ‖S.map δ ε a q‖ ≤ (6 * M + 1) * ε := fun a q hq h2 =>
    S.norm_map_le hM (fun a τ hτ => (hmM a τ hτ).2.1) hε (min_le_left _ _) hK4 hrest hq h2
  -- such a point is not taken to that of a point outside the small cone
  have hfar : ∀ a, ∀ q ∈ legCone, ∀ q' ∈ legCone, q.2 ^ 2 < 2 * ε ^ 2 → K * ε < ‖q'‖ →
      S.map δ ε a q ≠ S.map δ ε a q' := fun a q hq q' hq' h2 hout he => by
    have hy' : 2 * ε ^ 2 ≤ q'.2 ^ 2 := by
      have h1 : 2 * ε ≤ |q'.2| := by nlinarith [norm_le_of_mem_legCone hq']
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [sq_abs] at this
      nlinarith
    have h1 := hκle a q' hq'.1
    rw [← S.map_eq_square (δ := δ) hδ hε hy', ← he] at h1
    have h3 : (8 * M + 1) * ε < κ * ‖q'‖ := by
      calc (8 * M + 1) * ε = κ * ((8 * M + 1) / κ * ε) := by field_simp
        _ < κ * (K * ε) := by gcongr
        _ ≤ κ * ‖q'‖ := mul_le_mul_of_nonneg_left hout.le hκ.le
    nlinarith [(hsmall a q hq h2).2]
  have hinj : ∀ a, InjOn (S.map δ ε a) legCone := fun a q hq q' hq' he => by
    by_cases hb : ‖q‖ ≤ K * ε ∧ ‖q'‖ ≤ K * ε
    · have h := hlow a q q' hq.2 hq'.2 hb.1 hb.2
      rw [he, sub_self, norm_zero] at h
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
        (nonpos_of_mul_nonpos_right h (half_pos hm)) (norm_nonneg _)))
    have hout : ∀ q ∈ legCone, q.2 ^ 2 < 2 * ε ^ 2 → ‖q‖ ≤ K * ε := fun q hq h2 =>
      (hsmall a q hq h2).1.trans (by nlinarith)
    by_cases h1 : q.2 ^ 2 < 2 * ε ^ 2
    · exact absurd he (hfar a q hq q' hq' h1 (not_le.1 fun h => hb ⟨hout q hq h1, h⟩))
    by_cases h2 : q'.2 ^ 2 < 2 * ε ^ 2
    · exact absurd he.symm (hfar a q' hq' q hq h2 (not_le.1 fun h => hb ⟨h, hout q' hq' h2⟩))
    rw [S.map_eq_square hδ hε (not_lt.1 h1), S.map_eq_square hδ hε (not_lt.1 h2)] at he
    exact S.injOn_square a hq.1 hq'.1 he
  refine ⟨δ, ε, hδ, hε, hinj, ?_, ?_, by nlinarith⟩
  · intro a q hq hcone v hv
    rcases hcone with hcone | rfl
    swap
    · rw [S.mapDeriv_zero hδ hε]
      exact frameMap_ne_zero (S.independent_frame a 0 ⟨le_rfl, zero_le_one⟩) hv
    by_cases h2 : 2 * ε ^ 2 < q.2 ^ 2
    · rw [S.mapDeriv_eq_square hδ hε h2]
      exact fun h => hv (S.injective_squareDeriv a q hq (h.trans (_root_.map_zero _).symm))
    have hy : |q.2| ≤ 3 / 2 * ε := abs_le_of_sq_le_sq (by nlinarith [not_lt.1 h2]) (by positivity)
    have hn : ‖q‖ < K * ε := by
      have : ‖q‖ ≤ 3 * ε :=
        max_le (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)
      nlinarith
    exact S.mapDeriv_ne_zero_of_le (half_pos hm) hδ hε (hlow a) hcone hn hv
  · intro a q hq
    by_cases h2 : q.2 ^ 2 < 2 * ε ^ 2
    · refine Or.inr ((hsmall a q hq h2).2.trans_lt ?_)
      nlinarith
    · exact Or.inl (S.map_eq_square hδ hε (not_lt.1 h2))

end ShellData

end Canon.Skein.RibbonLevel

end
