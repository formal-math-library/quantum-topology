import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarCube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Diffeomorphisms of space supported in balls

Diffeomorphisms that fix everything outside a ball keep the ball, and those of disjoint balls
combine into one. A contraction of the coordinates about the centre is an example: linear on the
ball of half the radius, it keeps the sign of every coordinate and lengthens none.

## Main definitions

* `Canon.Skein.StarCube.IsBallMotion`
* `Canon.Skein.StarCube.shrink`

## Main statements

* `Canon.Skein.StarCube.exists_glue`
* `Canon.Skein.StarCube.isBallMotion_shrink`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.StarCube

/-- A diffeomorphism of space that fixes what lies outside the closed ball. -/
structure IsBallMotion (P : Space) (r : ℝ) (F : Space → Space) : Prop where
  contDiff : ContDiff ℝ ∞ F
  bijective : Bijective F
  immersive : ∀ z, Injective (fderiv ℝ F z)
  eq_self : ∀ z ∉ closedBall P r, F z = z

namespace IsBallMotion

variable {P : Space} {r : ℝ} {F G : Space → Space}

/-- A motion of a ball keeps it. -/
lemma mem_iff (h : IsBallMotion P r F) (z : Space) :
    F z ∈ closedBall P r ↔ z ∈ closedBall P r := by
  refine ⟨fun hz => by_contra fun hn => hn (h.eq_self z hn ▸ hz), fun hz => by_contra fun hn => ?_⟩
  exact hn ((h.bijective.1 (h.eq_self _ hn)).symm ▸ hz)

/-- Motions of one ball compose. -/
lemma comp (h : IsBallMotion P r F) (h' : IsBallMotion P r G) : IsBallMotion P r (F ∘ G) where
  contDiff := h.contDiff.comp h'.contDiff
  bijective := h.bijective.comp h'.bijective
  immersive z := by
    rw [fderiv_comp z (h.contDiff.differentiable (by simp) _)
      (h'.contDiff.differentiable (by simp) z)]
    exact (h.immersive _).comp (h'.immersive z)
  eq_self z hz := by rw [comp_apply, h'.eq_self z hz, h.eq_self z hz]

/-- A motion of a ball about the origin moved to a centre. -/
lemma translate (h : IsBallMotion 0 r F) (P : Space) :
    IsBallMotion P r fun z => P + F (z - P) where
  contDiff := contDiff_const.add (h.contDiff.comp (contDiff_id.sub contDiff_const))
  bijective := ⟨fun a b hab => sub_left_inj.1 (h.bijective.1 (add_left_cancel hab)),
    fun w => (h.bijective.2 (w - P)).elim fun u hu => ⟨P + u, by simp [hu]⟩⟩
  immersive z := by
    have e : fderiv ℝ (fun z => P + F (z - P)) z = fderiv ℝ F (z - P) := by
      rw [fderiv_const_add, fderiv_comp_sub]
    rw [e]
    exact h.immersive _
  eq_self z hz := by
    rw [h.eq_self (z - P) (by rwa [mem_closedBall_zero_iff, ← dist_eq_norm]), add_sub_cancel]

end IsBallMotion

/-- Motions of disjoint balls combine into one diffeomorphism. -/
lemma exists_glue {ι : Type*} [DecidableEq ι] (S : Finset ι) {P : ι → Space} {r : ℝ}
    {F : ι → Space → Space} (hF : ∀ i ∈ S, IsBallMotion (P i) r (F i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ closedBall (P i) r, z ∈ closedBall (P j) r → i = j) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧ Bijective g ∧ (∀ z, Injective (fderiv ℝ g z)) ∧
      (∀ z, (∀ i ∈ S, z ∉ closedBall (P i) r) → g z = z) ∧
      ∀ i ∈ S, ∀ z ∈ closedBall (P i) r, g z = F i z := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨id, contDiff_id, bijective_id, fun z => by rw [fderiv_id]; exact injective_id,
      fun _ _ => rfl, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g, hgs, hgb, hgd, hgout, hgin⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have ha' := hF a (Finset.mem_insert_self a S)
    have hout : ∀ z ∈ closedBall (P a) r, g z = z := fun z hz => hgout z fun i hi hzi =>
      ha (hd a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi) z hz hzi ▸ hi)
    refine ⟨g ∘ F a, hgs.comp ha'.contDiff, hgb.comp ha'.bijective, fun z => ?_, fun z hz => ?_,
      fun i hi z hz => ?_⟩
    · rw [fderiv_comp z (hgs.differentiable (by simp) _)
        (ha'.contDiff.differentiable (by simp) z)]
      exact (hgd _).comp (ha'.immersive z)
    · rw [comp_apply, ha'.eq_self z (hz a (Finset.mem_insert_self a S)),
        hgout z fun i hi => hz i (Finset.mem_insert_of_mem hi)]
    · rcases Finset.mem_insert.1 hi with rfl | hiS
      · exact hout _ ((ha'.mem_iff z).2 hz)
      · rw [comp_apply, ha'.eq_self z fun hza => ha
          (hd i hi a (Finset.mem_insert_self a S) z hz hza ▸ hiS), hgin i hiS z hz]

/-- Zero on the ball of radius `r / 2` about the origin and one outside that of radius `r`, as a
function of the square of the distance. -/
def radialStep (r s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2))

/-- The factor by which a coordinate is contracted. -/
def shrinkFactor (c r : ℝ) (u : Space) : ℝ :=
  c + (1 - c) * radialStep r (‖u‖ ^ 2)

/-- The coordinate `i` multiplied by the factor. -/
def axisShrink (i : Fin 3) (c r : ℝ) (u : Space) : Space :=
  u + ((shrinkFactor c r u - 1) * u i) • EuclideanSpace.single i 1

/-- The contraction of the coordinates by the factors `c`, linear on the ball of radius `r / 2`. -/
def shrink (c : Fin 3 → ℝ) (r : ℝ) : Space → Space :=
  axisShrink 0 (c 0) r ∘ axisShrink 1 (c 1) r ∘ axisShrink 2 (c 2) r

variable {c r : ℝ}

/-- The factor lies between `c` and one, is `c` in the inner ball and one outside the ball. -/
lemma shrinkFactor_spec (hr : 0 < r) (hc1 : c ≤ 1) (u : Space) :
    c ≤ shrinkFactor c r u ∧ shrinkFactor c r u ≤ 1 ∧
      (‖u‖ ≤ r / 2 → shrinkFactor c r u = c) ∧ (r ≤ ‖u‖ → shrinkFactor c r u = 1) := by
  have hd : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have h0 : 0 ≤ radialStep r (‖u‖ ^ 2) := Real.smoothTransition.nonneg _
  have h1 : radialStep r (‖u‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) h0), ?_, fun h => ?_, fun h => ?_⟩
  · rw [shrinkFactor]
    nlinarith
  · have : radialStep r (‖u‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hd.le)
    simp [shrinkFactor, this]
  · have : radialStep r (‖u‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hd).2 (by nlinarith [norm_nonneg u]))
    simp [shrinkFactor, this]

/-- The coordinates after the contraction of one of them. -/
lemma axisShrink_apply (i j : Fin 3) (c r : ℝ) (u : Space) :
    axisShrink i c r u j = if j = i then shrinkFactor c r u * u j else u j := by
  by_cases h : j = i
  · subst h
    simp [axisShrink]
    ring
  · simp [axisShrink, h]

/-- The contraction of one coordinate lengthens nothing. -/
lemma norm_axisShrink_le (i : Fin 3) (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) (u : Space) :
    ‖axisShrink i c r u‖ ≤ ‖u‖ := by
  obtain ⟨h0, h1, -, -⟩ := shrinkFactor_spec hr hc1 u
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hsq : ∀ j, axisShrink i c r u j ^ 2 ≤ u j ^ 2 := fun j => by
    rw [axisShrink_apply]
    split_ifs
    · rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hc.le.trans h0) h1)
    · exact le_rfl
  rw [norm_sq_eq, norm_sq_eq]
  linarith [hsq 0, hsq 1, hsq 2]

/-- The step is smooth and does not decrease. -/
lemma radialStep_spec (hr : 0 < r) : ContDiff ℝ ∞ (radialStep r) ∧
    ∀ s, 0 ≤ deriv (radialStep r) s := by
  have hd : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  exact ⟨Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun s => Monotone.deriv_nonneg (fun a b hab => Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hd).2 (by linarith)))⟩

/-- The contraction of one coordinate is smooth, with derivative that is positive along the axis
and changes the other coordinates by nothing. -/
lemma fderiv_axisShrink (i : Fin 3) (hr : 0 < r) (hc1 : c ≤ 1) (u v : Space) :
    ContDiff ℝ ∞ (axisShrink i c r) ∧ (∀ j, j ≠ i → fderiv ℝ (axisShrink i c r) u v j = v j) ∧
      ∃ A, 0 ≤ A ∧ fderiv ℝ (axisShrink i c r) u v i =
        shrinkFactor c r u * v i + A * ⟪u, v⟫ * u i := by
  obtain ⟨hsm, hmono⟩ := radialStep_spec hr
  set S := radialStep r
  have hproj : ContDiff ℝ ∞ fun u : Space => u i := contDiff_piLp_apply (p := 2) (i := i)
  have hfac : ContDiff ℝ ∞ (shrinkFactor c r) :=
    contDiff_const.add (contDiff_const.mul (hsm.comp (contDiff_norm_sq ℝ)))
  have hs : ContDiff ℝ ∞ (axisShrink i c r) :=
    contDiff_id.add (((hfac.sub contDiff_const).mul hproj).smul contDiff_const)
  have hS : HasFDerivAt (fun u : Space => S (‖u‖ ^ 2))
      (deriv S (‖u‖ ^ 2) • (2 • innerSL ℝ u)) u :=
    HasDerivAt.comp_hasFDerivAt (f := fun u : Space => ‖u‖ ^ 2) u
      (hsm.differentiable (by simp) _).hasDerivAt (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hf : HasFDerivAt (fun u : Space => shrinkFactor c r u - 1)
      ((1 - c) • deriv S (‖u‖ ^ 2) • (2 • innerSL ℝ u)) u :=
    ((hS.const_mul (1 - c)).const_add c).sub_const 1
  have h := (hasFDerivAt_id u).fun_add ((hf.fun_mul
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const (EuclideanSpace.single i (1 : ℝ)))
  have hd : fderiv ℝ (axisShrink i c r) u = _ := h.fderiv
  refine ⟨hs, fun j hj => ?_, 2 * (1 - c) * deriv S (‖u‖ ^ 2),
    mul_nonneg (mul_nonneg two_pos.le (by linarith)) (hmono _), ?_⟩
  · rw [hd]
    simp [hj]
  · rw [hd]
    simp
    ring

/-- The inner product with a unit vector of an axis. -/
lemma inner_single (u : Space) (i : Fin 3) : ⟪u, EuclideanSpace.single i (1 : ℝ)⟫ = u i := by
  simp [EuclideanSpace.inner_single_right]

/-- Along a line parallel to the axis the contraction of one coordinate is an increasing
bijection. -/
lemma bijective_axisShrink (i : Fin 3) (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) :
    Bijective (axisShrink i c r) := by
  have hs := (fderiv_axisShrink i hr hc1 (0 : Space) 0).1
  set e : Space := EuclideanSpace.single i (1 : ℝ) with he
  have hei : e i = 1 := by simp [he]
  have hej : ∀ j, j ≠ i → e j = 0 := fun j hj => by simp [he, hj]
  have hline : ∀ u₀ : Space, ∀ t, HasDerivAt (fun t : ℝ => axisShrink i c r (u₀ + t • e) i)
      (fderiv ℝ (axisShrink i c r) (u₀ + t • e) e i) t := fun u₀ t =>
    HasFDerivAt.comp_hasDerivAt (l := fun z : Space => z i)
      (f := fun t : ℝ => axisShrink i c r (u₀ + t • e)) t
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt (l := axisShrink i c r) (f := fun t : ℝ => u₀ + t • e) t
        ((hs.differentiable (by simp)) _).hasFDerivAt
        ((((hasDerivAt_id' t).smul_const e).const_add u₀).congr_deriv (one_smul ℝ e)))
  have hmo : ∀ u₀ : Space, StrictMono fun t : ℝ => axisShrink i c r (u₀ + t • e) i := fun u₀ =>
    strictMono_of_deriv_pos fun t => by
      obtain ⟨-, -, A, hA, hd⟩ := fderiv_axisShrink i hr hc1 (u₀ + t • e) e
      rw [(hline u₀ t).deriv, hd, he, inner_single, ← he, hei, mul_one, mul_assoc]
      have := (shrinkFactor_spec hr hc1 (u₀ + t • e)).1
      nlinarith [mul_nonneg hA (mul_self_nonneg ((u₀ + t • e) i))]
  refine ⟨fun a b hab => ?_, fun w => ?_⟩
  · have hne : ∀ j, j ≠ i → a j = b j := fun j hj => by
      simpa [axisShrink_apply, hj] using congrArg (fun z : Space => z j) hab
    have hb : b = a + (b i - a i) • e := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hei]
      · simp [hej j hj, hne j hj]
    have h : (0 : ℝ) = b i - a i := (hmo a).injective (by
      simp only [zero_smul, add_zero]
      rw [← hb, hab])
    rw [hb, ← h, zero_smul, add_zero]
  · set u₀ : Space := w - w i • e with hu₀
    have hid : ∀ t : ℝ, r < |t| → axisShrink i c r (u₀ + t • e) i = t := fun t ht => by
      have hi : (u₀ + t • e) i = t := by simp [hu₀, hei]
      have hn : r ≤ ‖u₀ + t • e‖ := by
        have := PiLp.norm_apply_le (p := 2) (u₀ + t • e) i
        rw [hi, Real.norm_eq_abs] at this
        linarith
      rw [axisShrink_apply, if_pos rfl, (shrinkFactor_spec hr hc1 _).2.2.2 hn, one_mul, hi]
    have htop : Tendsto (fun t : ℝ => axisShrink i c r (u₀ + t • e) i) atTop atTop :=
      tendsto_id.congr' (by
        filter_upwards [eventually_gt_atTop r] with t ht
        exact (hid t (ht.trans_le (le_abs_self t))).symm)
    have hbot : Tendsto (fun t : ℝ => axisShrink i c r (u₀ + t • e) i) atBot atBot :=
      tendsto_id.congr' (by
        filter_upwards [eventually_lt_atBot (-r)] with t ht
        exact (hid t (lt_of_lt_of_le (by linarith) (neg_le_abs t))).symm)
    obtain ⟨t, ht⟩ := (continuous_iff_continuousAt.2 fun t => (hline u₀ t).continuousAt).surjective
      htop hbot (w i)
    refine ⟨u₀ + t • e, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; exact ht
    · simp [axisShrink_apply, hj, hej j hj, hu₀]

/-- The contraction of one coordinate is a motion of the ball. -/
lemma isBallMotion_axisShrink (i : Fin 3) (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) :
    IsBallMotion 0 r (axisShrink i c r) := by
  refine ⟨(fderiv_axisShrink i hr hc1 (0 : Space) 0).1, bijective_axisShrink i hr hc hc1,
    fun u => ?_, fun z hz => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨-, hj, A, hA, hi⟩ := fderiv_axisShrink i hr hc1 u v
    rw [hv] at hj hi
    have hne : ∀ j, j ≠ i → v j = 0 := fun j h => (hj j h).symm.trans (by simp)
    have hve : v = v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [h, hne j h]
    have hin : ⟪u, v⟫ = u i * v i := by
      conv_lhs => rw [hve, real_inner_smul_right, inner_single]
      ring
    have h0 : (shrinkFactor c r u + A * u i ^ 2) * v i = 0 := by
      simp [hin] at hi
      linear_combination -hi
    have hpos : 0 < shrinkFactor c r u + A * u i ^ 2 := by
      nlinarith [(shrinkFactor_spec hr hc1 u).1, mul_nonneg hA (sq_nonneg (u i))]
    rw [hve, (mul_eq_zero.1 h0).resolve_left hpos.ne', zero_smul]
  · have hz' : r < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    simp [axisShrink, (shrinkFactor_spec hr hc1 z).2.2.2 hz'.le]

/-- The contraction is a motion of the ball that is linear in the inner ball, keeps the sign of
every coordinate and lengthens none. -/
lemma isBallMotion_shrink {c : Fin 3 → ℝ} (hr : 0 < r) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) :
    IsBallMotion 0 r (shrink c r) ∧
      (∀ u, ‖u‖ ≤ r / 2 → shrink c r u = !₂[c 0 * u 0, c 1 * u 1, c 2 * u 2]) ∧
      ∀ u i, ∃ g, c i ≤ g ∧ g ≤ 1 ∧ shrink c r u i = g * u i := by
  have h := fun i => isBallMotion_axisShrink i hr (hc i).1 (hc i).2
  refine ⟨(h 0).comp ((h 1).comp (h 2)), fun u hu => ?_, fun u i => ?_⟩
  · set v := axisShrink 2 (c 2) r u
    set w := axisShrink 1 (c 1) r v
    have hv : ‖v‖ ≤ r / 2 := (norm_axisShrink_le 2 hr (hc 2).1 (hc 2).2 u).trans hu
    have hw : ‖w‖ ≤ r / 2 := (norm_axisShrink_le 1 hr (hc 1).1 (hc 1).2 v).trans hv
    ext i
    fin_cases i <;>
      simp [shrink, axisShrink_apply, (shrinkFactor_spec hr (hc 0).2 w).2.2.1 hw,
        (shrinkFactor_spec hr (hc 1).2 v).2.2.1 hv, (shrinkFactor_spec hr (hc 2).2 u).2.2.1 hu,
        v, w]
  · set v := axisShrink 2 (c 2) r u
    set w := axisShrink 1 (c 1) r v
    fin_cases i
    · exact ⟨_, (shrinkFactor_spec hr (hc 0).2 w).1, (shrinkFactor_spec hr (hc 0).2 w).2.1,
        by simp [shrink, axisShrink_apply, v, w]⟩
    · exact ⟨_, (shrinkFactor_spec hr (hc 1).2 v).1, (shrinkFactor_spec hr (hc 1).2 v).2.1,
        by simp [shrink, axisShrink_apply, v]⟩
    · exact ⟨_, (shrinkFactor_spec hr (hc 2).2 u).1, (shrinkFactor_spec hr (hc 2).2 u).2.1,
        by simp [shrink, axisShrink_apply]⟩

end Canon.Skein.StarCube
