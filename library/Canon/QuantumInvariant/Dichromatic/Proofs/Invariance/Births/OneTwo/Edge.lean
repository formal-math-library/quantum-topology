/-
The level of a born pair as a graph over the plane and over the edge.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Height
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The born level as a graph

Where the born function is negative on the plane, the squared length over a plane point of the
born level is a smooth positive function.  Near the outer edge of the born level the first plane
coordinate is a smooth function of the second one and the squared length, falling in the latter.

## Main definitions

* `HandleCalculus.heightRoot p`: the squared length of the born level over `p`.
* `HandleCalculus.edge y Q`: the first coordinate of the outer sheet of the born level.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus

/-- An equation with a nonzero derivative in the last variable is solved by a smooth function,
which any solution picked out by a local condition follows. -/
theorem contDiffAt_of_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {f : E → ℝ} {z : E} {d : ℝ}
    (hd : HasDerivAt (fun r => G (z, r)) d (f z)) (hd0 : d ≠ 0) (hz : G (z, f z) = 0)
    {U : Set (E × ℝ)} (hU : U ∈ 𝓝 (z, f z)) (huniq : ∀ v ∈ U, G v = 0 → f v.1 = v.2) :
    ContDiffAt ℝ ∞ f z := by
  set v := (z, f z)
  have hGv : ContDiffAt ℝ ∞ G v := hG.contDiffAt
  have hinv : (fderiv ℝ G v ∘L .inr ℝ E ℝ).IsInvertible := by
    set L := fderiv ℝ G v ∘L .inr ℝ E ℝ
    have hL : L 1 = d := by
      have h := (hGv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f z)
        (show HasDerivAt (fun r : ℝ => (z, r)) ((0 : E), (1 : ℝ)) (f z) from
          (hasDerivAt_const (f z) z).prodMk (hasDerivAt_id' (f z)))
      exact h.unique hd
    have hne : L 1 ≠ 0 := hL ▸ hd0
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
  set g := hGv.implicitFunction (by simp) hinv
  have hg : ContDiffAt ℝ ∞ g z := hGv.contDiffAt_implicitFunction (by simp) hinv
  have hgz : g z = f z := hGv.implicitFunction_apply_self (by simp) hinv
  refine hg.congr_of_eventuallyEq ?_
  have hU' : ∀ᶠ p in 𝓝 z, (p, g p) ∈ U :=
    (continuousAt_id.prodMk hg.continuousAt).preimage_mem_nhds (by simpa only [id, hgz] using hU)
  filter_upwards [hU', hGv.eventually_apply_implicitFunction (by simp) hinv] with p hp he
  exact huniq (p, g p) hp (he.trans hz)

/-! ### The squared length over the plane -/

/-- Far up the born function is positive. -/
theorem exists_planeHeight_pos (p : ℂ) : ∃ Q, 0 ≤ Q ∧ 0 < planeHeight p Q := by
  refine ⟨|p.re ^ 3 / 3 + p.re - p.im ^ 2| + 2 * |p.re| + 1, by positivity, ?_⟩
  set Q := |p.re ^ 3 / 3 + p.re - p.im ^ 2| + 2 * |p.re| + 1 with hQ
  set χ := smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024)
  have h1 : |χ * p.re| ≤ |p.re| := by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)
  show 0 < p.re ^ 3 / 3 + p.re - p.im ^ 2 + Q - 2 * χ * p.re
  linarith [neg_abs_le (p.re ^ 3 / 3 + p.re - p.im ^ 2), (abs_le.1 h1).2]

/-- The squared length of the born level over the plane point `p`. -/
def heightRoot (p : ℂ) : ℝ := Classical.epsilon fun Q => 0 < Q ∧ planeHeight p Q = 0

/-- Over a point at which the born function is negative the level has a positive squared
length. -/
theorem heightRoot_spec {p : ℂ} (hp : planeHeight p 0 < 0) :
    0 < heightRoot p ∧ planeHeight p (heightRoot p) = 0 := by
  refine Classical.epsilon_spec (p := fun Q => 0 < Q ∧ planeHeight p Q = 0) ?_
  obtain ⟨B, hB0, hB⟩ := exists_planeHeight_pos p
  obtain ⟨Q, hQ, e⟩ := intermediate_value_Ioo hB0 (f := planeHeight p)
    (fun Q _ => (hasDerivAt_planeHeight p Q).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hp, hB⟩)
  exact ⟨Q, hQ.1, e⟩

/-- The squared length of the level is the only nonnegative one. -/
theorem eq_heightRoot {p : ℂ} {Q : ℝ} (hQ : 0 ≤ Q) (h : planeHeight p Q = 0)
    (hp : planeHeight p 0 < 0) : Q = heightRoot p :=
  have hs := heightRoot_spec hp
  (strictMonoOn_planeHeight p).injOn hQ hs.1.le (h.trans hs.2.symm)

/-- The squared length is smooth. -/
theorem contDiffAt_heightRoot {p : ℂ} (hp : planeHeight p 0 < 0) :
    ContDiffAt ℝ ∞ heightRoot p := by
  obtain ⟨hQ, e⟩ := heightRoot_spec hp
  refine contDiffAt_of_solution contDiff_planeHeight (hasDerivAt_planeHeight p _)
    (deriv_planeHeight_pos hQ.le).ne' e
    (U := {v | planeHeight v.1 0 < 0 ∧ 0 < v.2}) (((isOpen_lt
      (contDiff_planeHeight.continuous.comp (continuous_fst.prodMk continuous_const))
      continuous_const).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hp, hQ⟩)
    fun v hv h => (eq_heightRoot hv.2.le h hv.1).symm

/-! ### The outer sheet -/

/-- The first coordinate of the outer sheet over the second one and the squared length. -/
def edge (y Q : ℝ) : ℝ := Classical.epsilon fun x => 1 < x ∧ planeHeight ⟨x, y⟩ Q = 0

/-- Below the squared length one half the outer sheet lies beyond one. -/
theorem edge_spec (y : ℝ) {Q : ℝ} (hQ : Q < 1 / 2) :
    1 < edge y Q ∧ planeHeight ⟨edge y Q, y⟩ Q = 0 := by
  refine Classical.epsilon_spec (p := fun x => 1 < x ∧ planeHeight ⟨x, y⟩ Q = 0) ?_
  set B := 2 + y ^ 2 + |Q|
  have hB : 0 < planeHeight ⟨B, y⟩ Q := by
    have hB2 : 2 ≤ B := le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg y)) (abs_nonneg Q)
    have hχ := smoothTransition.le_one (2 - (‖(⟨B, y⟩ : ℂ)‖ ^ 2 + Q) / 1024)
    simp only [planeHeight]
    nlinarith [neg_abs_le Q, sq_nonneg y, abs_nonneg Q,
      mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ B ^ 2 by nlinarith) (show (0 : ℝ) ≤ B by linarith),
      mul_nonneg (show (0 : ℝ) ≤ B by linarith) (sub_nonneg.2 hχ),
      show B = 2 + y ^ 2 + |Q| from rfl]
  obtain ⟨x, hx, e⟩ := intermediate_value_Ioo
    (show (1 : ℝ) ≤ B by linarith [sq_nonneg y, abs_nonneg Q])
    (f := fun x => planeHeight ⟨x, y⟩ Q)
    (fun x _ => (hasDerivAt_planeHeight_mk x y Q).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨planeHeight_one_neg y hQ, hB⟩)
  exact ⟨x, hx.1, e⟩

/-- The outer sheet is the only one beyond one. -/
theorem eq_edge {x y Q : ℝ} (hQ : Q < 1 / 2) (hx : 1 ≤ x) (h : planeHeight ⟨x, y⟩ Q = 0) :
    x = edge y Q :=
  have hs := edge_spec y hQ
  (planeHeight_mk_strictMonoOn y Q).injOn hx hs.1.le (h.trans hs.2.symm)

/-- Inside the outer sheet the born function is negative. -/
theorem lt_edge_iff {x y Q : ℝ} (hQ : Q < 1 / 2) (hx : 1 ≤ x) :
    x < edge y Q ↔ planeHeight ⟨x, y⟩ Q < 0 := by
  have h := (planeHeight_mk_strictMonoOn y Q).lt_iff_lt hx (edge_spec y hQ).1.le
  simp only [(edge_spec y hQ).2] at h
  exact h.symm

/-- The outer sheet is smooth. -/
theorem contDiffAt_edge {z : ℝ × ℝ} (hz : z.2 < 1 / 2) :
    ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => edge v.1 v.2) z := by
  obtain ⟨h1, e⟩ := edge_spec z.1 hz
  have hre : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ => ((v.2 : ℂ) + (v.1.1 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_const)
  have hmk : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := fun x y =>
    Complex.ext (by simp) (by simp)
  have hG : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ =>
      planeHeight ((v.2 : ℂ) + (v.1.1 : ℂ) * Complex.I) v.1.2 :=
    ContDiff.comp (f := fun v : (ℝ × ℝ) × ℝ =>
      (((v.2 : ℂ) + (v.1.1 : ℂ) * Complex.I), v.1.2))
      contDiff_planeHeight (hre.prodMk (contDiff_snd.comp contDiff_fst))
  set d := edge z.1 z.2 ^ 2 + 1 -
      2 * smoothTransition (2 - (edge z.1 z.2 ^ 2 + z.1 ^ 2 + z.2) / 1024) +
    edge z.1 z.2 ^ 2 *
      deriv smoothTransition (2 - (edge z.1 z.2 ^ 2 + z.1 ^ 2 + z.2) / 1024) / 256 with hddef
  have hd : HasDerivAt (fun r : ℝ => planeHeight ((r : ℂ) + (z.1 : ℂ) * Complex.I) z.2) d
      (edge z.1 z.2) :=
    (hasDerivAt_planeHeight_mk _ z.1 z.2).congr_of_eventuallyEq
      (.of_forall fun r => by simp only [hmk])
  have hd0 : d ≠ 0 := by
    have h2 := smoothTransition.le_one (2 - (edge z.1 z.2 ^ 2 + z.1 ^ 2 + z.2) / 1024)
    have h3 : 0 ≤ deriv smoothTransition (2 - (edge z.1 z.2 ^ 2 + z.1 ^ 2 + z.2) / 1024) :=
      smoothTransition.monotone.deriv_nonneg
    exact ne_of_gt (by
      rw [hddef]
      nlinarith [mul_nonneg (sq_nonneg (edge z.1 z.2)) h3, one_lt_pow₀ h1 two_ne_zero])
  refine contDiffAt_of_solution hG hd hd0 (by simp only [hmk]; exact e)
    (U := {v | v.1.2 < 1 / 2 ∧ 1 < v.2})
    (((isOpen_lt (continuous_snd.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hz, h1⟩)
    fun v hv h => (eq_edge hv.1 hv.2.le ?_).symm
  simp only [hmk] at h
  exact h

/-- The outer sheet falls strictly with the squared length, with nonzero slope. -/
theorem exists_hasDerivAt_edge (y : ℝ) {Q : ℝ} (hQ : Q < 1 / 2) :
    ∃ d < 0, HasDerivAt (edge y) d Q := by
  have hE : DifferentiableAt ℝ (edge y) Q := by
    have h := (contDiffAt_edge (z := (y, Q)) hQ).differentiableAt (by simp)
    exact h.comp Q ((differentiableAt_const y).prodMk differentiableAt_id)
  obtain ⟨h1, e⟩ := edge_spec y hQ
  set x := edge y Q
  set d := deriv (edge y) Q
  refine ⟨d, ?_, hE.hasDerivAt⟩
  -- differentiate the equation
  set H : ℂ × ℝ → ℝ := fun v => planeHeight v.1 v.2
  set D := fderiv ℝ H ((⟨x, y⟩ : ℂ), Q)
  have hH : HasFDerivAt H D ((⟨x, y⟩ : ℂ), Q) :=
    (contDiff_planeHeight.differentiable (by simp) _).hasFDerivAt
  have hline : ∀ f : ℝ → ℝ, ∀ d t, HasDerivAt f d t →
      HasDerivAt (fun t => (⟨f t, y⟩ : ℂ)) (d : ℂ) t := fun f d t hf =>
    (hf.ofReal_comp.add_const ((y : ℂ) * Complex.I)).congr_of_eventuallyEq
      (.of_forall fun s => Complex.ext (by simp) (by simp))
  have hx : D ((1 : ℂ), 0) = x ^ 2 + 1 - 2 * smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) +
      x ^ 2 * deriv smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) / 256 := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq x hH
      ((hline id 1 x (hasDerivAt_id x)).prodMk (hasDerivAt_const x Q)) rfl
    simpa using h.unique (hasDerivAt_planeHeight_mk x y Q)
  have hQd : D ((0 : ℂ), 1) =
      1 + x * deriv smoothTransition (2 - (‖(⟨x, y⟩ : ℂ)‖ ^ 2 + Q) / 1024) / 512 :=
    (hH.comp_hasDerivAt_of_eq Q ((hasDerivAt_const Q (⟨x, y⟩ : ℂ)).prodMk (hasDerivAt_id' Q))
      rfl).unique (hasDerivAt_planeHeight ⟨x, y⟩ Q)
  have h0 : D ((d : ℂ), 1) = 0 := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq Q hH
      ((hline (edge y) d Q hE.hasDerivAt).prodMk (hasDerivAt_id' Q)) rfl
    refine h.unique ((hasDerivAt_const Q (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_lt_nhds hQ] with s hs
    exact (edge_spec y hs).2
  have hsplit : ((d : ℂ), (1 : ℝ)) = d • ((1 : ℂ), (0 : ℝ)) + ((0 : ℂ), 1) :=
    Prod.ext (by simp) (by simp)
  rw [hsplit, map_add, map_smul, hx, hQd, smul_eq_mul] at h0
  have h2 := smoothTransition.le_one (2 - (x ^ 2 + y ^ 2 + Q) / 1024)
  have h3 : 0 ≤ deriv smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) :=
    smoothTransition.monotone.deriv_nonneg
  have h4 : 0 ≤ deriv smoothTransition (2 - (‖(⟨x, y⟩ : ℂ)‖ ^ 2 + Q) / 1024) :=
    smoothTransition.monotone.deriv_nonneg
  have hpos : 0 < x ^ 2 + 1 - 2 * smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) +
      x ^ 2 * deriv smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) / 256 := by
    nlinarith [mul_nonneg (sq_nonneg x) h3, one_lt_pow₀ h1 two_ne_zero]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x by linarith) h4]

end HandleCalculus

end
