import Canon.Other.Proofs.Lemmas.Analysis.ImplicitSolution
import Canon.Other.Proofs.Lemmas.Analysis.SlopeWithin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Paths from the origin as polar graphs

A smooth path of the plane that starts at the origin with non-zero velocity is near its start the
graph of the angle as a smooth function of the radius, radius zero included.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- The point with the given polar coordinates. -/
def argPoint (r θ : ℝ) : ℂ := r • (Circle.exp θ : ℂ)

@[simp] lemma argPoint_zero (θ : ℝ) : argPoint 0 θ = 0 := zero_smul ℝ _

@[simp] lemma norm_argPoint (r θ : ℝ) : ‖argPoint r θ‖ = |r| := by
  simp [argPoint]

lemma argPoint_norm_arg (z : ℂ) : argPoint ‖z‖ z.arg = z := by
  rw [argPoint, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

lemma argPoint_add_int_mul (r θ : ℝ) (k : ℤ) :
    argPoint r (θ + k * (2 * Real.pi)) = argPoint r θ := by
  rw [argPoint, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, argPoint]

lemma contDiff_argPoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => argPoint p.1 p.2 := by
  simp only [argPoint, Circle.coe_exp]
  exact contDiff_fst.smul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

lemma argPoint_eq_iff {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') :
    argPoint r θ = argPoint r' θ' ↔ r = r' ∧ ∃ k : ℤ, θ' = θ + k * (2 * Real.pi) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hn := congrArg (‖·‖) h
    rw [norm_argPoint, norm_argPoint, abs_of_pos hr, abs_of_nonneg hr'] at hn
    subst hn
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext (smul_right_injective ℂ hr.ne' h.symm))
    exact ⟨rfl, k, hk⟩
  · rintro ⟨rfl, k, rfl⟩
    exact (argPoint_add_int_mul r θ k).symm

/-- A path leaving the origin is near it a polar graph. -/
theorem exists_polar_graph {c : ℝ → ℂ} {l : ℝ} (hl : 0 < l)
    (hc : ContDiffOn ℝ ∞ c (Ico 0 l)) (h0 : c 0 = 0) (hv : derivWithin c (Ico 0 l) 0 ≠ 0) :
    ∃ l₀ > (0 : ℝ), ∀ l' ∈ Ioo 0 l₀, ∃ ρ > (0 : ℝ), ∃ a : ℝ → ℝ, l' < l ∧
      ContDiffOn ℝ ∞ a (Icc 0 ρ) ∧ StrictMonoOn (fun u => ‖c u‖) (Icc 0 l') ∧
      ContDiffOn ℝ ∞ (fun u => ‖c u‖) (Icc 0 l') ∧ ‖c l'‖ = ρ ∧
      (∀ r ∈ Icc 0 ρ, ∃ u ∈ Icc 0 l', c u = argPoint r (a r) ∧ ‖c u‖ = r) ∧
      (∀ u ∈ Icc 0 l', c u = argPoint ‖c u‖ (a ‖c u‖)) ∧
      argPoint ‖derivWithin c (Ico 0 l) 0‖ (a 0) = derivWithin c (Ico 0 l) 0 ∧
      ∀ u ∈ Icc 0 l', 0 < derivWithin (fun u => ‖c u‖) (Icc 0 l') u := by
  obtain ⟨g, hg, hgs, hg0⟩ := exists_eq_smul_slope (P := ℝ) convex_univ uniqueDiffOn_univ hl
    (f := fun p : ℝ × ℝ => c p.2) (J := univ)
    (hc.comp contDiff_snd.contDiffOn fun p hp => hp.2) fun _ _ => h0
  set q : ℝ → ℂ := fun u => g (0, u)
  set v := derivWithin c (Ico 0 l) 0
  have hq : ContDiffOn ℝ ∞ q (Ico 0 l) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => ⟨trivial, hu⟩
  have hq0 : q 0 = v := hg0 0 trivial
  set N : ℝ → ℝ := fun u => u * ‖q u‖
  have hgood : ∀ᶠ u in 𝓝[Ico 0 l] (0 : ℝ), q u / v ∈ Complex.slitPlane := by
    refine (((hq.continuousOn 0 ⟨le_rfl, hl⟩).div_const v).tendsto).eventually
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [hq0, div_self hv]
    exact Complex.one_mem_slitPlane
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1 hgood
  have hne : ∀ u, u ∈ Ico 0 (min η l) → q u ≠ 0 ∧ q u / v ∈ Complex.slitPlane := fun u hu => by
    have h := hηsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_le (min_le_left _ _), hu.1, hu.2.trans_le (min_le_right _ _)⟩
    exact ⟨fun h' => Complex.slitPlane_ne_zero h (by rw [h', zero_div]), h⟩
  have hIsub : Ico 0 (min η l) ⊆ Ico 0 l := Ico_subset_Ico_right (min_le_right _ _)
  have hN : ContDiffOn ℝ ∞ N (Ico 0 (min η l)) :=
    contDiffOn_id.mul ((hq.mono hIsub).norm ℝ fun u hu => (hne u hu).1)
  have hm0 : (0 : ℝ) < min η l := lt_min hη hl
  have hN0 : derivWithin N (Ico 0 (min η l)) 0 = ‖v‖ := by
    have hd := ((((hq.mono hIsub).norm ℝ fun u hu => (hne u hu).1).differentiableOn (by simp))
      0 ⟨le_rfl, hm0⟩).hasDerivWithinAt
    refine (((hasDerivWithinAt_id (0 : ℝ) _).mul hd).congr_deriv ?_).derivWithin
      (uniqueDiffOn_Ico 0 _ 0 ⟨le_rfl, hm0⟩)
    simp [hq0]
  have hpos : ∀ᶠ u in 𝓝[Ico 0 (min η l)] (0 : ℝ),
      0 < derivWithin N (Ico 0 (min η l)) u := by
    refine ((((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ico 0 _)).1 hN).2.continuousOn
      0 ⟨le_rfl, hm0⟩).tendsto).eventually (lt_mem_nhds ?_)
    rw [hN0]
    exact norm_pos_iff.2 hv
  obtain ⟨μ, hμ, hμsub⟩ := Metric.mem_nhdsWithin_iff.1 hpos
  refine ⟨min μ (min η l), lt_min hμ hm0, fun l' hl' => ?_⟩
  have hll : l' < min η l := hl'.2.trans_le (min_le_right _ _)
  have hJ : Icc 0 l' ⊆ Ico 0 (min η l) := fun u hu => ⟨hu.1, hu.2.trans_lt hll⟩
  have hnorm : ∀ u ∈ Icc 0 l', ‖c u‖ = N u := fun u hu => by
    rw [show c u = u • q u from hgs 0 trivial u (hIsub (hJ hu)), norm_smul,
      Real.norm_of_nonneg hu.1]
  have hNJ : ContDiffOn ℝ ∞ N (Icc 0 l') := hN.mono hJ
  have hJd : UniqueDiffOn ℝ (Icc 0 l') := uniqueDiffOn_Icc hl'.1
  have hdN : ∀ u ∈ Icc 0 l', 0 < derivWithin N (Icc 0 l') u := fun u hu => by
    rw [((hN.differentiableOn (by simp) u (hJ hu)).hasDerivWithinAt.mono hJ).derivWithin (hJd u hu)]
    exact hμsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact (hu.2.trans_lt hl'.2).trans_le (min_le_left _ _), hJ hu⟩
  have hmono : StrictMonoOn N (Icc 0 l') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 l') hNJ.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
    exact hdN u (Ioo_subset_Icc_self hu)
  have himg : N '' Icc 0 l' = Icc 0 (N l') := by
    rw [hNJ.continuousOn.image_Icc_of_monotoneOn hl'.1.le hmono.monotoneOn]
    simp [N]
  have hρ : 0 < N l' := by
    simpa [N] using hmono (left_mem_Icc.2 hl'.1.le) (right_mem_Icc.2 hl'.1.le) hl'.1
  have hinv : ∀ r ∈ Icc 0 (N l'), Function.invFunOn N (Icc 0 l') r ∈ Icc 0 l' ∧
      N (Function.invFunOn N (Icc 0 l') r) = r := fun r hr =>
    Function.invFunOn_pos (himg.symm.subset hr)
  set U := Function.invFunOn N (Icc 0 l')
  have hUmono : StrictMonoOn U (Icc 0 (N l')) := fun r hr r' hr' h =>
    (hmono.lt_iff_lt (hinv r hr).1 (hinv r' hr').1).1 (by rwa [(hinv r hr).2, (hinv r' hr').2])
  have hUimg : U '' Icc 0 (N l') = Icc 0 l' := by
    refine subset_antisymm (image_subset_iff.2 fun r hr => (hinv r hr).1) fun u hu => ?_
    have hm : N u ∈ Icc 0 (N l') := himg.subset (mem_image_of_mem N hu)
    exact ⟨N u, hm, hmono.injOn (hinv _ hm).1 hu (hinv _ hm).2⟩
  have hUc : ContinuousOn U (Icc 0 (N l')) := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h <;> rcases hr.2.eq_or_lt with h' | h'
    · exact absurd (h.trans h') hρ.ne
    · subst h
      refine continuousWithinAt_Icc_iff_Ici hρ |>.2 ?_
      refine hUmono.continuousWithinAt_right_of_image_mem_nhdsWithin
        (Icc_mem_nhdsGE hρ) ?_
      rw [hUimg, show U 0 = 0 from hmono.injOn (hinv 0 hr).1 (left_mem_Icc.2 hl'.1.le)
        ((hinv 0 hr).2.trans (zero_mul _).symm)]
      exact Icc_mem_nhdsGE hl'.1
    · subst h'
      refine continuousWithinAt_Icc_iff_Iic hρ |>.2 ?_
      refine hUmono.continuousWithinAt_left_of_image_mem_nhdsWithin
        (Icc_mem_nhdsLE hρ) ?_
      rw [hUimg, show U (N l') = l' from
        hmono.injOn (hinv _ hr).1 (right_mem_Icc.2 hl'.1.le) (hinv _ hr).2]
      exact Icc_mem_nhdsLE hl'.1
    · refine (hUmono.continuousAt_of_image_mem_nhds (Icc_mem_nhds h h') ?_).continuousWithinAt
      rw [hUimg]
      have h1 := (hinv r hr).1
      refine Icc_mem_nhds (h1.1.lt_of_ne fun e' => h.ne' ?_) (h1.2.lt_of_ne fun e' => h'.ne ?_)
      · rw [← (hinv r hr).2, ← e']
        simp [N]
      · rw [← (hinv r hr).2, e']
  have hUs : ContDiffOn ℝ ∞ U (Icc 0 (N l')) :=
    contDiffOn_of_comp_eq (uniqueDiffOn_Icc hρ) hJd contDiffOn_id hNJ hUc
      (fun r hr => (hinv r hr).1) (fun r hr => (hinv r hr).2) fun u hu => (hdN u hu).ne'
  set θ : ℝ → ℝ := fun u => (Complex.log (q u / v)).im + v.arg
  have hθ : ContDiffOn ℝ ∞ θ (Icc 0 l') := fun u hu => by
    refine ContDiffWithinAt.add ?_ contDiffWithinAt_const
    exact Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt u
      (((Complex.contDiffAt_log (n := ∞) (hne u (hJ hu)).2).restrict_scalars
          ℝ).comp_contDiffWithinAt
        (f := fun u => q u / v) u (((hq.mono (hJ.trans hIsub)) u hu).div_const v))
  have hpolar : ∀ u ∈ Icc 0 l', c u = argPoint (N u) (θ u) := fun u hu => by
    have hqn : q u ≠ 0 := (hne u (hJ hu)).1
    rw [show c u = u • q u from hgs 0 trivial u (hIsub (hJ hu))]
    simp only [N, θ, argPoint, Circle.coe_exp, Complex.log_im, Complex.ofReal_add,
      add_mul, Complex.exp_add, Complex.real_smul, Complex.ofReal_mul]
    have h1 := Complex.norm_mul_exp_arg_mul_I (q u / v)
    have h2 := Complex.norm_mul_exp_arg_mul_I v
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    rw [norm_div, Complex.ofReal_div, div_mul_eq_mul_div, div_eq_div_iff hvn hv] at h1
    rw [mul_assoc]
    congr 1
    apply mul_right_cancel₀ hvn
    linear_combination -h1 - (Complex.exp ((q u / v).arg * Complex.I) * ‖q u‖) * h2
  refine ⟨N l', hρ, θ ∘ U, hll.trans_le (min_le_right _ _),
    hθ.comp hUs fun r hr => (hinv r hr).1, fun x hx y hy h => ?_, hNJ.congr hnorm,
    hnorm _ (right_mem_Icc.2 hl'.1.le), fun r hr => ⟨U r, (hinv r hr).1, ?_, ?_⟩, fun u hu => ?_,
    ?_, fun u hu => ?_⟩
  · show ‖c x‖ < ‖c y‖
    rw [hnorm x hx, hnorm y hy]
    exact hmono hx hy h
  · rw [hpolar _ (hinv r hr).1, (hinv r hr).2]
    rfl
  · rw [hnorm _ (hinv r hr).1, (hinv r hr).2]
  · have hm : N u ∈ Icc 0 (N l') := himg.subset (mem_image_of_mem N hu)
    rw [hnorm u hu, Function.comp_apply, hmono.injOn (hinv _ hm).1 hu (hinv _ hm).2]
    exact hpolar u hu
  · have hU0 : U 0 = 0 := hmono.injOn (hinv 0 (left_mem_Icc.2 hρ.le)).1 (left_mem_Icc.2 hl'.1.le)
      ((hinv 0 (left_mem_Icc.2 hρ.le)).2.trans (zero_mul _).symm)
    simp only [Function.comp_apply, hU0, θ, hq0, div_self hv, Complex.log_one, Complex.zero_im,
        zero_add]
    exact argPoint_norm_arg v
  · rw [derivWithin_congr hnorm (hnorm u hu)]
    exact hdN u hu

end Canon

end
