/-
Tests for convergence modulo bubbling.
-/
import Canon.FloerAnalysis.Energy.Sanity
import Canon.Geometry.Manifold.SmoothConvergence.Sanity
import Canon.Lemmas.Links2.ModuloBubbling.HalfPlaneDiscs
import Canon.Lemmas.Links2.ModuloBubbling.SmallEnergy
import Canon.Models.SmoothConvergenceModel
import Canon.Published2.ModuloBubbling

/-!
# Tests for convergence modulo bubbling

* Without bubbling points it is smooth convergence.
* The energy that is lost: every bubbling point takes one quantum.
* There is no bubbling where the maps converge smoothly.
* Example: the holomorphic discs `z ↦ (n z - i) / (n z + i)` of the closed upper half plane tend to
  the constant disc `1`, and a disc of energy `π` bubbles off at the origin.  On the open half plane
  there is no bubbling.
-/

namespace Published2.ModuloBubbling.Sanity

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff ENNReal Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x}
  {ħ : ℝ≥0∞} {Ω : Set ℂ} {Z : Finset ℂ} {u : ℕ → ℂ → M} {v : ℂ → M}

/-- Without bubbling points the maps converge smoothly. -/
theorem tendstoModuloBubbling_empty_iff :
    TendstoModuloBubbling g ħ Ω ∅ u v ↔ Manifold.TendstoSmoothlyOn I u v atTop Ω :=
  ⟨fun h => by simpa using h.tendsto, fun h => ⟨by simp, by simpa using h, by simp⟩⟩

/-- Every bubbling point takes a quantum of energy, so that there are at most `C / ħ` of them if the
energies of the maps are at most `C`. -/
theorem card_mul_le (hΩ : MeasurableSet Ω) (h : TendstoModuloBubbling g ħ Ω Z u v) :
    Z.card * ħ ≤ liminf (fun n => energy g Ω (u n)) atTop := by
  obtain ⟨U, hU, hdisj⟩ := Z.finite_toSet.t2_separation
  choose ε hε hεU using fun z => Metric.isOpen_iff.1 (hU z).2 z (hU z).1
  have hle : ∀ n, ∑ z ∈ Z, energy g (Ω ∩ ball z (ε z)) (u n) ≤ energy g Ω (u n) := fun n => by
    simp only [energy]
    rw [← Finset.mul_sum, ← lintegral_biUnion_finset
      (hdisj.mono fun z => inter_subset_right.trans (hεU z))
      fun z _ => hΩ.inter measurableSet_ball]
    exact mul_le_mul' le_rfl (lintegral_mono_set (iUnion₂_subset fun z _ => inter_subset_left))
  calc Z.card * ħ = ∑ z ∈ Z, ħ := by simp
    _ ≤ ∑ z ∈ Z, liminf (fun n => energy g (Ω ∩ ball z (ε z)) (u n)) atTop :=
      Finset.sum_le_sum fun z hz => h.le_energy z hz _ (hε z)
    _ ≤ liminf (fun n => ∑ z ∈ Z, energy g (Ω ∩ ball z (ε z)) (u n)) atTop := by
      simp only [liminf_eq_iSup_iInf_of_nat]
      rw [ENNReal.finsetSum_iSup_of_monotone fun z m n hmn =>
        biInf_mono fun k hk => hmn.trans hk]
      exact iSup_mono fun m => le_iInf₂ fun n hn => Finset.sum_le_sum fun z _ => iInf₂_le n hn
    _ ≤ liminf (fun n => energy g Ω (u n)) atTop := liminf_le_liminf (.of_forall hle)

/-- There is no bubbling where the maps converge smoothly. -/
theorem notMem_of_tendstoSmoothlyOn (hħ : ħ ≠ 0) (h : TendstoModuloBubbling g ħ Ω Z u v) {U : Set ℂ}
    {w : ℂ → M} (hw : Manifold.TendstoSmoothlyOn I u w atTop U) {z : ℂ} (hz : U ∈ 𝓝 z) :
    z ∉ Z := fun hzZ => by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (pos_iff_ne_zero.2 hħ)
  obtain ⟨ε, hε, hlt⟩ := exists_eventually_energy_lt g hw hz hδ.ne'
  refine (hδ'.trans_le (h.le_energy z hzZ ε hε)).not_ge ?_
  refine liminf_le_of_frequently_le' (hlt.mono fun n hn => ?_).frequently
  exact (EnergySanity.energy_mono g inter_subset_right _).trans hn.le

/-- On an open domain maps that converge smoothly do not bubble. -/
theorem eq_empty_of_tendstoSmoothlyOn (hħ : ħ ≠ 0) (hΩ : IsOpen Ω) {w : ℂ → M}
    (hw : Manifold.TendstoSmoothlyOn I u w atTop Ω) (h : TendstoModuloBubbling g ħ Ω Z u v) :
    Z = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hz =>
    notMem_of_tendstoSmoothlyOn hħ h hw (hΩ.mem_nhds (h.subset hz)) hz

end General

section Example

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x}

/-- Outside of the origin the maps converge to the constant `1`, with all derivatives. -/
theorem tendstoSmoothlyOn_scaledCayley {Ω : Set ℂ} (hΩ : UniqueDiffOn ℝ Ω) (h0 : (0 : ℂ) ∉ Ω) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) scaledCayley (fun _ => 1) atTop Ω := by
  have hU : IsOpen {x : ℝ × ℂ | x.2 + x.1 * Complex.I ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1 : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  have hF : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (x.2 - x.1 * Complex.I) * (x.2 + x.1 * Complex.I)⁻¹)
      {x : ℝ × ℂ | x.2 + x.1 * Complex.I ≠ 0} :=
    (contDiff_snd.sub hc).contDiffOn.mul ((contDiff_snd.add hc).contDiffOn.inv fun _ hx => hx)
  have hne : ∀ z ∈ Ω, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have h := Manifold.tendstoSmoothlyOn_of_contDiffOn hU hF
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))) hΩ
    fun z hz => show z + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 by simpa using hne z hz
  refine Manifold.tendstoSmoothlyOn_congr_eventually h ?_ fun z hz => by simp [hne z hz]
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : ∀ w : ℂ, z + (n : ℂ)⁻¹ * w = (n : ℂ)⁻¹ * (n * z + w) := fun w => by field_simp
  simp only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← div_eq_mul_inv, sub_eq_add_neg, ← mul_neg, e, e, mul_div_mul_left _ _ (inv_ne_zero hn'),
    scaledCayley, sub_eq_add_neg]

/-- Example. For the Euclidean metric the holomorphic discs `z ↦ (n z - i) / (n z + i)` of the
closed upper half plane converge to the constant `1` modulo a bubble of energy `π` at the origin. -/
theorem tendstoModuloBubbling_scaledCayley (hg : ∀ x v : ℂ, g.inner x v v = ‖v‖ ^ 2) :
    TendstoModuloBubbling g (ENNReal.ofReal Real.pi) {z : ℂ | 0 ≤ z.im} {0} scaledCayley
      fun _ => 1 := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hle : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} := fun z (hz : 0 < z.im) => hz.le
  refine ⟨by simp, tendstoSmoothlyOn_scaledCayley ((uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
    ⟨Complex.I, mem_interior.2 ⟨_, hle, ho, by simp⟩⟩).inter
    (Finset.finite_toSet _).isClosed.isOpen_compl) (by simp), ?_⟩
  simp only [Finset.mem_singleton, forall_eq]
  exact fun ε hε => pi_le_liminf_energy hg
    (isClosed_le continuous_const Complex.continuous_im).measurableSet hle subset_rfl hε

/-- On the open half plane the same maps converge without bubbling. -/
theorem eq_empty_of_open {ħ : ℝ≥0∞} (hħ : ħ ≠ 0) {Z : Finset ℂ}
    (h : TendstoModuloBubbling g ħ {z : ℂ | 0 < z.im} Z scaledCayley fun _ => 1) : Z = ∅ :=
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  eq_empty_of_tendstoSmoothlyOn hħ ho (tendstoSmoothlyOn_scaledCayley ho.uniqueDiffOn (by simp)) h

end Example

end Published2.ModuloBubbling.Sanity
