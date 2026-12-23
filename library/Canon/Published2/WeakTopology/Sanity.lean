/-
Tests for the weak topology on differentiable maps.
-/
import Canon.Lemmas.Links2.WeakTopology.CompactOpen
import Canon.Lemmas.Links2.WeakTopology.NormedSpace
import Canon.Lemmas.Links2.WeakTopology.SmoothCompactOpen
import Canon.Models.SmoothConvergenceModel
import Canon.Published2.WeakTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the weak topology on differentiable maps

* For `r = 0` it is the compact-open topology, and for larger `r` it is finer.
* For `r = ∞` and manifolds without boundary it is the smooth compact-open topology, which is
  defined with all charts of the two atlases.
* Between normed spaces it is the topology of uniform convergence on compact sets of the derivatives
  up to the order `r`; for `r = ∞` its convergence is that of `Manifold.TendstoSmoothlyOn`.
* The waves `sin (n x) / n` tend to zero for `r = 0` and not for `r = 1`.
* The maps `t f` tend to zero as `t` does, on a space that need not be compact: the topology is the
  weak and not the strong one.
-/

namespace Published2.WeakTopologySanity

open Set Filter Topology
open scoped Manifold ContDiff

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **For maps of class `C⁰`** the weak topology is the compact-open topology. -/
theorem weakTopology_zero [LocallyCompactSpace M] : weakTopology I M I' N 0 =
    .induced (fun f => (⟨f, f.contMDiff.continuous⟩ : C(M, N))) inferInstance :=
  WeakTopology.zero_eq_induced

/-- **The weak topology is finer than the compact-open topology.** -/
theorem continuous_forget [LocallyCompactSpace M] (r : ℕ∞) :
    Continuous[weakTopology I M I' N r, _] fun f => (⟨f, f.contMDiff.continuous⟩ : C(M, N)) :=
  WeakTopology.continuous_toContinuousMap

/-- **Smooth maps.** For `r = ∞` the weak topology on the maps between manifolds without boundary is
the smooth compact-open topology, for which all charts are used. -/
theorem weakTopology_top {n : ℕ} (M N : SmoothMfld n) :
    weakTopology (𝓡 n) M.carrier (𝓡 n) N.carrier ⊤ =
      .induced (fun f => (f : M.carrier → N.carrier)) (M.smoothCompactOpen N) :=
  WeakTopology.eq_induced_smoothCompactOpen M N

end Manifold

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Convergence** is uniform convergence on compact sets of the derivatives up to order `r`. -/
theorem tendsto_iff {r : ℕ∞} {ι : Type*} {p : Filter ι} (f : ι → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯)
    (g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Tendsto f p (@nhds _ (weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r) g) ↔
      ∀ k : ℕ, k ≤ r → ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k g) p K :=
  WeakTopology.tendsto_iff f g

/-- **For `r = ∞`** convergence is smooth convergence, as defined for maps to a manifold. -/
theorem tendsto_top_iff [LocallyCompactSpace E] {ι : Type*} {p : Filter ι}
    (f : ι → C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) (g : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Tendsto f p (@nhds _ (weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F ⊤) g) ↔
      Manifold.TendstoSmoothlyOn 𝓘(ℝ, F) (fun i => f i) g p univ := by
  rw [WeakTopology.tendsto_iff, Manifold.tendstoSmoothlyOn_model_iff]
  simp only [iteratedFDerivWithin_univ, le_top, true_imp_iff, nhdsWithin_univ, subset_univ,
    true_and]
  constructor
  · refine fun h => ⟨g.contMDiff.contDiff.contDiffOn, fun z _ => ?_⟩
    obtain ⟨K, hK, hz⟩ := exists_compact_mem_nhds z
    exact ⟨K, hz, .of_forall fun i z _ => (f i).contMDiff.contDiff.contDiffAt.contDiffWithinAt,
      fun k => h k K hK⟩
  · refine fun h k K hK => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      fun u hu z _ => ?_
    obtain ⟨t, ht, -, h'⟩ := h.2 z trivial
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h' k u hu⟩

/-- The inclusion of the `C^r` maps in the `C^s` maps, for `s ≤ r`, is continuous. -/
theorem continuous_of_le {r s : ℕ∞} (h : s ≤ r) :
    Continuous[weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r, weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F s]
      fun f => ⟨f, f.contMDiff.of_le (by exact_mod_cast h)⟩ := by
  rw [WeakTopology.eq_iInf_induced (r := s)]
  exact continuous_iInf_rng.2 fun k => continuous_iInf_rng.2 fun hk => continuous_induced_rng.2
    (WeakTopology.continuous_derivative (hk.trans h))

/-- **Scalar multiples**: the multiples `t f` of a map depend continuously on `t`, also on a space
that is not compact. -/
theorem continuous_smul [LocallyCompactSpace E] {r : ℕ∞} (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Continuous[_, weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r] fun t : ℝ =>
      ⟨fun x => t • f x, (f.contMDiff.contDiff.const_smul t).contMDiff⟩ := by
  refine (WeakTopology.continuous_iff _).2 fun k hk => ?_
  have hf : ContDiff ℝ k f := f.contMDiff.contDiff.of_le (by exact_mod_cast hk)
  have e : ∀ q : ℝ × E, iteratedFDeriv ℝ k (fun x => q.1 • f x) q.2 =
      q.1 • iteratedFDeriv ℝ k f q.2 := fun q => iteratedFDeriv_const_smul_apply' hf.contDiffAt
  exact (continuous_fst.smul ((hf.continuous_iteratedFDeriv le_rfl).comp continuous_snd)).congr
    fun q => (e q).symm

end NormedSpace

/-- **The waves** `sin (n x) / n` tend to zero as continuous maps. -/
theorem tendsto_wave (f : ℕ → C^(0 : ℕ∞)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (g : C^(0 : ℕ∞)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∀ n x, f n x = Real.sin ((n + 1) * x) / (n + 1))
    (hg : ∀ x, g x = 0) : Tendsto f atTop (@nhds _ (weakTopology 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ 0) g) := by
  refine (WeakTopology.tendsto_iff _ _).2 fun k hk K _ => ?_
  obtain rfl : k = 0 := by simpa using hk
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop n] with i hi x _
  rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, hf, hg, zero_sub, norm_neg,
    norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
  refine lt_of_le_of_lt ?_ hn
  gcongr
  exact Real.abs_sin_le_one _

/-- **The waves do not tend to zero as `C¹` maps**: their derivatives at the origin are `1`. -/
theorem not_tendsto_wave (f : ℕ → C^(1 : ℕ∞)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (g : C^(1 : ℕ∞)⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∀ n x, f n x = Real.sin ((n + 1) * x) / (n + 1))
    (hg : ∀ x, g x = 0) :
    ¬ Tendsto f atTop (@nhds _ (weakTopology 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ 1) g) := fun h => by
  have h1 := (((WeakTopology.tendsto_iff _ _).1 h 1 le_rfl {0} isCompact_singleton).tendsto_at
    (mem_singleton 0)).norm
  have hd : ∀ n : ℕ, deriv (f n) 0 = 1 := fun n => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).div_const ((n : ℝ) + 1)
    rw [funext (hf n)]
    refine this.deriv.trans ?_
    simp [hn]
  have h0 : deriv g 0 = 0 := by
    rw [show (g : ℝ → ℝ) = fun _ => 0 from funext hg, deriv_const]
  simp only [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, hd, h0] at h1
  exact absurd (tendsto_nhds_unique h1 tendsto_const_nhds) (by norm_num)

end Published2.WeakTopologySanity
