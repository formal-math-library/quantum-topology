import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.RayLimit

/-!
# The limit of a maximal family at almost every isometry

Limits in measure become limits almost everywhere along a subsequence.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.ae_moebiusAtInfinity_ne`: almost no isometry carries `∞`
  to a given point.
* `KashaevVolumeConjecture.VolumeRigidity.IsMaximalFamily.exists_seq`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations Filter Topology MeasureTheory Measure Canon.UpperHalfSpace3
open PreBloch (crossRatio)
open scoped MatrixGroups OnePoint Pointwise

namespace KashaevVolumeConjecture.VolumeRigidity

attribute [local instance] borelSpecialLinear

/-- The isometries that fix `∞` have measure zero. -/
theorem haar_entry_eq_zero : haar {h : SL(2, ℂ) | h.1 1 0 = 0} = 0 := by
  have hc : Continuous fun h : SL(2, ℂ) => h.1 1 0 :=
    (continuous_apply_apply 1 0).comp continuous_subtype_val
  by_contra h
  have h1 := div_mem_nhds_one_of_haar_pos haar {h : SL(2, ℂ) | h.1 1 0 = 0}
    (isClosed_singleton.preimage hc).measurableSet (pos_iff_ne_zero.2 h)
  let u : ℂ → SL(2, ℂ) := fun t => ⟨!![1, 0; t, 1], by simp⟩
  have hu : Continuous u := Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _
  have e : u 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 := hu.continuousAt.preimage_mem_nhds (e.symm ▸ h1)
  have h3 : ∀ᶠ t : ℂ in 𝓝[≠] 0, False := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with t ht ht0
    obtain ⟨a, ha, b, hb, e⟩ := ht
    have e' : ((u t).1 * b.1) 1 0 = a.1 1 0 :=
      congrArg (fun g : SL(2, ℂ) => g.1 1 0) (show u t * b = a by rw [← e]; simp)
    have hb' := b.2
    rw [Matrix.det_fin_two] at hb'
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e'
    simp only [Set.mem_ofPred_eq] at ha hb
    have h4 : t * b.1 0 0 = 0 := by simpa [u, ha, hb] using e'
    rcases mul_eq_zero.1 h4 with h4 | h4
    · exact ht0 h4
    · simp [h4, hb] at hb'
  exact h3.exists.elim fun _ => id

/-- Almost no isometry carries `∞` to a given point. -/
theorem ae_moebiusAtInfinity_ne (k : SL(2, ℂ)) (p : OnePoint ℂ) :
    ∀ᵐ h : SL(2, ℂ) ∂haar, moebiusAtInfinity (k * h) ∞ ≠ p := by
  obtain ⟨m, rfl⟩ : ∃ m, moebiusAtInfinity m ∞ = p := by
    induction p using OnePoint.rec with
    | infty => exact ⟨1, moebiusAtInfinity_one _⟩
    | coe z => exact ⟨lineMatrix z, moebiusAtInfinity_lineMatrix z⟩
  refine (ae_iff.2 ?_ : ∀ᵐ h : SL(2, ℂ) ∂haar, (m⁻¹ * k * h).1 1 0 ≠ 0).mono fun h hh e => ?_
  · simp only [ne_eq, not_not]
    exact (measure_preimage_mul haar (m⁻¹ * k) _).trans haar_entry_eq_zero
  · have e1 : moebiusAtInfinity (m⁻¹ * k * h) ∞ = ∞ := by
      rw [mul_assoc, moebiusAtInfinity_mul, e, ← moebiusAtInfinity_mul, inv_mul_cancel,
        moebiusAtInfinity_one]
    rw [moebiusAtInfinity_infty_of_ne hh] at e1
    exact OnePoint.coe_ne_infty _ e1

variable {μ : Measure SL(2, ℂ)} [IsFiniteMeasure μ] {ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ}

/-- **For almost all isometries a maximal family is the identity in the limit**, along a
subsequence. -/
theorem IsMaximalFamily.exists_seq (hψ : IsMaximalFamily μ ψ) : ∃ ns : ℕ → ℕ, ∀ᵐ g ∂μ,
    ∀ᵐ h : SL(2, ℂ) ∂haar, Tendsto (fun k => crossRatio (ray ψ (lineMatrix 0) (ns k, g))
      (ray ψ 1 (ns k, g)) (ray ψ (lineMatrix 1) (ns k, g)) (ray ψ h (ns k, g))) atTop
        (𝓝 (h.1 0 0 / h.1 1 0)) := by
  let ν : Measure SL(2, ℂ) := (haar : Measure SL(2, ℂ)).toFinite
  have hν : ν ≪ haar := toFinite_absolutelyContinuous _
  let f : ℕ → SL(2, ℂ) × SL(2, ℂ) → ℂ := fun n q => crossRatio (ray ψ (lineMatrix 0) (n, q.1))
    (ray ψ 1 (n, q.1)) (ray ψ (lineMatrix 1) (n, q.1)) (ray ψ q.2 (n, q.1))
  let F : SL(2, ℂ) × SL(2, ℂ) → ℂ := fun q => q.2.1 0 0 / q.2.1 1 0
  have hentry : ∀ i j, Measurable fun h : SL(2, ℂ) => h.1 i j := fun i j => by
    have h : Continuous fun h : SL(2, ℂ) => h.1 i j :=
      (continuous_apply_apply i j).comp continuous_subtype_val
    exact h.measurable
  have hF : Measurable F :=
    ((hentry 0 0).comp measurable_snd).div ((hentry 1 0).comp measurable_snd)
  have hf : ∀ n, Measurable (f n) := fun n U _ => by
    have hc : Continuous fun q : SL(2, ℂ) × SL(2, ℂ) =>
        ![q.1 • lineMatrix 0 • axisPoint n, q.1 • (1 : SL(2, ℂ)) • axisPoint n,
          q.1 • lineMatrix 1 • axisPoint n, q.1 • q.2 • axisPoint n] := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · exact (continuous_orbitMap _).comp continuous_fst
      · exact (continuous_orbitMap _).comp continuous_fst
      · exact (continuous_orbitMap _).comp continuous_fst
      · simp only [← mul_smul]
        exact (continuous_orbitMap _).comp (continuous_fst.mul continuous_snd)
    exact hc.measurable (hψ.measurableSet n fun v => crossRatio (v 0) (v 1) (v 2) (v 3) ∈ U)
  have key : TendstoInMeasure (μ.prod ν) f atTop F := by
    intro ε hε
    have hS : ∀ n, MeasurableSet {q | ε ≤ edist (f n q) (F q)} := fun n =>
      measurableSet_le measurable_const ((hf n).edist hF)
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ => 0)
      (F := fun n h => μ ((fun g => (g, h)) ⁻¹' {q | ε ≤ edist (f n q) (F q)}))
      (fun _ => μ Set.univ) (fun n => measurable_measure_prodMk_right (hS n))
      (fun n => .of_forall fun h =>
        measure_mono (Set.subset_univ _)) (by simp) (hν.ae_le ?_)
    · simpa only [lintegral_zero, ← prod_apply_symm (hS _)] using hlim
    · filter_upwards [ae_moebiusAtInfinity_ne 1 OnePoint.infty] with h hh
      have h0 : h.1 1 0 ≠ 0 := fun h0 => hh (by
        rw [one_mul]
        exact (OnePoint.smul_infty_eq_ite _).trans (if_pos h0))
      refine ENNReal.tendsto_nhds_zero.2 fun η hη => (mem_measureLimit.1 ((hψ.hasRayLimit h0).2
        (Metric.eball_mem_nhds _ hε)) η hη).mono fun n hn => (measure_mono fun g hg => ?_).trans hn
      exact fun h1 => (not_lt.2 (show ε ≤ edist (f n (g, h)) (F (g, h)) from hg)) h1
  obtain ⟨ns, -, h⟩ := key.exists_seq_tendsto_ae
  refine ⟨ns, (ae_ae_of_ae_prod h).mono fun g hg => ?_⟩
  exact (absolutelyContinuous_toFinite haar).ae_le hg

end KashaevVolumeConjecture.VolumeRigidity
