import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Resting parameters of a link

A closed set of parameters over which the shadow is immersed and one to one has a periodic open
neighbourhood with the same properties, and a periodic weight vanishes near the set and is one
outside the neighbourhood.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

/-- A periodic weight with values in `[0, 1]` vanishes near a closed periodic set and is one
outside an open periodic set around it. -/
theorem exists_periodic_cutoff {R O : Set ℝ} (hR : IsClosed R) (hO : IsOpen O) (hRO : R ⊆ O)
    (hRper : Periodic (· ∈ R) 1) (hOper : Periodic (· ∈ O) 1) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ R, ∀ᶠ t' in 𝓝 t, ρ t' = 0) ∧ ∀ t, ρ t ≠ 1 → t ∈ O := by
  classical
  have hb : ∀ b : R, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ t, 0 ≤ g t) ∧ 0 < g b ∧
      ∀ t, g t ≠ 0 → t ∈ O := by
    rintro ⟨b, hb⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO b (hRO hb)
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := Skein.exists_periodic_bump hδ b
    refine ⟨g, h1, h2, h3, h4, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := h5 t (subset_tsupport _ ht)
    have e : (t - (k : ℝ) ∈ O) = (t ∈ O) := by
      have h := hOper.sub_int_mul_eq (x := t) k
      rwa [mul_one] at h
    exact e ▸ hball (by rwa [Metric.mem_ball, Real.dist_eq])
  choose g hgs hgp hg0 hgb hgO using hb
  have hfract : ∀ t, (Int.fract t ∈ R) = (t ∈ R) := fun t => by
    have h := hRper.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h
  have hK : IsCompact (R ∩ Icc 0 1) := isCompact_Icc.inter_left hR
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun b : R => {t | 0 < g b t})
    (fun b => isOpen_lt continuous_const (hgs b).continuous)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht.1⟩, hgb ⟨t, ht.1⟩⟩
  let ψ : ℝ → ℝ := fun t => ∑ b ∈ S, g b t
  have hψ : ContDiff ℝ ∞ ψ := ContDiff.sum fun b _ => hgs b
  have hψp : Periodic ψ 1 := fun t => Finset.sum_congr rfl fun b _ => hgp b t
  have hψfract : ∀ t, ψ (Int.fract t) = ψ t := fun t => by
    have h := hψp.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h
  have hψR : ∀ t ∈ R, 0 < ψ t := fun t ht => by
    have hmem : Int.fract t ∈ R ∩ Icc 0 1 := by
      refine ⟨?_, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      exact (hfract t).mpr ht
    obtain ⟨b, hbS, hbt⟩ := mem_iUnion₂.1 (hS hmem)
    have e : ψ (Int.fract t) = ψ t := hψfract t
    exact e ▸ Finset.sum_pos' (fun c _ => hg0 c _) ⟨b, hbS, hbt⟩
  obtain ⟨c, hc, hcR⟩ : ∃ c > 0, ∀ t ∈ R ∩ Icc 0 1, c ≤ ψ t := by
    rcases (R ∩ Icc 0 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => (h ▸ ht).elim⟩
    · obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn h hψ.continuous.continuousOn
      exact ⟨ψ t, hψR t ht.1, fun t' ht' => hmin ht'⟩
  refine ⟨fun t => 1 - Real.smoothTransition (2 * ψ t / c),
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hψ).div_const c)),
    fun t => by simp only [hψp t], fun t => ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      by linarith [Real.smoothTransition.nonneg (2 * ψ t / c)]⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hct : c / 2 < ψ t := by
      have e : ψ (Int.fract t) = ψ t := hψfract t
      linarith [hcR _ ⟨(hfract t).mpr ht, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
    filter_upwards [hψ.continuous.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hct)] with t' h'
    rw [mem_Ioi] at h'
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hc).2 (by linarith)), sub_self]
  · by_contra hO'
    refine ht ?_
    have h0 : ψ t = 0 := Finset.sum_eq_zero fun b _ => by_contra fun h => hO' (hgO b t h)
    simp [h0, Real.smoothTransition.zero]

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {p : M → F}

/-- Closed periodic sets of parameters over which the shadow is immersed and one to one lie in
open periodic sets with the same properties. -/
theorem exists_open_oneToOne (hp : ContMDiff J I ∞ p) (L : FramedLink J M)
    {R : Fin L.numComponents → Set ℝ} (hR : ∀ i, IsClosed (R i))
    (hRper : ∀ i, Periodic (· ∈ R i) 1)
    (himm : ∀ i, ∀ t ∈ R i, L.shadowVelocity I p i t ≠ 0)
    (hone : ∀ i j, ∀ s ∈ R i, ∀ t ∈ R j, p (L.curve i s) = p (L.curve j t) →
      L.curve i s = L.curve j t) :
    ∃ O : Fin L.numComponents → Set ℝ, (∀ i, IsOpen (O i)) ∧ (∀ i, Periodic (· ∈ O i) 1) ∧
      (∀ i, R i ⊆ O i) ∧ (∀ i, ∀ t ∈ O i, L.shadowVelocity I p i t ≠ 0) ∧
      ∀ i j, ∀ s ∈ O i, ∀ t ∈ O j, p (L.curve i s) = p (L.curve j t) →
        L.curve i s = L.curve j t := by
  let P : Set ((Fin L.numComponents × ℝ) × Fin L.numComponents × ℝ) :=
      {z | p (L.curve z.1.1 z.1.2) = p (L.curve z.2.1 z.2.2) →
    L.curve z.1.1 z.1.2 = L.curve z.2.1 z.2.2}
  set K : Set (Fin L.numComponents × ℝ) := ⋃ i, {i} ×ˢ (R i ∩ Icc 0 1)
  have hK : IsCompact K :=
    isCompact_iUnion fun i => isCompact_singleton.prod (isCompact_Icc.inter_left (hR i))
  have hcont : ∀ i, Continuous fun t => p (L.curve i t) := fun i =>
    hp.continuous.comp (L.contMDiff_curve i).continuous
  -- near two parameters of the set
  have hP : ∀ z ∈ K ×ˢ K, P ∈ 𝓝 z := by
    rintro ⟨⟨i, s⟩, j, t⟩ ⟨hi, hj⟩
    obtain ⟨i', rfl, hs⟩ : ∃ i', i = i' ∧ s ∈ R i' := by
      obtain ⟨i', hi', hs⟩ := mem_iUnion.1 hi
      exact ⟨i', hi', hs.1⟩
    obtain ⟨j', rfl, ht⟩ : ∃ j', j = j' ∧ t ∈ R j' := by
      obtain ⟨j', hj', ht⟩ := mem_iUnion.1 hj
      exact ⟨j', hj', ht.1⟩
    have hfst : ∀ᶠ z : (Fin L.numComponents × ℝ) × Fin L.numComponents × ℝ in
        𝓝 ((i, s), (j, t)), z.1.1 = i ∧ z.2.1 = j :=
      ((continuous_fst.comp continuous_fst).tendsto' _ i rfl).eventually
        ((isOpen_discrete {i}).mem_nhds rfl) |>.and
      (((continuous_fst.comp continuous_snd).tendsto' _ j rfl).eventually
        ((isOpen_discrete {j}).mem_nhds rfl))
    have hpair : Continuous fun z : (Fin L.numComponents × ℝ) × Fin L.numComponents × ℝ =>
      (z.1.2, z.2.2) := by fun_prop
    by_cases e : p (L.curve i s) = p (L.curve j t)
    · obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective i j s t (hone i j s hs t ht e)
      have hshift : Continuous fun q : ℝ × ℝ => (q.1, q.2 - k) := by fun_prop
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, s + k),
          p (L.curve i q.1) = p (L.curve i (q.2 - k)) → q.1 = q.2 - k :=
        (hshift.tendsto' (s, s + k) (s, s) (by simp)).eventually
          (eventually_eq_of_shadow_eq hp i (himm i s hs))
      filter_upwards [hfst, (hpair.tendsto' ((i, s), (i, s + k)) (s, s + k) rfl).eventually hev]
        with z ⟨h1, h2⟩ hz
      rintro (e' : p (L.curve z.1.1 z.1.2) = p (L.curve z.2.1 z.2.2))
      show L.curve z.1.1 z.1.2 = L.curve z.2.1 z.2.2
      have hper : L.curve i (z.2.2 - k) = L.curve i z.2.2 := by
        simpa using (L.periodic_curve i).sub_int_mul_eq (x := z.2.2) k
      rw [h1, h2] at e' ⊢
      rw [hz (by rw [e', hper]), hper]
    · filter_upwards [hfst, (hpair.tendsto' ((i, s), (j, t)) (s, t) rfl).eventually
        ((((hcont i).comp continuous_fst).prodMk ((hcont j).comp continuous_snd)).continuousAt
          |>.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds e))] with z ⟨h1, h2⟩ hz e'
      rw [h1, h2] at e'
      exact (hz e').elim
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK isOpen_interior
    fun z hz => mem_interior_iff_mem_nhds.2 (hP z hz)
  -- immersion is an open condition
  have hopen : ∀ i, IsOpen {t | L.shadowVelocity I p i t ≠ 0} := fun i => by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    set x := p (L.curve i t)
    set γ := fun u => p (L.curve i u)
    have hγ : ContMDiff 𝓘(ℝ) I ∞ γ := hp.comp (L.contMDiff_curve i)
    have hd : ∀ u, γ u ∈ (extChartAt I x).source →
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ u) (curveVelocity I γ u) =
          deriv (extChartAt I x ∘ γ) u := fun u hu =>
      Skein.mfderiv_extChartAt_curveVelocity ((hγ u).mdifferentiableAt (by simp)) hu
    have hsrc : γ t ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hcd : ContDiffAt ℝ ∞ (extChartAt I x ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp t (hγ t))
    have hne : deriv (extChartAt I x ∘ γ) t ≠ 0 := fun h => ht
      (Skein.injective_mfderiv_extChartAt hsrc (((hd t hsrc).trans h).trans (map_zero _).symm))
    filter_upwards [(hγ.continuous.continuousAt.eventually_mem
      ((isOpen_extChartAt_source x).mem_nhds hsrc)),
      ((hcd.derivWithin (n := ∞) (m := ∞) (by simp)).continuousAt.eventually_mem
        (isOpen_compl_singleton.mem_nhds hne))] with u hu hu' h0
    refine hu' ?_
    rw [mem_singleton_iff, ← hd u hu, show curveVelocity I γ u = 0 from h0, map_zero]
    rfl
  refine ⟨fun i => (⋃ k : ℤ, (fun t => (i, t - (k : ℝ))) ⁻¹' (u ∩ v)) ∩
    {t | L.shadowVelocity I p i t ≠ 0}, fun i => ?_, fun i t => ?_, fun i t ht => ⟨?_, himm i t ht⟩,
    fun i t ht => ht.2, fun i j s hs t ht e => ?_⟩
  · exact (isOpen_iUnion fun k => (hu.inter hv).preimage (by fun_prop)).inter (hopen i)
  · have hvel : L.shadowVelocity I p i (t + 1) = L.shadowVelocity I p i t := by
      have hd : MDifferentiableAt 𝓘(ℝ) I (fun u => p (L.curve i u)) (t + 1) :=
        ((hp.comp (L.contMDiff_curve i)) _).mdifferentiableAt (by simp)
      have he : (fun u => p (L.curve i u)) = (fun u => p (L.curve i u)) ∘ fun u => u + 1 :=
        funext fun u => (congrArg p (L.periodic_curve i u)).symm
      show curveVelocity I _ (t + 1) = curveVelocity I _ t
      conv_rhs => rw [he, curveVelocity_comp (h := fun u : ℝ => u + 1) hd (by fun_prop)]
      rw [deriv_add_const, deriv_id'', one_smul]
    refine propext (and_congr ?_ (not_congr ?_))
    · simp only [mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k - 1, by push_cast; rwa [show t - ((k : ℝ) - 1) = t + 1 - k by ring]⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by push_cast; rwa [show t + 1 - ((k : ℝ) + 1) = t - k by ring]⟩
    · rw [hvel]
  · have e : (t - (⌊t⌋ : ℝ) ∈ R i) = (t ∈ R i) := by
      have h := (hRper i).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at h
    have hmem : (i, t - (⌊t⌋ : ℝ)) ∈ K := mem_iUnion.2
      ⟨i, rfl, e.mpr ht, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    exact mem_iUnion.2 ⟨⌊t⌋, hKu hmem, hKv hmem⟩
  · obtain ⟨a, ha, -⟩ := mem_iUnion.1 hs.1
    obtain ⟨b, -, hb⟩ := mem_iUnion.1 ht.1
    have es : L.curve i (s - a) = L.curve i s := by
      simpa using (L.periodic_curve i).sub_int_mul_eq (x := s) a
    have et : L.curve j (t - b) = L.curve j t := by
      simpa using (L.periodic_curve j).sub_int_mul_eq (x := t) b
    have := interior_subset (huv (⟨ha, hb⟩ : ((i, s - (a : ℝ)), (j, t - (b : ℝ))) ∈ u ×ˢ v))
    simp only [P, mem_ofPred_eq, es, et] at this
    exact this e

end FramedLink

end Canon
