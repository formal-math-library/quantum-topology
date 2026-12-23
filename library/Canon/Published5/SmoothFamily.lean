import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth maps that depend continuously on a parameter

A family of maps `G p : V → W` between real normed spaces, with a parameter `p` in a topological
space, is smooth at `p₀` when the maps near `p₀` are smooth and their derivatives of every order
converge to those of `G p₀`, locally uniformly in `V`.

## Main definitions

* `Published5.IsSmoothFamilyAt G p₀`: the family `G` is smooth at the parameter `p₀`.

## Main results

* `Published5.IsSmoothFamilyAt.comp`: composites of smooth families are smooth.
-/

open Filter Set
open scoped ContDiff Topology

namespace Published5

variable {P : Type*} [TopologicalSpace P] {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The family `G p : V → W` of maps is smooth at the parameter `p₀`: near `p₀` the maps are
smooth, and each derivative at `(p, x)` tends to the one at `(p₀, x₀)` as `(p, x)` tends to
`(p₀, x₀)`. -/
structure IsSmoothFamilyAt (G : P → V → W) (p₀ : P) : Prop where
  /-- The maps near `p₀` are smooth. -/
  contDiff : ∀ᶠ p in 𝓝 p₀, ContDiff ℝ ∞ (G p)
  /-- The derivatives converge. -/
  tendsto (k : ℕ) (x₀ : V) : Tendsto (fun q : P × V => iteratedFDeriv ℝ k (G q.1) q.2)
    (𝓝 (p₀, x₀)) (𝓝 (iteratedFDeriv ℝ k (G p₀) x₀))

namespace IsSmoothFamilyAt

variable {p₀ : P} {G G' : P → V → W} {H : P → W → U}

/-- The values converge. -/
theorem tendsto_apply (hG : IsSmoothFamilyAt G p₀) (x₀ : V) :
    Tendsto (fun q : P × V => G q.1 q.2) (𝓝 (p₀, x₀)) (𝓝 (G p₀ x₀)) := by
  have h := ((continuousMultilinearCurryFin0 ℝ V W).continuous.tendsto _).comp (hG.tendsto 0 x₀)
  simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using h

/-- One smooth map is a smooth family. -/
theorem const {g : V → W} (hg : ContDiff ℝ ∞ g) (p₀ : P) :
    IsSmoothFamilyAt (fun _ : P => g) p₀ :=
  ⟨Eventually.of_forall fun _ => hg, fun _ x₀ =>
    ((hg.continuous_iteratedFDeriv (mod_cast le_top)).tendsto x₀).comp continuous_snd.continuousAt⟩

/-- A family of constant maps is smooth when the constants depend continuously on the parameter. -/
theorem of_continuousAt {c : P → W} (hc : ContinuousAt c p₀) :
    IsSmoothFamilyAt (fun p (_ : V) => c p) p₀ := by
  refine ⟨Eventually.of_forall fun _ => contDiff_const, fun k x₀ => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    exact ((continuousMultilinearCurryFin0 ℝ V W).symm.continuous.tendsto _).comp
      (hc.tendsto.comp continuous_fst.continuousAt)
  · simp only [iteratedFDeriv_const_of_ne hk.ne']
    exact tendsto_const_nhds

/-- Sums of smooth families are smooth. -/
theorem add (hG : IsSmoothFamilyAt G p₀) (hG' : IsSmoothFamilyAt G' p₀) :
    IsSmoothFamilyAt (fun p x => G p x + G' p x) p₀ := by
  refine ⟨(hG.contDiff.and hG'.contDiff).mono fun p h => h.1.add h.2, fun k x₀ => ?_⟩
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have key : ∀ᶠ q : P × V in 𝓝 (p₀, x₀), iteratedFDeriv ℝ k (G q.1) q.2 +
      iteratedFDeriv ℝ k (G' q.1) q.2 = iteratedFDeriv ℝ k (fun x => G q.1 x + G' q.1 x) q.2 :=
    (continuous_fst.continuousAt.eventually (hG.contDiff.and hG'.contDiff)).mono fun q hq =>
      (fun_iteratedFDeriv_add_apply (hq.1.of_le hk).contDiffAt (hq.2.of_le hk).contDiffAt).symm
  have h0 := key.self_of_nhds
  dsimp only at h0
  rw [← h0]
  exact ((hG.tendsto k x₀).add (hG'.tendsto k x₀)).congr' key

/-- Composites of smooth families are smooth. -/
theorem comp (hH : IsSmoothFamilyAt H p₀) (hG : IsSmoothFamilyAt G p₀) :
    IsSmoothFamilyAt (fun p x => H p (G p x)) p₀ := by
  refine ⟨(hH.contDiff.and hG.contDiff).mono fun p h => h.1.comp h.2, fun k x₀ => ?_⟩
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have key : ∀ᶠ q : P × V in 𝓝 (p₀, x₀),
      (ftaylorSeries ℝ (H q.1) (G q.1 q.2)).taylorComp (ftaylorSeries ℝ (G q.1) q.2) k =
        iteratedFDeriv ℝ k (fun x => H q.1 (G q.1 x)) q.2 :=
    (continuous_fst.continuousAt.eventually (hH.contDiff.and hG.contDiff)).mono fun q hq =>
      (iteratedFDeriv_comp hq.1.contDiffAt hq.2.contDiffAt hk).symm
  have h0 := key.self_of_nhds
  dsimp only at h0
  rw [← h0]
  refine Tendsto.congr' key ?_
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  have hB := (c.compAlongOrderedFinpartitionL ℝ V W U).continuous_uncurry_of_multilinear
  have hval : Tendsto (fun q : P × V => (q.1, G q.1 q.2)) (𝓝 (p₀, x₀)) (𝓝 (p₀, G p₀ x₀)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (hG.tendsto_apply x₀)
  exact (hB.tendsto (_, fun i => _)).comp (((hH.tendsto c.length _).comp hval).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => hG.tendsto (c.partSize i) x₀))

/-- A family of linear maps is smooth when they depend continuously on the parameter. -/
theorem clm {L : P → V →L[ℝ] W} (hL : ContinuousAt L p₀) :
    IsSmoothFamilyAt (fun p x => L p x) p₀ := by
  have hL' : ContinuousAt (fun p => (L p, (0 : V))) p₀ := hL.prodMk continuousAt_const
  simpa using (const (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := W)).contDiff p₀).comp
    ((of_continuousAt hL').add (const (ContinuousLinearMap.inr ℝ (V →L[ℝ] W) V).contDiff p₀))

/-- The values converge uniformly on compact sets. -/
theorem eventually_norm_sub_lt (hG : IsSmoothFamilyAt G p₀) {K : Set V} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖G p x - G p₀ x‖ < ε :=
  hK.eventually_forall_of_forall_eventually (P := fun p x => ‖G p x - G p₀ x‖ < ε) fun x _ => by
    have h := (hG.tendsto_apply x).sub ((hG.contDiff.self_of_nhds.continuous.tendsto x).comp
      (continuous_snd.tendsto (p₀, x)))
    rw [sub_self] at h
    exact h.norm.eventually_lt_const (by rwa [norm_zero])

/-- The derivatives of the differences converge to zero uniformly on compact sets. -/
theorem eventually_norm_iteratedFDeriv_sub_lt (hG : IsSmoothFamilyAt G p₀) (k : ℕ) {K : Set V}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun x => G p x - G p₀ x) x‖ < ε := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have hG₀ := hG.contDiff.self_of_nhds
  filter_upwards [hG.contDiff, hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p x => ‖iteratedFDeriv ℝ k (G p) x - iteratedFDeriv ℝ k (G p₀) x‖ < ε) fun x _ => by
      have h := (hG.tendsto k x).sub (((hG₀.continuous_iteratedFDeriv hk).tendsto x).comp
        (continuous_snd.tendsto (p₀, x)))
      rw [sub_self] at h
      exact h.norm.eventually_lt_const (by rwa [norm_zero])] with p hp h x hx
  have h1 := h x hx
  rwa [← fun_iteratedFDeriv_sub_apply (hp.of_le hk).contDiffAt (hG₀.of_le hk).contDiffAt] at h1

end IsSmoothFamilyAt

end Published5
