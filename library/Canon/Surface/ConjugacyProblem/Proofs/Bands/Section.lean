/-
A curve near its crossing with the core of a band, in lifted band coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Crossings in band coordinates

Near a crossing with the core of a band a lift of a transverse curve runs through the lifted
band, each small height once, with the sign of the height fixed on either side of the crossing,
and no other part of the curve is near.

## Main results

* `NormalSurfaces.Conjugacy.exists_crossingSection`
* `NormalSurfaces.Conjugacy.exists_sectionPoint`: the one crossing with each near parallel.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {E : Type} [TopologicalSpace E] {p : E → F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A lift of a band is an open map. -/
theorem isOpenMap_bandLift (hp : IsCoveringMap p) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {B : C(ℝ × ℝ, E)} (hB : ∀ q, p (B q) = e q) : IsOpenMap B := by
  refine (IsLocalHomeomorph.of_comp ?_ hp.isLocalHomeomorph B.continuous).isOpenMap
  rw [show p ∘ B = e from funext hB]
  exact he.isLocalDiffeomorph.isLocalHomeomorph

omit [IsManifold (𝓡 2) ∞ F] in
/-- Near a crossing a lift of a curve is a section of the lifted band over the heights, and no
other part of the curve is there. -/
theorem exists_crossingSection (hp : IsCoveringMap p) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {B : C(ℝ × ℝ, E)} (hB : ∀ q, p (B q) = e q)
    {g : SimpleClosedCurve (𝓡 2) F} (ht : (he.parallel 0).IsTransverse g) {L : C(ℝ, E)}
    (hL : ∀ v, p (L v) = g v) {x₀ u : ℝ} (hx : L x₀ = B (u, 0)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 < δ ∧
      (∀ v ∈ Icc (x₀ - ρ) (x₀ + ρ),
        ∃ T, |T - u| < ρ₀ ∧ L v = B (T, bandHeight e (g v))) ∧
      (∀ v ∈ Icc (x₀ - ρ) (x₀ + ρ), v ≠ x₀ →
        0 < deriv (fun w => bandHeight e (g w)) x₀ * bandHeight e (g v) * (v - x₀)) ∧
      InjOn (fun w => bandHeight e (g w)) (Icc (x₀ - ρ) (x₀ + ρ)) ∧
      (∀ r, |r| < δ → ∃ v ∈ Ioo (x₀ - ρ) (x₀ + ρ), bandHeight e (g v) = r) ∧
      ∀ q : ℝ × ℝ, |q.1 - u| < δ → |q.2| < δ → e q ∈ g.range →
        ∃ v ∈ Icc (x₀ - ρ) (x₀ + ρ), L v = B q := by
  set y := fun w => bandHeight e (g w) with hy
  have hgx : g x₀ = e (u, 0) := by rw [← hL, hx, hB]
  have hy0 : y x₀ = 0 := by simp only [hy, hgx, he.bandHeight_apply]
  have hd : deriv y x₀ ≠ 0 :=
    (he.isTransverse_parallel_iff g 0).1 ht x₀ ⟨(u, 0), hgx.symm⟩ hy0
  have hs : HasStrictDerivAt y (deriv y x₀) x₀ :=
    (he.contDiffAt_height_comp g ⟨(u, 0), hgx.symm⟩).hasStrictDerivAt (by simp)
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph (L x₀)
  have hW : B '' (Ioo (u - ρ₀) (u + ρ₀) ×ˢ univ) ∈ 𝓝 (L x₀) :=
    (isOpenMap_bandLift hp he hB _ (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      ⟨(u, 0), ⟨⟨by linarith, by linarith⟩, trivial⟩, hx.symm⟩
  have h1 : ∀ᶠ v in 𝓝 x₀, L v ∈ φ.source ∧ L v ∈ B '' (Ioo (u - ρ₀) (u + ρ₀) ×ˢ univ) :=
    (L.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hφ)).and
      (L.continuous.continuousAt.eventually_mem hW)
  have h2 : ∀ᶠ v in 𝓝 x₀, v ≠ x₀ → 0 < deriv y x₀ * y v * (v - x₀) := by
    suffices h : ∀ᶠ v in 𝓝[≠] x₀, 0 < deriv y x₀ * y v * (v - x₀) from
      eventually_nhdsWithin_iff.1 h
    have hslope := hasDerivAt_iff_tendsto_slope.1 hs.hasDerivAt
    filter_upwards [(tendsto_const_nhds.mul hslope).eventually
      (eventually_gt_nhds (mul_self_pos.2 hd)), self_mem_nhdsWithin] with v hv hne
    have hne' : v - x₀ ≠ 0 := sub_ne_zero.2 hne
    have : y v = slope y x₀ v * (v - x₀) := by
      rw [slope_def_field, hy0, sub_zero, div_mul_cancel₀ _ hne']
    rw [this, show deriv y x₀ * (slope y x₀ v * (v - x₀)) * (v - x₀) =
      deriv y x₀ * slope y x₀ v * ((v - x₀) * (v - x₀)) by ring]
    exact mul_pos hv (mul_self_pos.2 hne')
  obtain ⟨ρ', hρ', hρs⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and
    (hs.eventually_left_inverse hd)))
  set ρ := min ρ₀ (ρ' / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hρ')
  have hin : ∀ v ∈ Icc (x₀ - ρ) (x₀ + ρ), dist v x₀ < ρ' := fun v hv => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2, min_le_right ρ₀ (ρ' / 2)]
  have hinj : InjOn y (Icc (x₀ - ρ) (x₀ + ρ)) := fun v hv w hw e' =>
    (hρs (hin v hv)).2.2.symm.trans ((congrArg _ e').trans (hρs (hin w hw)).2.2)
  -- all small heights are taken
  have himage : y '' Ioo (x₀ - ρ) (x₀ + ρ) ∈ 𝓝 (0 : ℝ) := by
    rw [← hy0, ← hs.map_nhds_eq hd]
    exact image_mem_map (Ioo_mem_nhds (by linarith) (by linarith))
  -- points of the curve near the crossing have parameters near it
  have hq0 : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), B q ∈ φ.source ∧
      (∀ t, g t = e q → ∃ m : ℤ, |t - x₀ - m| < ρ) :=
    (B.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds (hx ▸ hφ))).and
      (he.contMDiff.continuous.continuousAt.eventually (p := fun z => ∀ t, g t = z →
        ∃ m : ℤ, |t - x₀ - m| < ρ) (hgx ▸ g.eventually_exists_int_abs_sub_lt x₀ hρ))
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.eventually_nhds_iff.1 hq0
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.mem_nhds_iff.1 himage
  refine ⟨ρ, min δ₁ δ₂, hρ, min_le_left _ _, lt_min hδ₁ hδ₂, fun v hv => ?_,
    fun v hv => (hρs (hin v hv)).2.1, hinj, fun r hr => ?_, fun q h₁ h₂ hq => ?_⟩
  · obtain ⟨q, ⟨hq, -⟩, hqv⟩ := (hρs (hin v hv)).1.2
    refine ⟨q.1, abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
    have : bandHeight e (g v) = q.2 := by rw [← hL, ← hqv, hB, he.bandHeight_apply]
    rw [this]
    exact hqv.symm
  · exact hδ₂s (show r ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hr.trans_le (min_le_right _ _))
  · have hdist : dist q (u, (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _))
    obtain ⟨hqφ, hnear⟩ := hδ₁s hdist
    obtain ⟨t, ht'⟩ := hq
    obtain ⟨m, hm⟩ := hnear t ht'
    have hv : t - m ∈ Icc (x₀ - ρ) (x₀ + ρ) :=
      ⟨by linarith [(abs_lt.1 hm).1], by linarith [(abs_lt.1 hm).2]⟩
    refine ⟨t - m, hv, φ.injOn (hρs (hin _ hv)).1.1 hqφ ?_⟩
    rw [← hpφ, hL, hB, ← ht']
    simpa using g.periodic.sub_int_mul_eq (x := t) m

omit [IsManifold (𝓡 2) ∞ F] in
/-- The one crossing with each parallel near the core, near a given crossing. -/
theorem exists_sectionPoint (hp : IsCoveringMap p) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {B : C(ℝ × ℝ, E)} (hB : ∀ q, p (B q) = e q)
    {g : SimpleClosedCurve (𝓡 2) F} (ht : (he.parallel 0).IsTransverse g) {L : C(ℝ, E)}
    (hL : ∀ v, p (L v) = g v) {x₀ u : ℝ} (hx : L x₀ = B (u, 0)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ₀ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∃ v T, |v - x₀| < ρ₀ ∧ |T - u| < η ∧
      bandHeight e (g v) = r ∧ L v = B (T, r) ∧
        ∀ t, |t - u| ≤ η → e (t, r) ∈ g.range → ∃ m : ℤ, t = T + m := by
  obtain ⟨ρ, δ, hρ, hρρ₀, hδ, -, -, hinj, -, huniq⟩ :=
    exists_crossingSection hp he hB ht hL hx hρ₀
  set η := min ρ₀ (δ / 2)
  have hη : 0 < η := lt_min hρ₀ (half_pos hδ)
  obtain ⟨ρ', δ', hρ', hρ'η, hδ', hsect', -, -, hsurj', -⟩ :=
    exists_crossingSection hp he hB ht hL hx (ρ₀ := min η ρ) (lt_min hη hρ)
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  filter_upwards [eventually_abs_sub_lt (0 : ℝ) (lt_min hδ hδ')] with r hr
  rw [sub_zero, lt_min_iff] at hr
  obtain ⟨v, hv, hvr⟩ := hsurj' r hr.2
  obtain ⟨T, hT, hTv⟩ := hsect' v (Ioo_subset_Icc_self hv)
  rw [hvr] at hTv
  have hvρ : v ∈ Icc (x₀ - ρ) (x₀ + ρ) :=
    ⟨by linarith [hv.1, hρ'η, min_le_right η ρ], by linarith [hv.2, hρ'η, min_le_right η ρ]⟩
  refine ⟨v, T, ?_, hT.trans_le (min_le_left _ _), hvr, hTv, fun t ht' hte => ?_⟩
  · rw [abs_lt]
    constructor <;>
      linarith [hv.1, hv.2, hρ'η, min_le_left η ρ, (min_le_left ρ₀ (δ / 2) : η ≤ ρ₀)]
  · obtain ⟨w, hw, hwB⟩ := huniq (t, r)
      (lt_of_le_of_lt (ht'.trans (min_le_right _ _)) (half_lt_self hδ)) hr.1 hte
    have hwr : bandHeight e (g w) = r := by rw [← hL, hwB, hB, he.bandHeight_apply]
    rw [hinj hw hvρ (hwr.trans hvr.symm), hTv] at hwB
    exact (he.injective_mod (T, r) (t, r) (by rw [← hB, ← hB, hwB])).2

end NormalSurfaces.Conjugacy

end
