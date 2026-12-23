import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingMap

/-!
# What the map of a plumbing does on the core

The map of a plumbing at a crossing of two components is injective on the core when the chart
meets the link in the crossing only, and it carries the crossing of longitude and meridian, framed
vertically, to the two components through the crossing.
-/

noncomputable section

open Bundle Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {hE : finrank ℝ E = 3} {L : FramedLink I M}
  {F : EuclideanSpace ℝ (Fin 3) → M}

lemma IsCircuit.mem_Ioo {u τ : ℝ → ℝ} {δ : ℝ} (h : IsCircuit u τ δ) (hδ : 0 ≤ δ) {θ : ℝ}
    (hθ : θ ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4)) : τ θ ∈ Ioo (u 1) (u (-1) + 1) := by
  have hm := strictMono_of_deriv_pos h.deriv_pos
  have e1 : τ (1 / 4) = u 1 := by rw [h.eq_start _ (by simpa using hδ)]; norm_num
  have e2 : τ (2 * π - 1 / 4) = u (-1) + 1 := by rw [h.eq_end _ (by simpa using hδ)]; norm_num
  exact ⟨e1 ▸ hm hθ.1, e2 ▸ hm hθ.2⟩

lemma IsCircuit.exists_eq {u τ : ℝ → ℝ} {δ : ℝ} (h : IsCircuit u τ δ) (hδ : 0 ≤ δ) {s : ℝ}
    (hs : s ∈ Icc (u 1) (u (-1) + 1)) :
    ∃ θ ∈ Icc (1 / 4 : ℝ) (2 * π - 1 / 4), τ θ = s := by
  have e1 : τ (1 / 4) = u 1 := by rw [h.eq_start _ (by simpa using hδ)]; norm_num
  have e2 : τ (2 * π - 1 / 4) = u (-1) + 1 := by rw [h.eq_end _ (by simpa using hδ)]; norm_num
  exact intermediate_value_Icc (by linarith [two_le_pi]) h.contDiff.continuous.continuousOn
    (by rwa [e1, e2])

lemma IsCircuit.injective_mod {u τ : ℝ → ℝ} {δ : ℝ} (h : IsCircuit u τ δ) (hδ : 0 ≤ δ)
    (hu : StrictMono u) {θ θ' : ℝ} (hθ : θ ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4))
    (hθ' : θ' ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4)) {k : ℤ} (hk : τ θ' = τ θ + k) : θ = θ' := by
  obtain ⟨a1, a2⟩ := h.mem_Ioo hδ hθ
  obtain ⟨b1, b2⟩ := h.mem_Ioo hδ hθ'
  have := hu (show (-1 : ℝ) < 1 by norm_num)
  have h1 : (-1 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  obtain rfl : k = 0 := by
    have : -1 < k := by exact_mod_cast h1
    have : k < 1 := by exact_mod_cast h2
    omega
  exact (strictMono_of_deriv_pos h.deriv_pos).injective (by simpa using hk.symm)

lemma IsCircuit.ne_param_add {u τ : ℝ → ℝ} {δ : ℝ} (h : IsCircuit u τ δ) (hδ : 0 ≤ δ)
    (hu : StrictMono u) {θ x : ℝ} (hθ : θ ∈ Ioo (1 / 4 : ℝ) (2 * π - 1 / 4))
    (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℤ) : τ θ ≠ u x + k := fun hk => by
  obtain ⟨a1, a2⟩ := h.mem_Ioo hδ hθ
  have h1 : (0 : ℝ) < k := by linarith [hu.monotone hx.2]
  have h2 : (k : ℝ) < 1 := by linarith [hu.monotone hx.1]
  have : 0 < k := by exact_mod_cast h1
  have : k < 1 := by exact_mod_cast h2
  omega

namespace CrossingData

variable (D : CrossingData hE o L F)

/-- The chart meets the link in the crossing only. -/
def MeetsInCrossing (L : FramedLink I M) (F : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ∀ q ∈ L.support, ∀ p, q.proj = F p → p ∈ crossingModel

lemma map_over {x : punctured × openUnitInterval} {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 4 : ℝ) (2 * π - 1 / 4))
    (hx : puncturedInclusion x = angleCover ((θ, 0), middleHeight)) :
    D.map x = (D.over.band (D.overParam θ)).proj := by
  show D.plumb (puncturedInclusion x) = _
  rw [hx, ← comp_apply (f := D.plumb), (D.eventuallyEq_over hθ).self_of_nhds, ← D.over.tube_zero]
  refine congrArg D.over.tube (Prod.ext rfl (funext fun i => ?_))
  fin_cases i <;> simp [planeInclusion, middleHeight]

lemma map_under {x : punctured × openUnitInterval} {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 4 : ℝ) (2 * π - 1 / 4))
    (hx : puncturedInclusion x = angleCover ((0, θ), middleHeight)) :
    D.map x = (D.under.band (D.underParam θ)).proj := by
  show D.plumb (puncturedInclusion x) = _
  rw [hx, ← comp_apply (f := D.plumb), (D.eventuallyEq_under hθ).self_of_nhds,
    ← D.under.tube_zero]
  refine congrArg D.under.tube (Prod.ext rfl (funext fun i => ?_))
  fin_cases i <;> simp [planeInclusion, middleHeight]

lemma map_box {x : punctured × openUnitInterval} {p : (ℝ × ℝ) × openUnitInterval}
    (hx : puncturedInclusion x = angleCover p) (h1 : |p.1.1| ≤ 1 / 4) (h2 : |p.1.2| ≤ 1 / 4) :
    D.map x = F (planeBox (planeInclusion p)) := by
  show D.plumb (puncturedInclusion x) = _
  rw [hx, ← comp_apply (f := D.plumb), (D.eventuallyEq_box h1 h2).self_of_nhds]
  rfl

include D in
/-- A point of the box on the upper component is on the upper strand, near its middle. -/
lemma exists_param_over (hmeet : MeetsInCrossing L F) {s : ℝ} {p : (ℝ × ℝ) × openUnitInterval}
    (h1 : |p.1.1| ≤ 1 / 4) (he : (D.over.band s).proj = F (planeBox (planeInclusion p))) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, s = D.over.param x + k := by
  rcases mem_crossingModel_iff.1 (hmeet _ (D.over.band_mem_support s) _ he) with h | h
  · rw [h] at he
    obtain ⟨k, hk⟩ := D.over.injective_band (D.over.param (planeBox (planeInclusion p) 0)) s
      (by rw [D.over.band_param]; exact he.symm)
    refine ⟨_, abs_le.1 ?_, k, hk⟩
    rw [(planeBox_apply _).1, abs_mul]
    norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
  · rw [h] at he
    exact absurd (he.trans (congrArg TotalSpace.proj (D.under.band_param _)).symm)
      (D.over.band_proj_ne D.under D.index_ne _ _)

include D in
/-- A point of the box on the lower component is on the lower strand, near its middle. -/
lemma exists_param_under (hmeet : MeetsInCrossing L F) {s : ℝ} {p : (ℝ × ℝ) × openUnitInterval}
    (h2 : |p.1.2| ≤ 1 / 4) (he : (D.under.band s).proj = F (planeBox (planeInclusion p))) :
    ∃ x ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, s = D.under.param x + k := by
  rcases mem_crossingModel_iff.1 (hmeet _ (D.under.band_mem_support s) _ he) with h | h
  · rw [h] at he
    exact absurd (he.trans (congrArg TotalSpace.proj (D.over.band_param _)).symm)
      (D.under.band_proj_ne D.over D.index_ne.symm _ _)
  · rw [h] at he
    obtain ⟨k, hk⟩ := D.under.injective_band (D.under.param (planeBox (planeInclusion p) 1)) s
      (by rw [D.under.band_param]; exact he.symm)
    refine ⟨_, abs_le.1 ?_, k, hk⟩
    rw [(planeBox_apply _).2.1, abs_mul]
    norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by norm_num)

/-- The map of the plumbing is injective on the core. -/
lemma injOn_map (hF : Injective F) (hmeet : MeetsInCrossing L F) :
    InjOn D.map (core (cos (1 / 4)) (1 / 8)) := by
  have hδ := D.margin_pos.le
  have hu := strictMono_of_deriv_pos D.over.deriv_param_pos
  have hu' := strictMono_of_deriv_pos D.under.deriv_param_pos
  intro x hx y hy h
  refine puncturedInclusion_injective ?_
  rcases core_cases hx with ⟨p, hp, p1, p2, -⟩ | ⟨θ, hθ, hp⟩ | ⟨θ, hθ, hp⟩ <;>
    rcases core_cases hy with ⟨q, hq, q1, q2, -⟩ | ⟨θ', hθ', hq⟩ | ⟨θ', hθ', hq⟩
  · rw [D.map_box hp p1 p2, D.map_box hq q1 q2] at h
    have he := hF h
    obtain ⟨a, b, c⟩ := planeBox_apply (planeInclusion p)
    obtain ⟨a', b', c'⟩ := planeBox_apply (planeInclusion q)
    rw [he] at a b c
    rw [hp, hq]
    refine congrArg angleCover (Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_))
    · simp only [planeInclusion] at a a'; linarith
    · simp only [planeInclusion] at b b'; linarith
    · simp only [planeInclusion] at c c'; linarith
  · rw [D.map_box hp p1 p2, D.map_over (Ioo_subset_Icc_self hθ') hq] at h
    obtain ⟨x, hx, k, hk⟩ := D.exists_param_over hmeet p1 h.symm
    exact absurd hk (D.isCircuit_over.ne_param_add hδ hu hθ' hx k)
  · rw [D.map_box hp p1 p2, D.map_under (Ioo_subset_Icc_self hθ') hq] at h
    obtain ⟨x, hx, k, hk⟩ := D.exists_param_under hmeet p2 h.symm
    exact absurd hk (D.isCircuit_under.ne_param_add hδ hu' hθ' hx k)
  · rw [D.map_over (Ioo_subset_Icc_self hθ) hp, D.map_box hq q1 q2] at h
    obtain ⟨x, hx, k, hk⟩ := D.exists_param_over hmeet q1 h
    exact absurd hk (D.isCircuit_over.ne_param_add hδ hu hθ hx k)
  · rw [D.map_over (Ioo_subset_Icc_self hθ) hp, D.map_over (Ioo_subset_Icc_self hθ') hq] at h
    obtain ⟨k, hk⟩ := D.over.injective_band _ _ h
    rw [hp, hq, D.isCircuit_over.injective_mod hδ hu hθ hθ' hk]
  · rw [D.map_over (Ioo_subset_Icc_self hθ) hp, D.map_under (Ioo_subset_Icc_self hθ') hq] at h
    exact absurd h (D.over.band_proj_ne D.under D.index_ne _ _)
  · rw [D.map_under (Ioo_subset_Icc_self hθ) hp, D.map_box hq q1 q2] at h
    obtain ⟨x, hx, k, hk⟩ := D.exists_param_under hmeet q2 h
    exact absurd hk (D.isCircuit_under.ne_param_add hδ hu' hθ hx k)
  · rw [D.map_under (Ioo_subset_Icc_self hθ) hp, D.map_over (Ioo_subset_Icc_self hθ') hq] at h
    exact absurd h (D.under.band_proj_ne D.over D.index_ne.symm _ _)
  · rw [D.map_under (Ioo_subset_Icc_self hθ) hp, D.map_under (Ioo_subset_Icc_self hθ') hq] at h
    obtain ⟨k, hk⟩ := D.under.injective_band _ _ h
    rw [hp, hq, D.isCircuit_under.injective_mod hδ hu' hθ hθ' hk]

/-- A vertically framed point of the punctured torus goes where the plumbing map takes it in the
thickened torus. -/
lemma tangentMap_map_puncturedPoint (hF : ContMDiff (𝓡 3) I ∞ F) (c : ℝ) {v : ℝ × ℝ} {z : ℝ}
    (hv : angleMap 1 v ∈ punctured) (hd : (framedPoint c v z).proj ∈ D.domain) :
    tangentMap torusModel I D.map (puncturedPoint c v z) =
      tangentMap torusModel I D.plumb (framedPoint c v z) := by
  rw [← tangentMap_puncturedPoint c z hv] at hd ⊢
  rw [show D.map = D.plumb ∘ puncturedInclusion from rfl]
  exact tangentMap_comp_at _
    (((D.contMDiffOn_plumb hF).contMDiffAt (D.isOpen_domain.mem_nhds hd)).mdifferentiableAt
      (by simp))
    (contMDiff_puncturedInclusion.mdifferentiableAt (by simp))

lemma tangentMap_map_box (hF : ContMDiff (𝓡 3) I ∞ F) {v : ℝ × ℝ} {z : ℝ}
    (h1 : |v.1| ≤ 1 / 4) (h2 : |v.2| ≤ 1 / 4) (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap torusModel I D.map (puncturedPoint (1 / 8) v z) =
      tangentMap (𝓡 3) I F ⟨planeBox (v, z), vertical⟩ := by
  have hπ := two_le_pi
  have hv : angleMap 1 v ∈ punctured := angleMap_mem_punctured fun m _ hm => by
    obtain ⟨a, b⟩ := abs_le.1 h1
    rcases le_or_gt 0 m with h | h
    · have : (0 : ℝ) ≤ m * (2 * π) := by have : (0 : ℝ) ≤ m := mod_cast h; positivity
      linarith
    · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith
  have hp : angleCover (v, toHeight z) = (framedPoint (1 / 8) v z).proj := rfl
  have hd : angleCover (v, toHeight z) ∈ D.domain := .inl (.inl ⟨by
      simp only [angleCover, Prod.map, angleMap, Prod.fst_one, one_mul]
      rw [angle_exp (show |v.1| < π by linarith)]
      linarith [D.margin_pos], by
      simp only [angleCover, Prod.map, angleMap, Prod.snd_one, one_mul]
      rw [angle_exp (show |v.2| < π by linarith)]
      linarith [D.margin_pos]⟩)
  have hpi : planeInclusion (v, toHeight z) = (v, z) := by simp [planeInclusion, coe_toHeight hz]
  have h := tangentMap_formula (g := fun q => F (planeBox q)) (p := (v, toHeight z))
    ((hF.comp contDiff_planeBox.contMDiff).mdifferentiableAt (by simp))
    (((D.contMDiffOn_plumb hF).contMDiffAt (D.isOpen_domain.mem_nhds hd)).mdifferentiableAt
      (by simp)) (D.eventuallyEq_box h1 h2) (1 / 8)
  simp only [coe_toHeight hz] at h
  rw [D.tangentMap_map_puncturedPoint hF _ hv (hp ▸ hd), h]
  obtain ⟨A, hA, hAv⟩ := hasFDerivAt_planeBox (v, z)
  refine Bundle.TotalSpace.ext (congrArg (fun q => F (planeBox q)) hpi) (heq_of_eq ?_)
  show differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I (F ∘ planeBox) (planeInclusion (v, toHeight z))
      ((0, 0), 1 / 8) =
    differential (𝓡 3) I F (planeBox (v, z)) vertical
  rw [hpi, differential, ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp (v, z)
    hA.hasMFDerivAt).mfderiv]
  refine congrArg (differential (𝓡 3) I F (planeBox (v, z))) ((hAv 0 0 (1 / 8)).trans ?_)
  simp

/-- Vertically framed points of the longitude outside the box go to the upper component. -/
lemma tangentMap_map_over (hF : ContMDiff (𝓡 3) I ∞ F) {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 4 : ℝ) (2 * π - 1 / 4)) :
    tangentMap torusModel I D.map (puncturedPoint (1 / 8) (θ, 0) (1 / 2)) =
      D.over.band (D.overParam θ) := by
  have hπ := two_le_pi
  have hm := D.margin_pos
  have hv : angleMap 1 (θ, (0 : ℝ)) ∈ punctured := angleMap_mem_punctured fun m n _ hn =>
    pi_add_mul_two_pi_ne_zero n hn.symm
  have hz : toHeight (1 / 2) = middleHeight := Subtype.ext (by
    rw [coe_toHeight (by norm_num)]; norm_num [middleHeight])
  have hd : angleCover ((θ, 0), middleHeight) ∈ D.domain := .inl (.inr ⟨by
      simp only [angleCover, Prod.map, angleMap, Prod.fst_one, one_mul]
      rw [angle'_exp ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by
      simp [angleCover, angleMap, angle_one, hm], by
      simp [angleCover, middleHeight, hm]⟩)
  have h := tangentMap_formula (g := D.overFormula) (p := ((θ, 0), middleHeight))
    (D.contMDiff_overFormula.mdifferentiableAt (by simp))
    (((D.contMDiffOn_plumb hF).contMDiffAt (D.isOpen_domain.mem_nhds hd)).mdifferentiableAt
      (by simp)) (D.eventuallyEq_over hθ) (1 / 8)
  rw [show (((((θ, 0), middleHeight) : (ℝ × ℝ) × openUnitInterval)).2 : ℝ) = 1 / 2 by
    norm_num [middleHeight]] at h
  rw [D.tangentMap_map_puncturedPoint hF _ hv (by rw [framedPoint_proj, hz]; exact hd), h]
  have hz0 : (D.overParam θ, (![8 * ((middleHeight : ℝ) - 1 / 2), -(4 * 0)] : Fin 2 → ℝ)) =
      (D.overParam θ, 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [middleHeight]
  refine Bundle.TotalSpace.ext ((congrArg D.over.tube hz0).trans (D.over.tube_zero _))
    (heq_of_eq ?_)
  show differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I D.overFormula (planeInclusion ((θ, 0), middleHeight))
    ((0, 0), 1 / 8) = _
  rw [D.differential_overFormula, mul_zero, zero_smul, zero_add, ← D.over.differential_tube]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp

/-- Vertically framed points of the meridian outside the box go to the lower component. -/
lemma tangentMap_map_under (hF : ContMDiff (𝓡 3) I ∞ F) {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 4 : ℝ) (2 * π - 1 / 4)) :
    tangentMap torusModel I D.map (puncturedPoint (1 / 8) (0, θ) (1 / 2)) =
      D.under.band (D.underParam θ) := by
  have hπ := two_le_pi
  have hm := D.margin_pos
  have hv : angleMap 1 ((0 : ℝ), θ) ∈ punctured := angleMap_mem_punctured fun m n hm' _ =>
    pi_add_mul_two_pi_ne_zero m hm'.symm
  have hz : toHeight (1 / 2) = middleHeight := Subtype.ext (by
    rw [coe_toHeight (by norm_num)]; norm_num [middleHeight])
  have hd : angleCover ((0, θ), middleHeight) ∈ D.domain := .inr ⟨by
      simp only [angleCover, Prod.map, angleMap, Prod.snd_one, one_mul]
      rw [angle'_exp ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by
      simp [angleCover, angleMap, angle_one, hm], by
      simp [angleCover, middleHeight, hm]⟩
  have h := tangentMap_formula (g := D.underFormula) (p := ((0, θ), middleHeight))
    (D.contMDiff_underFormula.mdifferentiableAt (by simp))
    (((D.contMDiffOn_plumb hF).contMDiffAt (D.isOpen_domain.mem_nhds hd)).mdifferentiableAt
      (by simp)) (D.eventuallyEq_under hθ) (1 / 8)
  rw [show (((((0, θ), middleHeight) : (ℝ × ℝ) × openUnitInterval)).2 : ℝ) = 1 / 2 by
    norm_num [middleHeight]] at h
  rw [D.tangentMap_map_puncturedPoint hF _ hv (by rw [framedPoint_proj, hz]; exact hd), h]
  have hz0 : (D.underParam θ, (![8 * ((middleHeight : ℝ) - 1 / 2), 4 * 0] : Fin 2 → ℝ)) =
      (D.underParam θ, 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [middleHeight]
  refine Bundle.TotalSpace.ext ((congrArg D.under.tube hz0).trans (D.under.tube_zero _))
    (heq_of_eq ?_)
  show differential 𝓘(ℝ, (ℝ × ℝ) × ℝ) I D.underFormula (planeInclusion ((0, θ), middleHeight))
    ((0, 0), 1 / 8) = _
  rw [D.differential_underFormula, mul_zero, zero_smul, zero_add, ← D.under.differential_tube]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp

/-- The longitude of the crossing of the torus goes onto the upper component. -/
lemma range_tangentMap_over (hF : ContMDiff (𝓡 3) I ∞ F) :
    range (fun t => tangentMap torusModel I D.map
      (puncturedPoint (1 / 8) (2 * π * t, 0) (crossHeight t))) = range D.over.band := by
  have hπ := two_le_pi
  have hδ := D.margin_pos.le
  have hu := strictMono_of_deriv_pos D.over.deriv_param_pos
  -- over the box the longitude is the upper strand, outside it is flat
  have hval : ∀ a : ℝ, a ∈ Icc (-(1 / 4 : ℝ)) (2 * π - 1 / 4) → ∀ t : ℝ, 2 * π * t = a →
      tangentMap torusModel I D.map (puncturedPoint (1 / 8) (2 * π * t, 0) (crossHeight t)) =
        if a ≤ 1 / 4 then D.over.band (D.over.param (4 * a))
        else D.over.band (D.overParam a) := fun a ha t ht => by
    rw [ht]
    split_ifs with hc
    · have hb : crossHeight t = 1 / 2 + bend ((4 * a) ^ 2) / 8 := by
        rw [crossHeight, ht, periodicBump_eq_of_abs _
            (by rw [abs_lt]; constructor <;> linarith [ha.1])]
        congr 3
        rw [modelScale]
        ring
      rw [D.tangentMap_map_box hF (abs_le.2 ⟨ha.1, hc⟩) (by norm_num)
        (by obtain ⟨h1, h2⟩ := crossHeight_mem t; constructor <;> linarith), D.over.band_param]
      congr 2
      rw [hb]
      simp [planeBox, overLine]
      ring_nf
    · have hb : crossHeight t = 1 / 2 := by
        rw [crossHeight, ht, periodicBump_eq_zero Real.two_pi_pos fun n => ?_, zero_div, add_zero]
        rcases le_or_gt 0 n with hn | hn
        · have : (0 : ℝ) ≤ n * (2 * π) := by have : (0 : ℝ) ≤ n := mod_cast hn; positivity
          rw [abs_of_nonneg] <;> linarith
        · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          rw [abs_of_nonpos] <;> nlinarith [ha.2]
      rw [hb]
      exact D.tangentMap_map_over hF ⟨(not_le.1 hc).le, ha.2⟩
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * π * (t + k) ∈ Icc (-(1 / 4 : ℝ)) (2 * π - 1 / 4) := by
      obtain ⟨k, ⟨h1, h2⟩, -⟩ :=
        existsUnique_add_zsmul_mem_Ico one_pos t (-(1 / 4) / (2 * π))
      rw [zsmul_one] at h1 h2
      rw [div_le_iff₀ Real.two_pi_pos] at h1
      rw [div_add_one Real.two_pi_pos.ne', lt_div_iff₀ Real.two_pi_pos] at h2
      exact ⟨k, by linarith, by linarith⟩
    have hper : puncturedPoint (1 / 8) (2 * π * t, 0) (crossHeight t) =
        puncturedPoint (1 / 8) (2 * π * (t + k), 0) (crossHeight (t + k)) := by
      apply injective_tangentMap_puncturedInclusion
      rw [tangentMap_puncturedPoint _ _
          (show angleMap 1 (2 * π * t, 0) ∈ punctured from crossing_mem_punctured t 0),
        tangentMap_puncturedPoint _ _
          (show angleMap 1 (2 * π * (t + k), 0) ∈ punctured from crossing_mem_punctured (t + k) 0)]
      rw [show crossHeight (t + k) = crossHeight t by
        simpa using Periodic.int_mul crossHeight_periodic k t]
      exact framedPoint_congr (angleMap_one_eq_iff.2 ⟨⟨-k, by push_cast; ring⟩, 0, by simp⟩)
    rw [hper, hval _ hk _ rfl]
    split_ifs <;> exact mem_range_self _
  · rintro _ ⟨s, rfl⟩
    obtain ⟨k, ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s (D.over.param (-1))
    rw [zsmul_one] at h1 h2
    rw [← D.over.periodic_band.int_mul k s, mul_one]
    rcases le_or_gt (s + k) (D.over.param 1) with hc | hc
    · obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        D.over.contDiff_param.continuous.continuousOn ⟨h1, hc⟩
      refine ⟨x / 4 / (2 * π), (hval (x / 4) ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
        (by field_simp)).trans ?_⟩
      rw [if_pos (by linarith [hx.2]), show 4 * (x / 4) = x by ring, hxs]
    · obtain ⟨θ, hθ, hθs⟩ := D.isCircuit_over.exists_eq hδ ⟨hc.le, h2.le⟩
      refine ⟨θ / (2 * π), (hval θ ⟨by linarith [hθ.1], hθ.2⟩ _ (by field_simp)).trans ?_⟩
      rw [if_neg, hθs]
      intro hle
      rw [show θ = 1 / 4 by linarith [hθ.1], D.isCircuit_over.eq_start _ (by simpa using hδ)]
        at hθs
      norm_num at hθs
      linarith

/-- The meridian of the crossing of the torus goes onto the lower component. -/
lemma range_tangentMap_under (hF : ContMDiff (𝓡 3) I ∞ F) :
    range (fun t => tangentMap torusModel I D.map
      (puncturedPoint (1 / 8) (0, 2 * π * t) (1 / 2))) = range D.under.band := by
  have hπ := two_le_pi
  have hδ := D.margin_pos.le
  have hval : ∀ a : ℝ, a ∈ Icc (-(1 / 4 : ℝ)) (2 * π - 1 / 4) → ∀ t : ℝ, 2 * π * t = a →
      tangentMap torusModel I D.map (puncturedPoint (1 / 8) (0, 2 * π * t) (1 / 2)) =
        if a ≤ 1 / 4 then D.under.band (D.under.param (4 * a))
        else D.under.band (D.underParam a) := fun a ha t ht => by
    rw [ht]
    split_ifs with hc
    · rw [D.tangentMap_map_box hF (by norm_num) (abs_le.2 ⟨ha.1, hc⟩) (by norm_num),
        D.under.band_param]
      congr 2
      simp [planeBox, underLine]
    · exact D.tangentMap_map_under hF ⟨(not_le.1 hc).le, ha.2⟩
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * π * (t + k) ∈ Icc (-(1 / 4 : ℝ)) (2 * π - 1 / 4) := by
      obtain ⟨k, ⟨h1, h2⟩, -⟩ :=
        existsUnique_add_zsmul_mem_Ico one_pos t (-(1 / 4) / (2 * π))
      rw [zsmul_one] at h1 h2
      rw [div_le_iff₀ Real.two_pi_pos] at h1
      rw [div_add_one Real.two_pi_pos.ne', lt_div_iff₀ Real.two_pi_pos] at h2
      exact ⟨k, by linarith, by linarith⟩
    have hper : puncturedPoint (1 / 8) (0, 2 * π * t) (1 / 2) =
        puncturedPoint (1 / 8) (0, 2 * π * (t + k)) (1 / 2) := by
      apply injective_tangentMap_puncturedInclusion
      rw [tangentMap_puncturedPoint _ _
          (show angleMap 1 (0, 2 * π * t) ∈ punctured from crossing_mem_punctured t 1),
        tangentMap_puncturedPoint _ _
          (show angleMap 1 (0, 2 * π * (t + k)) ∈ punctured from crossing_mem_punctured (t + k) 1)]
      exact framedPoint_congr (angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, -k, by push_cast; ring⟩)
    rw [hper, hval _ hk _ rfl]
    split_ifs <;> exact mem_range_self _
  · rintro _ ⟨s, rfl⟩
    obtain ⟨k, ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s (D.under.param (-1))
    rw [zsmul_one] at h1 h2
    rw [← D.under.periodic_band.int_mul k s, mul_one]
    rcases le_or_gt (s + k) (D.under.param 1) with hc | hc
    · obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        D.under.contDiff_param.continuous.continuousOn ⟨h1, hc⟩
      refine ⟨x / 4 / (2 * π), (hval (x / 4) ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
        (by field_simp)).trans ?_⟩
      rw [if_pos (by linarith [hx.2]), show 4 * (x / 4) = x by ring, hxs]
    · obtain ⟨θ, hθ, hθs⟩ := D.isCircuit_under.exists_eq hδ ⟨hc.le, h2.le⟩
      refine ⟨θ / (2 * π), (hval θ ⟨by linarith [hθ.1], hθ.2⟩ _ (by field_simp)).trans ?_⟩
      rw [if_neg, hθs]
      intro hle
      rw [show θ = 1 / 4 by linarith [hθ.1], D.isCircuit_under.eq_start _ (by simpa using hδ)]
        at hθs
      norm_num at hθs
      linarith

end CrossingData

end Canon.Skein.Plumbing

end
