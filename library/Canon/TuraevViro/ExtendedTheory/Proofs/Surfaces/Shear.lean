/-
Shears of a realisation along some of its edges.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shears along edges

For distinguished edges, no two in one simplex, and for each of them a family of reparametrisations
of the unit interval, one for every height over the edge, the realisation has a homeomorphism
which keeps every simplex and moves points parallel to the distinguished edges.

## Main definitions

* `TuraevViro.Surfaces.shearMap E F`: the shear along the edges `E` by the families `F`.
* `TuraevViro.Surfaces.IsShear K E F`: the conditions on the edges and families.

## Main results

* `TuraevViro.Surfaces.IsShear.exists_homeomorph`: the shear is a homeomorphism.
-/

open Function Set Filter Topology AbstractSimplicialComplex

noncomputable section

namespace TuraevViro.Surfaces

variable {V : Type*} [DecidableEq V]

/-- The amount that the shear by `F` moves the point `y` from `a` to `b`: the proportion
`y b / (y a + y b)` is carried by `F` at the height `1 - (y a + y b)`. -/
def shearCoeff (F : ℝ → ℝ → ℝ) (a b : V) (y : V → ℝ) : ℝ :=
  (y a + y b) * F (1 - (y a + y b)) (y b / (y a + y b)) - y b

/-- The shear along the edges `E` by the families `F`. -/
def shearMap (E : Finset (V × V)) (F : V × V → ℝ → ℝ → ℝ) (y : V → ℝ) : V → ℝ :=
  y + ∑ p ∈ E, shearCoeff (F p) p.1 p.2 y • (Pi.single p.2 1 - Pi.single p.1 1)

/-- The edges have two ends, no two of them are in one simplex, and every member of a family
reparametrises the unit interval, continuously in the height. -/
structure IsShear (K : AbstractSimplicialComplex V) (E : Finset (V × V))
    (F : V × V → ℝ → ℝ → ℝ) : Prop where
  ne : ∀ p ∈ E, p.1 ≠ p.2
  continuous : ∀ p ∈ E, Continuous (uncurry (F p))
  map_zero : ∀ p ∈ E, ∀ r, F p r 0 = 0
  map_one : ∀ p ∈ E, ∀ r, F p r 1 = 1
  strictMonoOn : ∀ p ∈ E, ∀ r ∈ Icc (0 : ℝ) 1, StrictMonoOn (F p r) (Icc 0 1)
  unique : ∀ s ∈ K.faces, ∀ p ∈ E, ∀ q ∈ E, p.1 ∈ s → p.2 ∈ s → q.1 ∈ s → q.2 ∈ s → p = q

omit [DecidableEq V] in
theorem shearCoeff_eq_zero {F : ℝ → ℝ → ℝ} {a b : V} {y : V → ℝ} (h0 : ∀ r, F r 0 = 0)
    (h1 : ∀ r, F r 1 = 1) (h : y a = 0 ∨ y b = 0) : shearCoeff F a b y = 0 := by
  rcases h with h | h
  · rcases eq_or_ne (y b) 0 with hb | hb
    · simp [shearCoeff, h, hb]
    · simp [shearCoeff, h, div_self hb, h1]
  · simp [shearCoeff, h, h0]

variable {K : AbstractSimplicialComplex V} {E : Finset (V × V)}
  {F : V × V → ℝ → ℝ → ℝ}

namespace IsShear

variable (h : IsShear K E F)
include h

omit [DecidableEq V] in
theorem mapsTo {p : V × V} (hp : p ∈ E) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    MapsTo (F p r) (Icc 0 1) (Icc 0 1) := fun x hx =>
  ⟨(h.map_zero p hp r) ▸ (h.strictMonoOn p hp r hr).monotoneOn (by simp) hx hx.1,
    (h.map_one p hp r) ▸ (h.strictMonoOn p hp r hr).monotoneOn hx (by simp) hx.2⟩

variable [Fintype V]

/-- Where one edge at most lies in the simplex, its term alone is left. -/
theorem map_eq {s : Finset V} (hs : s ∈ K.faces) {y : V → ℝ} (hy : y ∈ closedFace s)
    {p : V × V} (hp : p ∈ E) (ha : p.1 ∈ s) (hb : p.2 ∈ s) :
    shearMap E F y =
      y + shearCoeff (F p) p.1 p.2 y • (Pi.single p.2 1 - Pi.single p.1 1) := by
  rw [shearMap, Finset.sum_eq_single p (fun q hq hqp => ?_) (fun h' => absurd hp h')]
  rw [shearCoeff_eq_zero (h.map_zero q hq) (h.map_one q hq) ?_, zero_smul]
  by_contra! hne
  exact hqp (h.unique s hs q hq p hp (by_contra fun hn => hne.1 (hy.2 _ hn))
    (by_contra fun hn => hne.2 (hy.2 _ hn)) ha hb)

theorem map_eq_self {s : Finset V} {y : V → ℝ} (hy : y ∈ closedFace s)
    (hno : ∀ p ∈ E, p.1 ∈ s → p.2 ∉ s) : shearMap E F y = y := by
  rw [shearMap, Finset.sum_eq_zero fun p hp => ?_, add_zero]
  rw [shearCoeff_eq_zero (h.map_zero p hp) (h.map_one p hp) ?_, zero_smul]
  by_cases ha : p.1 ∈ s
  · exact Or.inr (hy.2 _ (hno p hp ha))
  · exact Or.inl (hy.2 _ ha)

/-- The values at the ends of the edge and elsewhere. -/
theorem apply_of_edge {s : Finset V} (hs : s ∈ K.faces) {y : V → ℝ} (hy : y ∈ closedFace s)
    {p : V × V} (hp : p ∈ E) (ha : p.1 ∈ s) (hb : p.2 ∈ s) :
    (shearMap E F y p.1 = (y p.1 + y p.2) *
        (1 - F p (1 - (y p.1 + y p.2)) (y p.2 / (y p.1 + y p.2)))) ∧
      (shearMap E F y p.2 = (y p.1 + y p.2) *
        F p (1 - (y p.1 + y p.2)) (y p.2 / (y p.1 + y p.2))) ∧
      ∀ v, v ≠ p.1 → v ≠ p.2 → shearMap E F y v = y v := by
  have hne := h.ne p hp
  rw [h.map_eq hs hy hp ha hb]
  refine ⟨?_, ?_, fun v hv hv' => ?_⟩
  · simp [shearCoeff, hne]
    ring
  · simp [shearCoeff, hne.symm]
  · simp [hv, hv']

omit h in
theorem edge_mem_Icc {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V) {a b : V} (hab : a ≠ b) :
    1 - (y a + y b) ∈ Icc (0 : ℝ) 1 ∧ y b / (y a + y b) ∈ Icc (0 : ℝ) 1 := by
  have ha := hy.1 a
  have hb := hy.1 b
  have hsum : y a + y b ≤ 1 := by
    rw [← Finset.sum_pair hab, ← hy.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hy.1 i
  exact ⟨⟨by linarith, by linarith⟩, div_nonneg hb (by linarith),
    div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The shear keeps every simplex. -/
theorem mem_closedFace {s : Finset V} (hs : s ∈ K.faces) {y : V → ℝ} (hy : y ∈ closedFace s) :
    shearMap E F y ∈ closedFace s := by
  by_cases hno : ∀ p ∈ E, p.1 ∈ s → p.2 ∉ s
  · rwa [h.map_eq_self hy hno]
  push Not at hno
  obtain ⟨p, hp, ha, hb⟩ := hno
  obtain ⟨hA, hB, ho⟩ := h.apply_of_edge hs hy hp ha hb
  obtain ⟨hr, hσ⟩ := edge_mem_Icc hy.1 (h.ne p hp)
  have hF := h.mapsTo hp hr hσ
  have ha0 := hy.1.1 p.1
  have hb0 := hy.1.1 p.2
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · by_cases h₁ : v = p.1
    · rw [h₁, hA]
      exact mul_nonneg (by linarith) (by linarith [hF.2])
    by_cases h₂ : v = p.2
    · rw [h₂, hB]
      exact mul_nonneg (by linarith) hF.1
    rw [ho v h₁ h₂]
    exact hy.1.1 v
  · rw [h.map_eq hs hy hp ha hb]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib, hy.1.2,
      ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
      sub_self, smul_zero, add_zero]
  · rw [ho v (fun e => hv (e ▸ ha)) (fun e => hv (e ▸ hb))]
    exact hy.2 v hv

/-- The shear keeps the carrier of every point. -/
theorem apply_eq_zero_iff {s : Finset V} (hs : s ∈ K.faces) {y : V → ℝ} (hy : y ∈ closedFace s)
    (v : V) : shearMap E F y v = 0 ↔ y v = 0 := by
  by_cases hno : ∀ p ∈ E, p.1 ∈ s → p.2 ∉ s
  · rw [h.map_eq_self hy hno]
  push Not at hno
  obtain ⟨p, hp, ha, hb⟩ := hno
  obtain ⟨hA, hB, ho⟩ := h.apply_of_edge hs hy hp ha hb
  obtain ⟨hr, hσ⟩ := edge_mem_Icc hy.1 (h.ne p hp)
  have hinj := (h.strictMonoOn p hp _ hr).injOn
  have ha0 := hy.1.1 p.1
  have hb0 := hy.1.1 p.2
  rcases eq_or_lt_of_le (add_nonneg ha0 hb0) with hT | hT
  · by_cases h₁ : v = p.1
    · subst h₁
      rw [hA, ← hT, zero_mul]
      exact ⟨fun _ => by linarith, fun _ => rfl⟩
    by_cases h₂ : v = p.2
    · subst h₂
      rw [hB, ← hT, zero_mul]
      exact ⟨fun _ => by linarith, fun _ => rfl⟩
    rw [ho v h₁ h₂]
  · by_cases h₁ : v = p.1
    · subst h₁
      rw [hA, mul_eq_zero, or_iff_right hT.ne', sub_eq_zero, eq_comm]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := hinj hσ (by simp) (e.trans (h.map_one p hp _).symm)
        rw [div_eq_one_iff_eq hT.ne'] at this
        linarith
      · rw [e, zero_add] at hT ⊢
        rw [div_self hT.ne', h.map_one p hp]
    by_cases h₂ : v = p.2
    · subst h₂
      rw [hB, mul_eq_zero, or_iff_right hT.ne']
      conv_lhs => rw [← h.map_zero p hp (1 - (y p.1 + y p.2))]
      rw [hinj.eq_iff hσ (by simp), div_eq_zero_iff, or_iff_left hT.ne']
    rw [ho v h₁ h₂]

theorem injOn : InjOn (shearMap E F) K.stdRealization := by
  intro y hy y' hy' he
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  obtain ⟨s', hs', hys'⟩ := mem_iUnion₂.1 hy'
  have hy's : y' ∈ closedFace s := ⟨hys'.1, fun v hv => by
    rw [← h.apply_eq_zero_iff hs' hys' v, ← he, h.apply_eq_zero_iff hs hys v]
    exact hys.2 v hv⟩
  by_cases hno : ∀ p ∈ E, p.1 ∈ s → p.2 ∉ s
  · rwa [h.map_eq_self hys hno, h.map_eq_self hy's hno] at he
  push Not at hno
  obtain ⟨p, hp, ha, hb⟩ := hno
  obtain ⟨hA, hB, ho⟩ := h.apply_of_edge hs hys hp ha hb
  obtain ⟨hA', hB', ho'⟩ := h.apply_of_edge hs hy's hp ha hb
  obtain ⟨hr, hσ⟩ := edge_mem_Icc hys.1 (h.ne p hp)
  obtain ⟨-, hσ'⟩ := edge_mem_Icc hy's.1 (h.ne p hp)
  have hT : y p.1 + y p.2 = y' p.1 + y' p.2 := by
    have e1 := congrFun he p.1
    have e2 := congrFun he p.2
    rw [hA, hA'] at e1
    rw [hB, hB'] at e2
    linear_combination e1 + e2
  have hb' : y p.2 = y' p.2 := by
    rcases eq_or_lt_of_le (add_nonneg (hys.1.1 p.1) (hys.1.1 p.2)) with h0 | h0
    · linarith [hys.1.1 p.1, hys.1.1 p.2, hy's.1.1 p.1, hy's.1.1 p.2]
    · have e2 := congrFun he p.2
      rw [hB, hB', ← hT] at e2
      rw [← hT] at hσ'
      have := (h.strictMonoOn p hp _ hr).injOn hσ hσ' (mul_left_cancel₀ h0.ne' e2)
      exact (div_left_inj' h0.ne').1 this
  funext v
  by_cases h₁ : v = p.1
  · rw [h₁]; linarith
  by_cases h₂ : v = p.2
  · rw [h₂]; exact hb'
  rw [← ho v h₁ h₂, ← ho' v h₁ h₂, he]

theorem surjOn : SurjOn (shearMap E F) K.stdRealization K.stdRealization := by
  intro z hz
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz
  by_cases hno : ∀ p ∈ E, p.1 ∈ s → p.2 ∉ s
  · exact ⟨z, hz, h.map_eq_self hzs hno⟩
  push Not at hno
  obtain ⟨p, hp, ha, hb⟩ := hno
  have hne := h.ne p hp
  obtain ⟨hr, hτ⟩ := edge_mem_Icc hzs.1 hne
  set T := z p.1 + z p.2 with hT
  have hτ' : z p.2 / T ∈ Icc (F p (1 - T) 0) (F p (1 - T) 1) := by
    rwa [h.map_zero p hp, h.map_one p hp]
  obtain ⟨σ, hσ, hFσ⟩ := intermediate_value_Icc zero_le_one
    ((h.continuous p hp).comp (continuous_const.prodMk continuous_id)).continuousOn hτ'
  change F p (1 - T) σ = _ at hFσ
  let y : V → ℝ := z + (T * σ - z p.2) • (Pi.single p.2 1 - Pi.single p.1 1)
  have hyA : y p.1 = T * (1 - σ) := by simp [y, hne, hT]; ring
  have hyB : y p.2 = T * σ := by simp [y, hne.symm]
  have hyo : ∀ v, v ≠ p.1 → v ≠ p.2 → y v = z v := fun v hv hv' => by simp [y, hv, hv']
  have hT0 : 0 ≤ T := add_nonneg (hzs.1.1 _) (hzs.1.1 _)
  have hys : y ∈ closedFace s := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · by_cases h₁ : v = p.1
      · rw [h₁, hyA]; exact mul_nonneg hT0 (by linarith [hσ.2])
      by_cases h₂ : v = p.2
      · rw [h₂, hyB]; exact mul_nonneg hT0 hσ.1
      rw [hyo v h₁ h₂]
      exact hzs.1.1 v
    · simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib, hzs.1.2,
        ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
        sub_self, smul_zero, add_zero]
    · rw [hyo v (fun e => hv (e ▸ ha)) (fun e => hv (e ▸ hb))]
      exact hzs.2 v hv
  refine ⟨y, mem_iUnion₂.2 ⟨s, hs, hys⟩, ?_⟩
  obtain ⟨hA, hB, ho⟩ := h.apply_of_edge hs hys hp ha hb
  rw [show y p.1 + y p.2 = T by rw [hyA, hyB]; ring, hyB] at hA hB
  rcases eq_or_lt_of_le hT0 with h0 | h0
  · rw [← h0] at hA hB
    have h1 := hzs.1.1 p.1
    have h2 := hzs.1.1 p.2
    funext v
    by_cases h₁ : v = p.1
    · rw [h₁, hA]; linarith
    by_cases h₂ : v = p.2
    · rw [h₂, hB]; linarith
    rw [ho v h₁ h₂, hyo v h₁ h₂]
  · rw [mul_div_cancel_left₀ _ h0.ne', hFσ] at hA hB
    funext v
    by_cases h₁ : v = p.1
    · rw [h₁, hA, mul_sub, mul_div_cancel₀ _ h0.ne']; linarith
    by_cases h₂ : v = p.2
    · rw [h₂, hB, mul_div_cancel₀ _ h0.ne']
    rw [ho v h₁ h₂, hyo v h₁ h₂]

theorem continuousOn_coeff {p : V × V} (hp : p ∈ E) :
    ContinuousOn (shearCoeff (F p) p.1 p.2) (stdSimplex ℝ V) := by
  intro y hy
  have hc : Continuous fun z : V → ℝ => z p.1 + z p.2 := by fun_prop
  by_cases h0 : y p.1 + y p.2 = 0
  · have ha := hy.1 p.1
    have hb := hy.1 p.2
    have hy0 : shearCoeff (F p) p.1 p.2 y = 0 :=
      shearCoeff_eq_zero (h.map_zero p hp) (h.map_one p hp) (Or.inl (by linarith))
    rw [ContinuousWithinAt, hy0]
    have hzero : Tendsto (fun z : V → ℝ => z p.1 + z p.2) (𝓝[stdSimplex ℝ V] y) (𝓝 0) :=
      h0 ▸ (hc.tendsto y).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨hr, hσ⟩ := edge_mem_Icc hz (h.ne p hp)
    have hF := h.mapsTo hp hr hσ
    have h1 := hz.1 p.1
    have h2 := hz.1 p.2
    rw [Real.norm_eq_abs, abs_le, shearCoeff]
    constructor <;> nlinarith [hF.1, hF.2]
  · have h2 : ContinuousAt (fun z : V → ℝ => (1 - (z p.1 + z p.2), z p.2 / (z p.1 + z p.2))) y :=
      (continuousAt_const.sub hc.continuousAt).prodMk
        ((continuous_apply p.2).continuousAt.div hc.continuousAt h0)
    exact ((hc.continuousAt.mul ((h.continuous p hp).continuousAt.comp h2)).sub
      (continuous_apply p.2).continuousAt).continuousWithinAt

/-- The shear as a homeomorphism of the realisation. -/
theorem exists_homeomorph :
    ∃ e : K.stdRealization ≃ₜ K.stdRealization,
      ∀ y, (e y : V → ℝ) = shearMap E F y := by
  have hmaps : MapsTo (shearMap E F) K.stdRealization K.stdRealization := fun y hy => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨s, hs, h.mem_closedFace hs hys⟩
  have hcont : ContinuousOn (shearMap E F) (stdSimplex ℝ V) :=
    continuousOn_id.add (continuousOn_finsetSum _ fun p hp =>
      (h.continuousOn_coeff hp).smul continuousOn_const)
  have hsub : K.stdRealization ⊆ stdSimplex ℝ V := fun y hy => by
    obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 hy
    exact hys.1
  let f := hmaps.restrict _ _ _
  have : CompactSpace K.stdRealization := isCompact_iff_compactSpace.1 K.isCompact_realization
  have hbij : Bijective f := by
    refine ⟨fun a b e => Subtype.ext (h.injOn a.2 b.2 (congrArg Subtype.val e)), fun z => ?_⟩
    obtain ⟨y, hy, he⟩ := h.surjOn z.2
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hf : Continuous (Equiv.ofBijective f hbij) := (hcont.mono hsub).mapsToRestrict hmaps
  exact ⟨Continuous.homeoOfEquivCompactToT2 hf, fun _ => rfl⟩

end IsShear

end TuraevViro.Surfaces
