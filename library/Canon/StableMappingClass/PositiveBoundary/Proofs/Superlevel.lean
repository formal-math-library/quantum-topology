import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularValue
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Reaches
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Upper parts of families near regular levels

Near a point of a member of a family of submanifolds that is above a level, or on it and regular,
the part of the nearby members above nearby levels is connected and not empty.  So, for a height
proper on the family, reaching a level from another is an open and closed condition on the
parameter and the two levels, as long as these are regular.

## Main results

* `StableMappingClass.PositiveBoundary.exists_local_superlevel`
* `StableMappingClass.PositiveBoundary.IsProperFamily.eventually_reach_target`
* `StableMappingClass.PositiveBoundary.IsProperFamily.eventually_reaches`
* `StableMappingClass.PositiveBoundary.IsProperFamily.eventually_not_reaches`
-/

open Set Filter Canon.Bordism CobordismProgram
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)} {τ : E →L[ℝ] ℝ}

/-- The member of a family at a parameter. -/
abbrev member (S : Set (E × P)) (s : P) : Set E := {e | (e, s) ∈ S}

/-- The part of a member above a level. -/
abbrev upper (S : Set (E × P)) (τ : E →L[ℝ] ℝ) (s : P) (a : ℝ) : Set E :=
  member S s ∩ {e | a ≤ τ e}

omit [FiniteDimensional ℝ E] in
/-- Along a segment in a direction in which its derivative is positive a function increases,
strictly unless the segment is a point. -/
theorem monotoneOn_segment {f : E → ℝ} {f' : ℝ → E →L[ℝ] ℝ} {y w : E} {t₀ : ℝ}
    (hf : ∀ t ∈ Icc 0 t₀, HasFDerivAt f (f' t) (y + t • w))
    (hpos : w ≠ 0 → ∀ t ∈ Icc 0 t₀, 0 < f' t w) :
    MonotoneOn (fun t => f (y + t • w)) (Icc 0 t₀) ∧
      (w ≠ 0 → StrictMonoOn (fun t => f (y + t • w)) (Icc 0 t₀)) := by
  by_cases hw : w = 0
  · exact ⟨by simp [hw, monotoneOn_const], fun h => absurd hw h⟩
  have hd : ∀ t ∈ Icc 0 t₀, HasDerivAt (fun t => f (y + t • w)) (f' t w) t := fun t ht => by
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y + t • w) t (hf t ht) hl
  have hmo := strictMonoOn_of_deriv_pos (convex_Icc 0 t₀)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact hpos hw t (interior_subset ht)
  exact ⟨hmo.monotoneOn, fun _ => hmo⟩

omit [FiniteDimensional ℝ E] in
/-- Two points of a set are in one component when over a convex set segments from them stay in
the set and the far ends of all segments lie in it. -/
theorem mem_connectedComponentIn_of_segments {Y : Type*} [TopologicalSpace Y] {G : Set Y}
    {F : E × ℝ → Y} {B : Set E} (hB : Convex ℝ B) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hF : ContinuousOn F (B ×ˢ Icc 0 t₀)) (htop : ∀ z ∈ B, F (z, t₀) ∈ G)
    (hup : ∀ z ∈ B, F (z, 0) ∈ G → ∀ t ∈ Icc 0 t₀, F (z, t) ∈ G) {y y' : E} (hy : y ∈ B)
    (hy' : y' ∈ B) (hyG : F (y, 0) ∈ G) (hy'G : F (y', 0) ∈ G) :
    F (y', 0) ∈ connectedComponentIn G (F (y, 0)) := by
  have hseg : segment ℝ y y' ⊆ B := hB.segment_subset hy hy'
  have hup' : ∀ z ∈ B, F (z, 0) ∈ G →
      connectedComponentIn G (F (z, 0)) = connectedComponentIn G (F (z, t₀)) := fun z hz hzG =>
    connectedComponentIn_eq <| (isPreconnected_Icc.image (fun t => F (z, t))
      (hF.comp (Continuous.prodMk_right z).continuousOn fun t ht => ⟨hz, ht⟩)
      ).subset_connectedComponentIn ⟨0, ⟨le_rfl, ht₀⟩, rfl⟩
        (image_subset_iff.2 (hup z hz hzG)) ⟨t₀, ⟨ht₀, le_rfl⟩, rfl⟩
  have hmid : connectedComponentIn G (F (y, t₀)) = connectedComponentIn G (F (y', t₀)) :=
    connectedComponentIn_eq <| ((convex_segment y y').isPreconnected.image (fun z => F (z, t₀))
      (hF.comp (Continuous.prodMk_left t₀).continuousOn fun z hz =>
        ⟨hseg hz, ht₀, le_rfl⟩)).subset_connectedComponentIn ⟨y, left_mem_segment ℝ y y', rfl⟩
        (image_subset_iff.2 fun z hz => htop z (hseg hz)) ⟨y', right_mem_segment ℝ y y', rfl⟩
  rw [hup' y hy hyG, hmid, ← hup' y' hy' hy'G]
  exact mem_connectedComponentIn hy'G

omit [FiniteDimensional ℝ E] in
/-- Near a point at least `a₀` high, and higher or with a direction in which the height changes,
segments in a fixed direction stay in the domain and do not descend, and the segment from the
point rises above `a₀`. -/
theorem exists_rising_direction {T : Set (E × P)} (hT : IsOpen T) {ψ : E × P → E}
    (hψ : IsSmoothAlongFibres ψ T) {y₀ : E} {s₀ : P} {a₀ : ℝ} (hy₀ : (y₀, s₀) ∈ T)
    (ha : a₀ ≤ τ (ψ (y₀, s₀))) {L : Submodule ℝ E}
    (hreg : a₀ < τ (ψ (y₀, s₀)) ∨ ∃ w ∈ L, τ (fibreDeriv ψ (y₀, s₀) w) ≠ 0) :
    ∃ w ∈ L, ∃ r > 0, ∃ t₀ > 0, ∃ N₁ ∈ 𝓝 s₀,
      (∀ s ∈ N₁, ∀ y ∈ Metric.ball y₀ r, ∀ t ∈ Icc (0 : ℝ) t₀,
        (y + t • w, s) ∈ T ∧ τ (ψ (y, s)) ≤ τ (ψ (y + t • w, s))) ∧
      ∀ t ∈ Ioc 0 t₀, a₀ < τ (ψ (y₀ + t • w, s₀)) := by
  let D : E × P → E →L[ℝ] ℝ := fun x => τ.comp (fibreDeriv ψ x)
  have hDc : ContinuousOn D T :=
    ((ContinuousLinearMap.compL ℝ E E ℝ τ).continuous).comp_continuousOn
      ((IsContDiffAlongFibres.succ_iff hT).1 (hψ.contDiffAlongFibres 1)).2.2.continuousOn
  obtain ⟨w, hwL, hw⟩ : ∃ w ∈ L, a₀ < τ (ψ (y₀, s₀)) ∧ w = 0 ∨ 0 < D (y₀, s₀) w := by
    rcases hreg with h | ⟨w, hwL, hne⟩
    · exact ⟨0, L.zero_mem, Or.inl ⟨h, rfl⟩⟩
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨-w, L.neg_mem hwL, Or.inr (by rw [map_neg]; exact neg_pos.2 hlt)⟩
    · exact ⟨w, hwL, Or.inr hgt⟩
  have hnear : ∀ᶠ x : E × P in 𝓝 (y₀, s₀), x ∈ T ∧ (w ≠ 0 → 0 < D x w) := by
    refine Filter.Eventually.and (hT.mem_nhds hy₀) ?_
    rcases hw with ⟨-, rfl⟩ | hw
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact (((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
        (hDc.continuousAt (hT.mem_nhds hy₀))).eventually (lt_mem_nhds hw)).mono fun _ h _ => h
  obtain ⟨V, hV, N₁, hN₁, hVN⟩ := mem_nhds_prod_iff.1 hnear
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hV
  set t₀ : ℝ := ρ / (4 * (‖w‖ + 1))
  have ht₀ : 0 < t₀ := by positivity
  have htw : ∀ t ∈ Icc 0 t₀, ∀ y ∈ Metric.ball y₀ (ρ / 2), y + t • w ∈ Metric.ball y₀ ρ := by
    intro t ht y hy
    have h1 : ‖t • w‖ ≤ ρ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖w‖ ≤ t₀ * (‖w‖ + 1) := mul_le_mul ht.2 (by linarith [norm_nonneg w])
            (norm_nonneg _) ht₀.le
        _ = ρ / 4 := by simp only [t₀]; field_simp
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y + t • w - y₀‖ = ‖(y - y₀) + t • w‖ := by congr 1; abel
      _ ≤ ‖y - y₀‖ + ‖t • w‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hmono := fun s (hs₁ : s ∈ N₁) y (hy : y ∈ Metric.ball y₀ (ρ / 2)) =>
    monotoneOn_segment (f := fun e => τ (ψ (e, s))) (f' := fun t => D (y + t • w, s)) (t₀ := t₀)
      (fun t ht => τ.hasFDerivAt.comp (y + t • w) (hψ.hasFDerivAt (q := (y + t • w, s))
        (hVN ⟨hball (htw t ht y hy), hs₁⟩).1))
      fun hw t ht => (hVN ⟨hball (htw t ht y hy), hs₁⟩).2 hw
  refine ⟨w, hwL, ρ / 2, half_pos hρ, t₀, ht₀, N₁, hN₁, fun s hs₁ y hy t ht =>
    ⟨(hVN ⟨hball (htw t ht y hy), hs₁⟩).1, ?_⟩, fun t ht => ?_⟩
  · simpa using (hmono s hs₁ y hy).1 ⟨le_rfl, ht₀.le⟩ ht ht.1
  rcases hw with ⟨h, rfl⟩ | hw
  · simpa using h
  · refine ha.trans_lt ?_
    simpa using (hmono s₀ (mem_of_mem_nhds hN₁) y₀ (Metric.mem_ball_self (half_pos hρ))).2
      (fun h => by simp [h] at hw) ⟨le_rfl, ht₀.le⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- **Upper parts near a point.**  Near a point of height above `a₀`, or of height at least `a₀`
and regular, the upper parts of nearby members at nearby levels have points strictly above the
level, and any two of their points are in one component. -/
theorem exists_local_superlevel (hS : IsFibrewiseSubmanifold d S) {e₀ : E} {s₀ : P} {a₀ : ℝ}
    (he : (e₀, s₀) ∈ S) (ha : a₀ ≤ τ e₀) (hreg : a₀ < τ e₀ ∨ IsRegularPoint S τ (e₀, s₀))
    {W₀ : Set E} (hW₀ : W₀ ∈ 𝓝 e₀) :
    ∃ W ∈ 𝓝 e₀, W ⊆ W₀ ∧ ∃ N ∈ 𝓝 (s₀, a₀), ∀ q ∈ N, (∃ e ∈ W, (e, q.1) ∈ S ∧ q.2 < τ e) ∧
      ∀ e ∈ W, ∀ e' ∈ W, e ∈ upper S τ q.1 q.2 → e' ∈ upper S τ q.1 q.2 →
        e' ∈ connectedComponentIn (upper S τ q.1 q.2) e := by
  obtain ⟨Φ, L, hpΦ, -, hsnd, hs, hs', hmem⟩ := hS _ he
  set y₀ := (Φ (e₀, s₀)).1
  have hy₀ : y₀ ∈ L := (hmem _ hpΦ).1 he
  have hy₀' : (y₀, s₀) = Φ (e₀, s₀) := Prod.ext rfl (hsnd _ hpΦ).symm
  let ψ : E × P → E := fun x => (Φ.symm x).1
  have hψc : ContinuousOn ψ Φ.target := continuous_fst.comp_continuousOn Φ.continuousOn_symm
  have hψ0 : ψ (y₀, s₀) = e₀ := by simp [ψ, hy₀', Φ.left_inv hpΦ]
  have hψS : ∀ x ∈ Φ.target, x.1 ∈ L → (ψ x, x.2) ∈ S := fun x hx hxL => by
    have h2 : (Φ.symm x).2 = x.2 := by rw [← hsnd _ (Φ.map_target hx), Φ.right_inv hx]
    rw [show (ψ x, x.2) = Φ.symm x from Prod.ext rfl h2.symm, hmem _ (Φ.map_target hx),
      Φ.right_inv hx]
    exact hxL
  obtain ⟨w, hwL, r, hr, t₀, ht₀, N₁, hN₁, hbox, hrise⟩ := exists_rising_direction (τ := τ)
    (L := L) Φ.open_target hs' (hy₀' ▸ Φ.map_source hpΦ : (y₀, s₀) ∈ Φ.target)
    (hψ0.symm ▸ ha : a₀ ≤ τ (ψ (y₀, s₀)))
    (hreg.imp (fun h => show a₀ < τ (ψ (y₀, s₀)) by rwa [hψ0]) fun h => by
      obtain ⟨w, hwL, hne⟩ := (isRegularPoint_iff_chart he hpΦ hsnd hs hs' hmem).1 h
      rw [← hy₀'] at hne
      exact ⟨w, hwL, hne⟩)
  have hN₁' := mem_of_mem_nhds hN₁
  have hy0b : y₀ ∈ Metric.ball y₀ r := Metric.mem_ball_self hr
  have htop := hrise t₀ ⟨ht₀, le_rfl⟩
  have htopN : ∀ᶠ x : E × P × ℝ in 𝓝 (y₀, s₀, a₀), x.2.2 < τ (ψ (x.1 + t₀ • w, x.2.1)) := by
    have hin : (y₀ + t₀ • w, s₀) ∈ Φ.target :=
      (hbox s₀ hN₁' y₀ hy0b t₀ ⟨ht₀.le, le_rfl⟩).1
    have hc : ContinuousAt (fun x : E × P × ℝ => τ (ψ (x.1 + t₀ • w, x.2.1))) (y₀, s₀, a₀) :=
      τ.continuous.continuousAt.comp (ContinuousAt.comp (x := (y₀, s₀, a₀))
        (f := fun x : E × P × ℝ => (x.1 + t₀ • w, x.2.1))
        (hψc.continuousAt (Φ.open_target.mem_nhds hin)) (by fun_prop))
    exact (continuous_snd.comp continuous_snd).continuousAt.eventually_lt hc htop
  obtain ⟨V₂, hV₂, N₂, hN₂, hVN₂⟩ := mem_nhds_prod_iff.1 htopN
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hV₂
  set B : Set E := Metric.ball y₀ (min r₂ r)
  have hB₁ : B ⊆ Metric.ball y₀ r := Metric.ball_subset_ball (min_le_right _ _)
  have hB₂ : B ⊆ V₂ := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₂
  have hB0 : y₀ ∈ B := Metric.mem_ball_self (lt_min hr₂ hr)
  -- back in the space, first shrinking so that the chart covers and the top stays inside
  have hsrc : ∀ᶠ x : E × P in 𝓝 (e₀, s₀), x ∈ Φ.source ∧ (Φ x).1 ∈ B :=
    Filter.Eventually.and (Φ.open_source.mem_nhds hpΦ)
      ((continuous_fst.continuousAt.comp (Φ.continuousAt hpΦ)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hB0))
  obtain ⟨W', hW', N₃, hN₃, hWN'⟩ := mem_nhds_prod_iff.1 hsrc
  set W := W' ∩ W₀
  have hW : W ∈ 𝓝 e₀ := Filter.inter_mem hW' hW₀
  have hWN : W ×ˢ N₃ ⊆ _ := (prod_mono inter_subset_left subset_rfl).trans hWN'
  obtain ⟨t₁, ht₁, hin⟩ : ∃ t₁ ∈ Ioc (0 : ℝ) t₀, ψ (y₀ + t₁ • w, s₀) ∈ interior W := by
    have hc : ContinuousAt (fun t : ℝ => ψ (y₀ + t • w, s₀)) 0 := by
      refine (hψc.continuousAt (Φ.open_target.mem_nhds ?_)).comp
        (f := fun t : ℝ => (y₀ + t • w, s₀)) (by fun_prop)
      simpa using (hy₀' ▸ Φ.map_source hpΦ : (y₀, s₀) ∈ Φ.target)
    have := hc.preimage_mem_nhds (show interior W ∈ 𝓝 (ψ (y₀ + (0 : ℝ) • w, s₀)) by
      simpa [hψ0] using isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hW))
    obtain ⟨t₁, ht₁, h₁⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT ht₀)
      (mem_nhdsWithin_of_mem_nhds this)).exists
    exact ⟨t₁, ht₁, h₁⟩
  have htop₁ := hrise t₁ ht₁
  have hin₁ : (y₀ + t₁ • w, s₀) ∈ Φ.target :=
    (hbox s₀ hN₁' y₀ hy0b t₁ ⟨ht₁.1.le, ht₁.2⟩).1
  have hex : ∀ᶠ x : P × ℝ in 𝓝 (s₀, a₀), ψ (y₀ + t₁ • w, x.1) ∈ W ∧
      x.2 < τ (ψ (y₀ + t₁ • w, x.1)) := by
    have hc : ContinuousAt (fun x : P × ℝ => ψ (y₀ + t₁ • w, x.1)) (s₀, a₀) :=
      ContinuousAt.comp (x := (s₀, a₀)) (f := fun x : P × ℝ => (y₀ + t₁ • w, x.1))
        (hψc.continuousAt (Φ.open_target.mem_nhds hin₁)) (by fun_prop)
    exact Filter.Eventually.and (hc.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hin))
      (continuous_snd.continuousAt.eventually_lt (τ.continuous.continuousAt.comp hc) htop₁)
  refine ⟨W, hW, inter_subset_right, ((N₁ ∩ N₃) ×ˢ univ) ∩ N₂ ∩ _,
      Filter.inter_mem (Filter.inter_mem
    (prod_mem_nhds (Filter.inter_mem hN₁ hN₃) univ_mem) hN₂) hex, fun q hq => ?_⟩
  obtain ⟨⟨⟨⟨hq₁, hq₃⟩, -⟩, hq₂⟩, hqW, hqlt⟩ := hq
  refine ⟨⟨_, hqW, hψS (y₀ + t₁ • w, q.1)
    (hbox q.1 hq₁ y₀ hy0b t₁ ⟨ht₁.1.le, ht₁.2⟩).1
    (L.add_mem hy₀ (L.smul_mem _ hwL)), hqlt⟩, fun e heW e' he'W he he' => ?_⟩
  -- the two points are joined through the top of their vertical segments
  have hcoord : ∀ {x}, x ∈ W → x ∈ upper S τ q.1 q.2 →
      (Φ (x, q.1)).1 ∈ B ∧ (Φ (x, q.1)).1 ∈ L ∧ ψ ((Φ (x, q.1)).1, q.1) = x := by
    intro x hxW hx
    obtain ⟨hxs, hxB⟩ := hWN (show (x, q.1) ∈ W ×ˢ N₃ from ⟨hxW, hq₃⟩)
    refine ⟨hxB, (hmem _ hxs).1 hx.1, ?_⟩
    rw [show ((Φ (x, q.1)).1, q.1) = Φ (x, q.1) from Prod.ext rfl (hsnd _ hxs).symm]
    simp [ψ, Φ.left_inv hxs]
  obtain ⟨hyB, hyL, hy⟩ := hcoord heW he
  obtain ⟨hy'B, hy'L, hy'⟩ := hcoord he'W he'
  have hin₂ : ∀ z ∈ B, ∀ t ∈ Icc 0 t₀, (z + t • w, q.1) ∈ Φ.target := fun z hz t ht =>
    (hbox q.1 hq₁ z (hB₁ hz) t ht).1
  have hmem₂ : ∀ z ∈ B, z ∈ L → ∀ t ∈ Icc 0 t₀, ψ (z + t • w, q.1) ∈ member S q.1 :=
    fun z hz hzL t ht => hψS _ (hin₂ z hz t ht) (L.add_mem hzL (L.smul_mem _ hwL))
  have key := mem_connectedComponentIn_of_segments (G := upper S τ q.1 q.2)
    (F := fun x : E × ℝ => ψ (x.1 + x.2 • w, q.1)) ((convex_ball y₀ _).inter L.convex) ht₀.le
    (hψc.comp (Continuous.continuousOn (by fun_prop)) fun x hx => hin₂ _ hx.1.1 _ hx.2)
    (fun z hz => ⟨hmem₂ z hz.1 hz.2 t₀ ⟨ht₀.le, le_rfl⟩, le_of_lt (mem_ofPred.1
      (hVN₂ (show (z, q) ∈ V₂ ×ˢ N₂ from ⟨hB₂ hz.1, hq₂⟩)) :)⟩)
    (fun z hz hzG t ht => ⟨hmem₂ z hz.1 hz.2 t ht,
      ((by simpa using hzG.2 : q.2 ≤ τ (ψ (z, q.1)))).trans (hbox q.1 hq₁ z (hB₁ hz.1) t ht).2⟩)
    ⟨hyB, hyL⟩ ⟨hy'B, hy'L⟩ (by simpa [hy] using he) (by simpa [hy'] using he')
  simpa [hy, hy'] using key

/-- The hypotheses on a family used below: a closed fibrewise submanifold on which the parameter
and the height are proper. -/
structure IsProperFamily (d : ℕ) (S : Set (E × P)) (τ : E →L[ℝ] ℝ) : Prop where
  isSubmanifold : IsFibrewiseSubmanifold d S
  isClosed : IsClosed S
  isProperMap : IsProperMap fun q : S => (q.1.2, τ q.1.1)

namespace IsProperFamily

variable (h : IsProperFamily d S τ)
include h

/-- The slabs of the members are compact. -/
theorem isCompact_slab (s : P) (a b : ℝ) : IsCompact (slab (member S s) τ a b) := by
  have hK := h.isProperMap.isCompact_preimage (isCompact_singleton.prod isCompact_Icc :
    IsCompact (({s} : Set P) ×ˢ Icc a b))
  convert hK.image (continuous_fst.comp continuous_subtype_val) using 1
  ext e
  constructor
  · rintro ⟨he, hab⟩
    exact ⟨⟨(e, s), he⟩, ⟨rfl, hab⟩, rfl⟩
  · rintro ⟨⟨⟨e, t⟩, he⟩, ⟨rfl, hab⟩, rfl⟩
    exact ⟨he, hab⟩

/-- A property that holds near each point of a slab holds on all nearby slabs. -/
theorem eventually_forall_slab {s₀ : P} {a₀ b₀ : ℝ} {G : E → P × ℝ × ℝ → Prop}
    (hG : ∀ e ∈ slab (member S s₀) τ a₀ b₀, ∀ᶠ x : E × P × ℝ × ℝ in 𝓝 (e, s₀, a₀, b₀),
      x.1 ∈ slab (member S x.2.1) τ x.2.2.1 x.2.2.2 → G x.1 x.2) :
    ∀ᶠ q in 𝓝 (s₀, a₀, b₀), ∀ e ∈ slab (member S q.1) τ q.2.1 q.2.2, G e q := by
  let bad : Set (E × P × ℝ × ℝ) :=
    {x | x.1 ∈ slab (member S x.2.1) τ x.2.2.1 x.2.2.2 ∧ ¬ G x.1 x.2}
  let C : Set (S × ℝ × ℝ) := (fun x : S × ℝ × ℝ => (x.1.1.1, x.1.1.2, x.2)) ⁻¹' closure bad
  have hC : IsClosed C :=
      isClosed_closure.preimage (((continuous_fst.comp continuous_subtype_val).comp
    continuous_fst).prodMk
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd))
  let g : S × ℝ × ℝ → (P × ℝ) × ℝ × ℝ := Prod.map (fun q : S => (q.1.2, τ q.1.1)) id
  have hI : IsClosed (g '' C) := (h.isProperMap.prodMap isProperMap_id).isClosedMap C hC
  have key : ∀ t ∈ Icc (a₀ - 1) (b₀ + 1), ∀ᶠ z : (P × ℝ × ℝ) × ℝ in 𝓝 ((s₀, a₀, b₀), t),
      z.1.2.1 ≤ z.2 → z.2 ≤ z.1.2.2 → ((z.1.1, z.2), z.1.2) ∉ g '' C := by
    intro t _
    have hc : Continuous fun z : (P × ℝ × ℝ) × ℝ => z.1.2.1 := by fun_prop
    have hc' : Continuous fun z : (P × ℝ × ℝ) × ℝ => z.1.2.2 := by fun_prop
    rcases lt_or_ge t a₀ with hta | hta
    · exact (continuous_snd.continuousAt.eventually_lt hc.continuousAt hta).mono
        fun z hz h' => absurd h' (not_le.2 hz)
    rcases lt_or_ge b₀ t with htb | htb
    · exact (hc'.continuousAt.eventually_lt continuous_snd.continuousAt htb).mono
        fun z hz _ h' => absurd h' (not_le.2 hz)
    have hnot : ((s₀, t), a₀, b₀) ∉ g '' C := by
      rintro ⟨⟨⟨⟨e, s⟩, he⟩, ab⟩, hx, heq⟩
      obtain ⟨heq₁, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
      obtain ⟨x, hx₁, hx₂⟩ := mem_closure_iff_nhds.1 hx _ (hG e ⟨he, hta, htb⟩)
      exact hx₂.2 (hx₁ hx₂.1)
    have hm : Continuous fun z : (P × ℝ × ℝ) × ℝ => ((z.1.1, z.2), z.1.2) := by fun_prop
    exact Filter.Eventually.mono (hm.continuousAt.preimage_mem_nhds
      (x := ((s₀, a₀, b₀), t)) (hI.isOpen_compl.mem_nhds hnot)) fun z hz _ _ => hz
  have hb : ∀ᶠ q : P × ℝ × ℝ in 𝓝 (s₀, a₀, b₀), a₀ - 1 < q.2.1 ∧ q.2.2 < b₀ + 1 :=
    ((continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (sub_one_lt a₀))).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (lt_add_one b₀)))
  filter_upwards [hb, isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (z : P × ℝ × ℝ) (t : ℝ) => z.2.1 ≤ t → t ≤ z.2.2 → ((z.1, t), z.2) ∉ g '' C) key]
        with q hq hall e he
  by_contra hne
  exact hall (τ e) ⟨hq.1.le.trans he.2.1, he.2.2.trans hq.2.le⟩ he.2.1 he.2.2
    ⟨(⟨(e, q.1), he.1⟩, q.2), subset_closure ⟨he, hne⟩, rfl⟩

/-- **Reaching an open target persists.**  If every component of an upper part at a regular
level meets an open target containing the points above `b`, the same holds nearby. -/
theorem eventually_reach_target {s₀ : P} {a₀ b₀ : ℝ} (hreg : IsRegularHeight S τ s₀ a₀)
    {T : Set (E × P × ℝ × ℝ)} (hT : IsOpen T) (htop : ∀ x : E × P × ℝ × ℝ, x.2.2.2 < τ x.1 → x ∈ T)
    (hall : ∀ e ∈ upper S τ s₀ a₀,
      ∃ z ∈ connectedComponentIn (upper S τ s₀ a₀) e, (z, s₀, a₀, b₀) ∈ T) :
    ∀ᶠ q in 𝓝 (s₀, a₀, b₀), ∀ e ∈ upper S τ q.1 q.2.1,
      ∃ z ∈ connectedComponentIn (upper S τ q.1 q.2.1) e, (z, q) ∈ T := by
  let Good : E × P × ℝ × ℝ → Prop := fun x => x.1 ∈ upper S τ x.2.1 x.2.2.1 →
    ∃ z ∈ connectedComponentIn (upper S τ x.2.1 x.2.2.1) x.1, (z, x.2) ∈ T
  let G : Set E := {e | ∀ᶠ x in 𝓝 (e, s₀, a₀, b₀), Good x}
  have hGo : IsOpen G :=
    isOpen_setOfPred_eventually_nhds.preimage (f := fun e : E => (e, s₀, a₀, b₀)) (by fun_prop)
  have hGc : ∀ e ∈ upper S τ s₀ a₀, e ∈ closure (G ∩ upper S τ s₀ a₀) → e ∈ G := by
    intro e he hcl
    obtain ⟨W, hW, -, N, hN, hloc⟩ := exists_local_superlevel h.isSubmanifold he.1 he.2
      (he.2.lt_or_eq.imp id fun heq => hreg e he.1 heq.symm) univ_mem
    obtain ⟨e₁, he₁W, he₁G, he₁⟩ := mem_closure_iff_nhds.1 hcl _ (interior_mem_nhds.2 hW)
    obtain ⟨V, hV, M, hM, hVM⟩ := mem_nhds_prod_iff.1 (he₁G : ∀ᶠ x in 𝓝 (e₁, s₀, a₀, b₀), Good x)
    obtain ⟨W₁, -, hW₁, N₁, hN₁, hloc₁⟩ := exists_local_superlevel h.isSubmanifold he₁.1 he₁.2
      (he₁.2.lt_or_eq.imp id fun heq => hreg e₁ he₁.1 heq.symm)
      (Filter.inter_mem hV (mem_interior_iff_mem_nhds.1 he₁W))
    have hp : Tendsto (fun q : P × ℝ × ℝ => (q.1, q.2.1)) (𝓝 (s₀, a₀, b₀)) (𝓝 (s₀, a₀)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    refine mem_of_superset (prod_mem_nhds hW (Filter.inter_mem hM (Filter.inter_mem
      (hp hN) (hp hN₁)))) ?_
    rintro ⟨x, q⟩ ⟨hxW, hqM, hqN, hqN₁⟩ hx
    obtain ⟨x₁, hx₁W, hx₁, hx₁a⟩ := (hloc₁ _ hqN₁).1
    obtain ⟨z, hz, hzT⟩ := hVM (show (x₁, q) ∈ V ×ˢ M from ⟨(hW₁ hx₁W).1, hqM⟩) ⟨hx₁, hx₁a.le⟩
    refine ⟨z, ?_, hzT⟩
    rw [connectedComponentIn_eq ((hloc _ hqN).2 x hxW x₁ (hW₁ hx₁W).2 hx ⟨hx₁, hx₁a.le⟩)]
    exact hz
  have hG : ∀ e ∈ upper S τ s₀ a₀, e ∈ G := by
    intro e he
    obtain ⟨z, hz, hzT⟩ := hall e he
    have hzG : z ∈ G := (hT.eventually_mem hzT).mono fun x hx hxu =>
      ⟨x.1, mem_connectedComponentIn hxu, hx⟩
    set C := connectedComponentIn (upper S τ s₀ a₀) e
    have hsub : C ⊆ G := by
      intro y hy
      by_contra hyG
      obtain ⟨x, hx, hxG, hxc⟩ := isPreconnected_connectedComponentIn (F := upper S τ s₀ a₀)
        (x := e) G (closure (G ∩ upper S τ s₀ a₀))ᶜ hGo isClosed_closure.isOpen_compl
        (fun x hx => (em (x ∈ G)).imp id fun hxG hcl =>
          hxG (hGc x (connectedComponentIn_subset _ _ hx) hcl))
        ⟨z, hz, hzG⟩ ⟨y, hy, fun hcl => hyG (hGc y (connectedComponentIn_subset _ _ hy) hcl)⟩
      exact hxc (subset_closure ⟨hxG, connectedComponentIn_subset _ _ hx⟩)
    exact hsub (mem_connectedComponentIn he)
  filter_upwards [h.eventually_forall_slab (G := fun e q => Good (e, q))
    fun e he => (hG e ⟨he.1, he.2.1⟩).mono fun x hx _ => hx] with q hq e he
  rcases le_or_gt (τ e) q.2.2 with hle | hlt
  · exact hq e ⟨he.1, he.2, hle⟩ he
  · exact ⟨e, mem_connectedComponentIn he, htop (e, q) hlt⟩

/-- **Reaching is open** at regular levels. -/
theorem eventually_reaches {s₀ : P} {a₀ b₀ : ℝ} (ha : IsRegularHeight S τ s₀ a₀)
    (hb : IsRegularHeight S τ s₀ b₀) (hab : a₀ ≤ b₀) (hr : Reaches (member S s₀) τ a₀ b₀) :
    ∀ᶠ q in 𝓝 (s₀, a₀, b₀), Reaches (member S q.1) τ q.2.1 q.2.2 := by
  refine (h.eventually_reach_target ha (T := {x | x.2.2.2 < τ x.1})
    (isOpen_lt (by fun_prop) (by fun_prop)) (fun _ hx => hx) fun e he => ?_).mono
      fun q hq e he hae => ?_
  · obtain ⟨z, hz, hbz⟩ := hr e he.1 he.2
    have hzm := connectedComponentIn_subset _ _ hz
    obtain ⟨W, hW, -, N, hN, hloc⟩ := exists_local_superlevel h.isSubmanifold hzm.1 hbz
      (hbz.lt_or_eq.imp id fun heq => hb z hzm.1 heq.symm) univ_mem
    obtain ⟨z', hz'W, hz', hlt⟩ := (hloc _ (mem_of_mem_nhds hN)).1
    refine ⟨z', ?_, hlt⟩
    rw [connectedComponentIn_eq hz]
    exact connectedComponentIn_mono z (inter_subset_inter_right _ fun x hx => hab.trans hx)
      ((hloc _ (mem_of_mem_nhds hN)).2 z (mem_of_mem_nhds hW) z' hz'W ⟨hzm.1, hbz⟩ ⟨hz', hlt.le⟩)
  · obtain ⟨z, hz, hlt⟩ := hq e ⟨he, hae⟩
    exact ⟨z, hz, le_of_lt hlt⟩

/-- **Failing to reach is open** at regular levels. -/
theorem eventually_not_reaches {s₀ : P} {a₀ b₀ : ℝ} (ha : IsRegularHeight S τ s₀ a₀)
    (hr : ¬ Reaches (member S s₀) τ a₀ b₀) :
    ∀ᶠ q in 𝓝 (s₀, a₀, b₀), ¬ Reaches (member S q.1) τ q.2.1 q.2.2 := by
  obtain ⟨y, hy, hno⟩ : ∃ y ∈ slab (member S s₀) τ a₀ b₀,
      ∀ z ∈ connectedComponentIn (slab (member S s₀) τ a₀ b₀) y, τ z ≠ b₀ := by
    simpa [reaches_iff_slab τ.continuous (h.isCompact_slab s₀ a₀ b₀), and_assoc] using hr
  obtain ⟨O, U, hO, hU, hyO, hOb, he⟩ :=
    exists_isolated τ.continuous (h.isCompact_slab s₀ a₀ b₀) hy hno
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨K, hK, hOK, hKU⟩ := exists_compact_between hO
    (hU.inter (isOpen_lt τ.continuous continuous_const))
    (fun x hx => show x ∈ U ∩ {x | τ x < b₀} from ⟨((he ▸ hx : x ∈ _ ∩ U)).2, hOb hx⟩)
  obtain ⟨W, hW, hWK, N, hN, hloc⟩ := exists_local_superlevel h.isSubmanifold hy.1 hy.2.1
    (hy.2.1.lt_or_eq.imp id fun heq => ha y hy.1 heq.symm)
    (isOpen_interior.mem_nhds (hOK hyO))
  have hp : Tendsto (fun q : P × ℝ × ℝ => (q.1, q.2.1)) (𝓝 (s₀, a₀, b₀)) (𝓝 (s₀, a₀)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hfr : ∀ᶠ q in 𝓝 (s₀, a₀, b₀), ∀ x ∈ K,
      τ x < q.2.2 ∧ (x ∈ upper S τ q.1 q.2.1 → x ∈ interior K) := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => Filter.Eventually.and ?_ ?_
    · exact ((τ.continuous.comp continuous_snd).continuousAt.eventually_lt
        (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt (hKU hx).2)
    by_cases hxu : x ∈ upper S τ s₀ a₀
    · have hxO : x ∈ O := he.symm ▸ ⟨hxu, (hKU hx).1⟩
      exact Filter.Eventually.mono
          ((continuous_snd.continuousAt (x := ((s₀, a₀, b₀), x))).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hOK hxO))) fun z hz _ => hz
    · have hcl : IsClosed {z : (P × ℝ × ℝ) × E | z.2 ∈ upper S τ z.1.1 z.1.2.1} :=
        (h.isClosed.preimage (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).inter
          (isClosed_le (by fun_prop) (by fun_prop))
      exact Filter.Eventually.mono (hcl.isOpen_compl.mem_nhds (x := ((s₀, a₀, b₀), x)) hxu)
        fun z hz hz' => absurd hz' hz
  filter_upwards [hfr, hp hN] with q hq hqN
  have hcl : IsClosed (upper S τ q.1 q.2.1) :=
    (h.isClosed.preimage (Continuous.prodMk_left q.1)).inter
      (isClosed_le continuous_const τ.continuous)
  obtain ⟨x, hxW, hx, hxa⟩ := (hloc _ hqN).1
  refine not_reaches_of_isolated (O := upper S τ q.1 q.2.1 ∩ K)
    (hK.inter_left hcl) (isOpen_interior (s := K))
    ⟨x, ⟨hx, hxa.le⟩, interior_subset (hWK hxW)⟩ (fun z hz => (hq z hz.2).1) ?_
  exact Subset.antisymm (fun z hz => ⟨hz.1, (hq z hz.2).2 hz.1⟩)
      fun z hz => ⟨hz.1, interior_subset hz.2⟩

end IsProperFamily

end StableMappingClass.PositiveBoundary
