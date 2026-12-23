/-
Walls over curves near the lines of a multicurve.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.AxisClass

/-!
# Walls near the lines of a multicurve

Transformations which move a point across no wall compose, a line reached without a crossing
moves a point across no wall over a disjoint curve, and a lift runs across no more walls in a
period than the curves meet.  A power other than the identity of the transformation of a line
moves every wall over a curve of another class.

## Main results

* `NormalSurfaces.Conjugacy.sepWalls_line_eq_empty`
* `NormalSurfaces.Conjugacy.ncard_sepWalls_segment`
* `NormalSurfaces.Conjugacy.MarkedSurface.moveWall_ne`, `MarkedSurface.disjoint_members`
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

section Walls

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {W : TwoSidedFamily ι X E}
  {h k : Canon.deckTransformations W.proj} {u : E}

/-- Transformations moving a point across no wall compose. -/
theorem sepWalls_mul_smul_eq_empty (hu : W.proj u ∉ ⋃ i, W.set i)
    (hh : sepWalls W u (h • u) = ∅) (hk : sepWalls W u (k • u) = ∅) :
    sepWalls W u ((h * k) • u) = ∅ := by
  refine subset_empty_iff.1 ((sepWalls_subset_union u (h • u) _).trans ?_)
  rw [mul_smul, ← image_moveWall_sepWalls h hu
    (by rwa [show W.proj (k • u) = W.proj u from k.2 u]), hh, hk, image_empty, union_empty]

/-- The inverse of a transformation moving a point across no wall moves it across none. -/
theorem sepWalls_zpow_smul_eq_empty (hu : W.proj u ∉ ⋃ i, W.set i)
    (hh : sepWalls W u (h • u) = ∅) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    sepWalls W u (h ^ n • u) = ∅ := by
  rcases hn with rfl | rfl
  · rwa [zpow_one]
  · rw [zpow_neg_one, sepWalls_comm]
    have := image_moveWall_sepWalls h⁻¹ hu (v := h • u)
      (by rwa [show W.proj (h • u) = W.proj u from h.2 u])
    rwa [hh, image_empty, inv_smul_smul, eq_comm] at this

end Walls

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {W : TwoSidedFamily Unit F E}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] in
/-- The lift of a curve which meets a wall over it is in that wall. -/
theorem mem_wall_of_mem {c : SimpleClosedCurve (𝓡 2) F} (hset : ∀ i, W.set i = c.range)
    {L : C(ℝ, E)} (hL : ∀ t, W.proj (L t) = c t) {D : W.Wall} {t : ℝ} (ht : L t ∈ D.1.2)
    (s : ℝ) : L s ∈ D.1.2 := by
  rw [D.eq_connectedComponentIn ht]
  exact (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨t, rfl⟩
    (range_subset_iff.2 fun u => by rw [mem_preimage, hset, hL]; exact mem_range_self _) ⟨s, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A line which a path reaches from a point with no wall between moves the point across no
wall. -/
theorem sepWalls_line_eq_empty {c e η : SimpleClosedCurve (𝓡 2) F}
    (hset : ∀ i, W.set i = e.range) (hce : e = c ∨ Disjoint e.range c.range) {Y L : C(ℝ, E)}
    (hY : ∀ t, W.proj (Y t) = η t) (hL : ∀ t, W.proj (L t) = c t)
    {h : Canon.deckTransformations W.proj} (hh : ∀ t, L (t + 1) = h • L t) {m t₀ x : ℝ}
    (h₀ : Y t₀ = L x) (hm : η m ∉ e.range) (hfree : ∀ t ∈ [[m, t₀]], t ≠ t₀ → η t ∉ e.range) :
    sepWalls W (Y m) (h • Y m) = ∅ := by
  refine eq_empty_of_forall_notMem fun D hD => hD ?_
  have hoff : ∀ {t}, η t ∉ e.range → Y t ∉ D.1.2 := fun ht hmem => ht <| by
    rw [← hY, ← hset D.1.1]
    exact D.proj_mem hmem
  by_cases hmeet : ∃ t, L t ∈ D.1.2
  · obtain ⟨t, ht⟩ := hmeet
    have hec : e = c := hce.resolve_right fun hdis =>
      disjoint_left.1 hdis (hset D.1.1 ▸ D.proj_mem ht) (hL t ▸ mem_range_self t)
    have hDh : moveWall h D = D := TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _)
      (smul_mem_moveWall h ht) (by
        rw [← hh]
        exact mem_wall_of_mem (fun i => (hset i).trans (by rw [hec])) hL ht _)
    conv_rhs => rw [← hDh]
    exact (side_smul h (hoff hm)).symm
  · push Not at hmeet
    have hpath : ∀ t ∈ [[m, t₀]], Y t ∉ D.1.2 ∧ h • Y t ∉ D.1.2 := by
      intro t ht
      by_cases e1 : t = t₀
      · subst e1
        rw [h₀, ← hh]
        exact ⟨hmeet _, hmeet _⟩
      · refine ⟨hoff (hfree t ht e1), fun hmem => hfree t ht e1 ?_⟩
        rw [← hY, ← hset D.1.1, ← show W.proj (h • Y t) = W.proj (Y t) from h.2 _]
        exact D.proj_mem hmem
    rw [TwoSidedFamily.side_eq_of_isPreconnected Y.continuous isPreconnected_uIcc
        (fun t ht => (hpath t ht).1) left_mem_uIcc right_mem_uIcc, h₀,
      TwoSidedFamily.side_eq_of_isPreconnected L.continuous isPreconnected_univ
        (fun t _ => hmeet t) (mem_univ x) (mem_univ (x + 1)), hh, ← h₀]
    exact TwoSidedFamily.side_eq_of_isPreconnected (γ := fun t => h • Y t)
      (h.1.continuous.comp Y.continuous) isPreconnected_uIcc (fun t ht => (hpath t ht).2)
      right_mem_uIcc left_mem_uIcc

/-- The walls over a curve between two points of a lift less than a period apart are no more
than the common points. -/
theorem ncard_sepWalls_segment (o : ManifoldOrientation (𝓡 2) F)
    {θ c : SimpleClosedCurve (𝓡 2) F} (hset : ∀ i, W.set i = θ.range) (ht : c.IsTransverse θ)
    {L : C(ℝ, E)} (hL : ∀ t, W.proj (L t) = c t) {u v : ℝ} (huv : |v - u| ≤ 1)
    (hu : c u ∉ θ.range) (hv : c v ∉ θ.range) :
    (sepWalls W (L u) (L v)).ncard ≤ (c.range ∩ θ.range).ncard := by
  wlog h : u ≤ v generalizing u v
  · rw [sepWalls_comm]
    exact this (by rwa [abs_sub_comm]) hv hu (not_le.1 h).le
  rw [← ENat.natCast_le_natCast, (finite_sepWalls (L u) (L v)).cast_ncard_eq,
    (finite_inter_range o ht).cast_ncard_eq]
  refine (encard_sepWalls_le L.continuous h ()).trans ?_
  rw [hset, show (fun s => W.proj (L s)) = c.toFun from funext hL]
  refine encard_le_encard_of_injOn (f := c.toFun) (fun t ht => ⟨⟨t, rfl⟩, ht.2⟩) ?_
  refine InjOn.mono (fun t ht => (show u ≤ t ∧ t < u + 1 from ⟨ht.1.1, ?_⟩)) (c.injOn_Ico u)
  exact lt_of_le_of_ne (ht.1.2.trans (by linarith [(abs_le.1 huv).2])) fun e1 =>
    hu (show c u ∈ θ.range by rw [← c.periodic u]; exact e1 ▸ ht.2)

namespace MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {p : E → M.carrier}

/-- The transformation of a band sum has at most one chosen class, which it has unless it is the
identity. -/
theorem exists_classSet (hp : IsCoveringMap p) {k : Canon.deckTransformations p}
    (h : HasCurve p k) :
    ∃ Z : Finset M.Curve, Z.card ≤ 1 ∧ (∀ z ∈ Z, M.IsAxisClass p k z) ∧ (k ≠ 1 → Z.Nonempty) := by
  by_cases hk : k = 1
  · exact ⟨∅, by simp, by simp, fun h1 => absurd hk h1⟩
  · obtain ⟨z, hz⟩ := exists_isAxisClass hp h hk
    exact ⟨{z}, by simp, by simp [hz], fun _ => Finset.singleton_nonempty z⟩

/-- A power other than the identity of the transformation of a line moves every wall over a curve
of another class that avoids the line. -/
theorem moveWall_ne {c x : M.Curve} {γ ξ : SimpleClosedCurve (𝓡 2) M.carrier}
    (hγ : M.Carries γ c.1) (hξ : M.Carries ξ x.1) (hne : x ≠ c)
    {W : TwoSidedFamily Unit M.carrier E} (hset : ∀ i, W.set i = ξ.range) {L : C(ℝ, E)}
    (hL : ∀ t, W.proj (L t) = γ t)
    {h : Canon.deckTransformations W.proj} (hh : ∀ t, L (t + 1) = h • L t) {n : ℤ} (hn : n ≠ 0)
    (D : W.Wall) : moveWall (h ^ n) D ≠ D := by
  intro hD
  obtain ⟨w, hw⟩ := exists_mem_wall D
  obtain ⟨u, hu⟩ : W.proj w ∈ ξ.range := hset D.1.1 ▸ D.proj_mem hw
  obtain ⟨Λ, ⟨hΛu, hΛ⟩, -⟩ := W.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨ξ.toFun, ξ.contMDiff_toFun.continuous⟩ u w hu.symm
  have hΛξ : ∀ t, W.proj (Λ t) = ξ t := congrFun hΛ
  obtain ⟨g, hg0⟩ := exists_deckTransformation_apply_eq W.isCoveringMap
    (show W.proj (Λ 1) = W.proj (Λ 0) by
      rw [hΛξ, hΛξ, ← zero_add (1 : ℝ), ξ.periodic])
  have hg : ∀ t, Λ (t + 1) = g • Λ t := congrFun (W.isCoveringMap.eq_of_comp_eq
    (Λ.continuous.comp (continuous_add_const 1)) (g.1.continuous.comp Λ.continuous)
    (funext fun t => show W.proj (Λ (t + 1)) = W.proj (g • Λ t) by
      rw [show W.proj (g • Λ t) = W.proj (Λ t) from g.2 _, hΛξ, hΛξ, ξ.periodic]) 0
    (show Λ (0 + 1) = g • Λ 0 by rw [zero_add]; exact hg0.symm))
  have hmem : h ^ n • Λ u ∈ range Λ := by
    rw [← ξ.component_eq_range W.isCoveringMap Λ.continuous hΛξ u, hΛu, ← hset D.1.1,
      ← D.eq_connectedComponentIn hw]
    have := smul_mem_moveWall (h ^ n) hw
    rwa [hD] at this
  obtain ⟨v, hv⟩ := hmem
  obtain ⟨m, hm⟩ := ξ.injective_mod u v (by
    rw [← hΛξ, ← hΛξ, hv]
    exact ((h ^ n).2 _).symm)
  have hgh : g ^ m = h ^ n := eq_of_smul_eq_smul W.isCoveringMap (e := Λ u) (by
    rw [← deckTransformations_apply_add_int g hg, ← hm, hv])
  have := M.isHomotopicTo_of_zpow_eq W.isCoveringMap hξ.not_null hγ.not_null hΛξ hg hL hh hn hgh
  exact hne (Subtype.ext ((hγ.of_isHomotopicTo this).unique hξ).symm)

variable {C : Finset M.Curve}
  {d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier}

/-- Members of a minimal family carrying a multicurve are disjoint. -/
theorem disjoint_members (hd : SimpleClosedCurve.IsMinimalFamily d)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) (hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1)
    {c c' : C} (h : c ≠ c') : Disjoint (d (.inl c)).range (d (.inl c')).range := by
  obtain ⟨o⟩ := M.nonempty_orientation
  have hne : (Sum.inl c : C ⊕ Unit) ≠ .inl c' := fun e => h (Sum.inl_injective e)
  have h0 := inter_eq_ncard (hdc c) (hdc c') (hd.transverse hne) (hd.minimal hne)
  rw [hC _ c.2 _ c'.2, eq_comm, ncard_eq_zero (finite_inter_range o (hd.transverse hne))] at h0
  exact disjoint_iff_inter_eq_empty.2 h0

end MarkedSurface

end NormalSurfaces.Conjugacy

end
