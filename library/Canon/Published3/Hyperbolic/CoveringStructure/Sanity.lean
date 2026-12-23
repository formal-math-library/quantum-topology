/-
Tests for the hyperbolic structures on the quotients of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelDilationGroup
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Links3.Hyperbolic.LocalIsometry
import Canon.Published3.Hyperbolic.CoveringStructure
import Canon.Published3.Hyperbolic.SpaceStructure

/-!
# Tests for the hyperbolic structures on the quotients of hyperbolic space

* The charts are exactly the maps `φ` for which `φ ∘ p` preserves the distance near each point.
* For each isometry `i` of the covering space onto `Hᵈ` the local inverses of `p` followed by `i`
  are charts.
* It is the only hyperbolic structure for which `p` is a local isometry.
* The identity covering gives hyperbolic space itself.
* A chart followed by the homeomorphism `x ↦ xₙ x`, which is not an isometry, is not a chart.
* Examples: the quotient of hyperbolic space by a group of isometries that acts freely and properly
  discontinuously, and a space with a complete hyperbolic structure `X ≃ H³/Γ`. For the group of the
  dilations `x ↦ 2ᵏ x` there are, at the common image of `x` and `2 x`, a chart with value `x` and a
  chart with value `2 x`.
-/

namespace Published3.Hyperbolic

open Metric Topology _root_.Hyperbolic

section Covering

variable {d : ℕ} {E M Γ : Type*} [MetricSpace E] [TopologicalSpace M] [Group Γ]
  [MulAction Γ E] [IsIsometricSMul Γ E] {hE : Nonempty (E ≃ᵢ Space d)} {p : E → M}
  {hp : IsQuotientCoveringMap p Γ}

/-- The charts are the maps whose composite with the projection preserves the distance near each
point. -/
theorem mem_coveringStructure_iff {φ : OpenPartialHomeomorph M (Space d)} :
    φ ∈ (coveringStructure hE hp).atlas ↔ ∀ e, p e ∈ φ.source →
      ∃ U ∈ 𝓝 e, ∀ a ∈ U, ∀ b ∈ U, dist (φ (p a)) (φ (p b)) = dist a b := by
  refine ⟨fun h e he => ?_, fun h e he => ?_⟩
  · obtain ⟨g, hg⟩ := h e he
    refine ⟨_, hg, fun a ha b hb => ?_⟩
    rw [show φ (p a) = g a from ha, show φ (p b) = g b from hb, g.dist_eq]
  · obtain ⟨U, hU, hφ⟩ := h e he
    obtain ⟨i⟩ := hE
    obtain ⟨g, hg⟩ := exists_isometryEquiv_eventually_eq (f := fun y => φ (p (i.symm y)))
      (x := i e) (U := i.symm ⁻¹' U)
      (i.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [i.symm_apply_apply]))
      fun y hy z hz => by rw [hφ _ hy _ hz, i.symm.dist_eq]
    refine ⟨i.trans g, (i.continuous.continuousAt.eventually hg).mono fun e' he' => ?_⟩
    rwa [i.symm_apply_apply] at he'

/-- A local inverse of the projection followed by any isometry of the covering space onto
hyperbolic space is a chart. -/
theorem exists_mem_coveringStructure (i : E ≃ᵢ Space d) (e : E) :
    ∃ φ ∈ (coveringStructure hE hp).atlas, p e ∈ φ.source ∧ ∀ᶠ e' in 𝓝 e, φ (p e') = i e' := by
  obtain ⟨φ, he, hi, hφ⟩ := exists_chart_of_isQuotientCoveringMap i hp e
  exact ⟨φ, hφ, he, hi⟩

/-- It is the only hyperbolic structure for which the projection is a local isometry. -/
theorem eq_coveringStructure {T : ManifoldStructure d M}
    (hT : ∀ φ ∈ T.atlas, ∀ e, p e ∈ φ.source →
      ∃ U ∈ 𝓝 e, ∀ a ∈ U, ∀ b ∈ U, dist (φ (p a)) (φ (p b)) = dist a b) :
    T = coveringStructure hE hp :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ => mem_coveringStructure_iff.2 (hT φ hφ)

end Covering

/-- For the identity covering of hyperbolic space the identity is a chart. -/
theorem refl_mem_coveringStructure (d : ℕ) : .refl (Space d) ∈
    (coveringStructure ⟨.refl (Space d)⟩ (GX.isQuotientCoveringMap_id_bot (E := Space d))).atlas :=
  fun _ _ => ⟨.refl _, .of_forall fun _ => rfl⟩

/-- The identity covering of hyperbolic space gives hyperbolic space as a hyperbolic manifold. -/
theorem coveringStructure_id (d : ℕ) :
    coveringStructure ⟨.refl (Space d)⟩ (GX.isQuotientCoveringMap_id_bot (E := Space d)) =
      spaceStructure d :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun _ hφ => hφ

/-- A chart followed by the homeomorphism `x ↦ xₙ x` of hyperbolic space is not a chart. -/
theorem trans_heightScale_notMem_coveringStructure {n : ℕ} {E M Γ : Type*} [MetricSpace E]
    [TopologicalSpace M] [Group Γ] [MulAction Γ E] [IsIsometricSMul Γ E]
    {hE : Nonempty (E ≃ᵢ Space (n + 1))} {p : E → M} {hp : IsQuotientCoveringMap p Γ}
    {φ : OpenPartialHomeomorph M (Space (n + 1))} (hφ : φ ∈ (coveringStructure hE hp).atlas)
    {e : E} (he : p e ∈ φ.source) :
    φ.trans (heightScale n).toOpenPartialHomeomorph ∉ (coveringStructure hE hp).atlas := by
  intro h
  obtain ⟨g, hg⟩ := hφ e he
  obtain ⟨U, hU, hs⟩ := mem_coveringStructure_iff.1 h e (by simpa using he)
  obtain ⟨_, ⟨e', ⟨he', hge'⟩, rfl⟩, hne⟩ := exists_dist_heightScale_ne (n := n) (x := g e)
    (g.toHomeomorph.isOpenMap.image_mem_nhds (Filter.inter_mem hU hg))
  refine hne ?_
  have h1 := hs e (mem_of_mem_nhds hU) e' he'
  change dist (heightScale n (φ (p e))) (heightScale n (φ (p e'))) = _ at h1
  rw [hg.self_of_nhds, show φ (p e') = g e' from hge'] at h1
  exact h1.trans (g.dist_eq e e').symm

section Quotient

variable {n : ℕ}

/-- The quotient of hyperbolic space by a group of isometries that acts freely and properly
discontinuously has exactly one hyperbolic structure whose charts are the maps that preserve the
distance near each point when they are read in hyperbolic space. -/
theorem existsUnique_quotient {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (free : ∀ g ∈ Γ, ∀ x : HalfSpaceModel n, g x = x → g = 1)
    (properlyDiscontinuous : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    ∃! S : ManifoldStructure (n + 1) (QuotientManifold Γ), ∀ φ, φ ∈ S.atlas ↔
      ∀ x, QuotientManifold.mk Γ x ∈ φ.source → ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
        dist (φ (QuotientManifold.mk Γ a)) (φ (QuotientManifold.mk Γ b)) = dist a b := by
  have hp := isQuotientCoveringMap_mk free properlyDiscontinuous
  exact ⟨coveringStructure (d := n + 1) ⟨.refl (HalfSpaceModel n)⟩ hp,
    fun φ => mem_coveringStructure_iff, fun T hT => eq_coveringStructure fun φ hφ => (hT φ).1 hφ⟩

/-- The group of the dilations `x ↦ 2ᵏ x` acts freely on hyperbolic space. -/
theorem free_dilation : ∀ g ∈ Subgroup.zpowers (HalfSpaceModel.dilation (n := n) 2 two_pos),
    ∀ x : HalfSpaceModel n, g x = x → g = 1 :=
  fun _ hg _ hx => HalfSpaceModel.eq_one_of_mem_zpowers_of_apply_eq (fun _ => rfl) hg hx

/-- The group of the dilations `x ↦ 2ᵏ x` acts properly discontinuously on hyperbolic space: a
dilation that moves a closed ball of radius `r` to a set meeting it has `|k| log 2 ≤ 2 r`. -/
theorem properlyDiscontinuous_dilation (c : HalfSpaceModel n) (r : ℝ) :
    {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      g ∈ Subgroup.zpowers (HalfSpaceModel.dilation (n := n) 2 two_pos) ∧
        (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  set γ := HalfSpaceModel.dilation (n := n) 2 two_pos
  refine ((Set.finite_Icc (-⌈2 * r / Real.log 2⌉) ⌈2 * r / Real.log 2⌉).image
    fun k : ℤ => γ ^ k).subset ?_
  rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hgx⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  refine ⟨k, ?_, rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hxh : 0 < x.height := x.2
  have hd : dist x ((γ ^ k) x) ≤ 2 * r := by
    have := dist_triangle_right x ((γ ^ k) x) c
    linarith [mem_closedBall.1 hx, mem_closedBall.1 hgx]
  have hh : ((γ ^ k) x).height = 2 ^ k * x.height := by
    have := HalfSpaceModel.zpow_apply_coe_of_two_smul (γ := γ) (fun _ => rfl) k x
    change ((γ ^ k) x).1 (Fin.last n) = _
    rw [this]
    rfl
  have hk : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  have h1 := HalfSpaceModel.height_mul_exp_neg_dist_le x ((γ ^ k) x)
  have h2 := HalfSpaceModel.height_mul_exp_neg_dist_le ((γ ^ k) x) x
  rw [hh, hk, mul_comm, mul_le_mul_iff_left₀ hxh, Real.exp_le_exp] at h1
  rw [hh, hk, mul_right_comm, ← Real.exp_add, mul_comm, mul_le_iff_le_one_right hxh,
    Real.exp_le_one_iff, dist_comm] at h2
  have h3 : |(k : ℝ)| ≤ 2 * r / Real.log 2 := by
    rw [le_div_iff₀ hlog, ← abs_of_pos hlog, ← abs_mul, abs_le]
    constructor <;> linarith
  have h4 : |(k : ℝ)| ≤ ⌈2 * r / Real.log 2⌉ := h3.trans (Int.le_ceil _)
  rw [← Int.cast_abs, Int.cast_le, abs_le] at h4
  exact h4

/-- The quotient of hyperbolic space by the group of the dilations `x ↦ 2ᵏ x` is a hyperbolic
manifold: at the common image of the points `x` and `2 x` there is a chart with value `x` and a
chart with value `2 x`. -/
theorem exists_charts_dilation (x : HalfSpaceModel n) :
    ∃ φ ∈ (coveringStructure (d := n + 1) ⟨.refl (HalfSpaceModel n)⟩
        (isQuotientCoveringMap_mk free_dilation properlyDiscontinuous_dilation)).atlas,
      ∃ ψ ∈ (coveringStructure (d := n + 1) ⟨.refl (HalfSpaceModel n)⟩
        (isQuotientCoveringMap_mk free_dilation properlyDiscontinuous_dilation)).atlas,
        QuotientManifold.mk _ x ∈ φ.source ∩ ψ.source ∧ φ (QuotientManifold.mk _ x) = x ∧
          ψ (QuotientManifold.mk _ x) = HalfSpaceModel.dilation 2 two_pos x := by
  obtain ⟨φ, hφ, hxφ, h1⟩ := exists_mem_coveringStructure (d := n + 1)
    (hE := ⟨.refl (HalfSpaceModel n)⟩)
    (hp := isQuotientCoveringMap_mk free_dilation properlyDiscontinuous_dilation)
    (.refl (HalfSpaceModel n)) x
  obtain ⟨ψ, hψ, hxψ, h2⟩ := exists_mem_coveringStructure (d := n + 1)
    (hE := ⟨.refl (HalfSpaceModel n)⟩)
    (hp := isQuotientCoveringMap_mk free_dilation properlyDiscontinuous_dilation)
    (HalfSpaceModel.dilation 2 two_pos) x
  exact ⟨φ, hφ, ψ, hψ, ⟨hxφ, hxψ⟩, h1.self_of_nhds, h2.self_of_nhds⟩

end Quotient

/-- A space `X` with a complete hyperbolic structure `X ≃ H³/Γ` has exactly one structure of a
hyperbolic manifold whose charts are the maps that preserve the distance near each point when they
are read in `H³`. -/
theorem existsUnique_complete {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    ∃! T : ManifoldStructure 3 X, ∀ φ, φ ∈ T.atlas ↔ ∀ q, S.proj q ∈ φ.source →
      ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, dist (φ (S.proj a)) (φ (S.proj b)) = dist a b := by
  exact ⟨coveringStructure nonempty_upperHalfSpace_isometryEquiv S.proj_isQuotientCoveringMap,
    fun φ => mem_coveringStructure_iff, fun T hT => eq_coveringStructure fun φ hφ => (hT φ).1 hφ⟩

end Published3.Hyperbolic
