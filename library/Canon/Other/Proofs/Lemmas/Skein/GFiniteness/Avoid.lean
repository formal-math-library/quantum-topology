import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Avoid
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Map

/-!
# Moving ribbon graphs off the spine of a graph model

A ribbon graph in a three-manifold is carried off a closed set covered by countably many
curves, inside any neighbourhood of it: first the centres of its coupons are moved off, then the
coupons are shrunk about their centres, and last the strands are moved, the coupons staying off.
So every closed ribbon graph is isotopic to one that avoids the spine of a graph model, and these
span the skein module of a ribbon category.

## Main statements

* `ClosedEmbeddedRibbonGraph.exists_isIsotopic_disjoint`: moving a graph off curves.
* `RibbonSkeinModule.span_disjoint_spine_eq_top`: graphs off the spine span.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- An isotopy supported near a ribbon graph carries all that it covers off a closed set covered by
countably many curves. -/
theorem EmbeddedRibbonGraph.exists_isIsotopicToIdIn_disjoint_image
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) {ι : Type*} [Countable ι] {k : ι → ℝ → M}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) {K : Set M} (hK : IsClosed K)
    (hKk : K ⊆ ⋃ j, range (k j)) {V : Set M} (hV : IsOpen V) (hTV : T.image ⊆ V) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧ Disjoint (h '' T.image) K := by
  set c₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  have hc₀ : c₀ ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [c₀]
  -- the centres of the coupons
  obtain ⟨τ, hτ, hτK⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hK hKk
    (γ := fun c (_ : ℝ) => T.coupon c c₀) (S := fun _ => {0}) (fun _ => isCompact_singleton)
    (fun _ => convex_singleton 0) (fun _ => contMDiffOn_const) isCompact_empty
    (empty_disjoint _) hV (by rintro c _ ⟨_, -, rfl⟩; exact hTV (T.coupon_mem_image c hc₀))
  have hc : ∀ c, τ (T.coupon c c₀) ∉ K := fun c =>
    disjoint_left.1 hτK ⟨_, .inr (mem_iUnion.2 ⟨c, 0, rfl, rfl⟩), rfl⟩
  -- the factor by which the coupons are shrunk
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      τ (T.coupon c (c₀ + μ • (p - c₀))) ∉ K := eventually_all.2 fun c =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun p _ => by
      have hcont : Continuous fun x : ℝ × (ℝ × ℝ) => τ (T.coupon c (c₀ + x.1 • (x.2 - c₀))) :=
        hτ.contMDiff.continuous.comp ((T.smooth_coupon c).continuous.comp (by fun_prop))
      exact hcont.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds (by simpa using hc c))
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨σ, hσ, hσc⟩ := Skein.exists_shrink_coupons T hV
    (fun c x hx => hTV (.inr (mem_iUnion.2 ⟨c, hx⟩))) hμ0 hμ1
  set g := τ ∘ σ
  have hg : IsIsotopicToIdIn (𝓡 3) V g := hτ.comp hσ
  -- the strands
  have hsm : ∀ e, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (g ∘ T.curve e) (Icc 0 1) := fun e =>
    hg.contMDiff.comp_contMDiffOn (by
      rcases e with i | i
      · exact (T.isFramedLinkBand.contMDiff_proj i).contMDiffOn
      · exact (Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn (T.smooth_edge i))
  have hdom : ∀ e, Icc (0 : ℝ) 1 ⊆ T.domain e := fun e => by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl]
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hK hKk
    (γ := fun e => g ∘ T.curve e) (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1) hsm (B := g '' ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1)
    ((isCompact_iUnion fun c => isCompact_Icc.image (T.smooth_coupon c).continuous).image
      hg.contMDiff.continuous)
    (by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      show τ (σ (T.coupon c p)) ∉ K
      rw [hσc c p hp]
      exact hμ c p hp)
    hV (fun e => by
      rintro _ ⟨t, ht, rfl⟩
      exact hg.mapsTo (hTV (.inl (mem_iUnion.2 ⟨e, t, hdom e ht, rfl⟩))))
  refine ⟨h ∘ g, hh.comp hg, hd.mono_left ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine mem_image_of_mem h ?_
  rcases hx with hx | hx
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, T.curve e t = T.curve e s := by
      rcases e with i | i
      · obtain ⟨s, hs, hts⟩ :=
          Periodic.exists_mem_Ico₀ (T.isFramedLinkBand.periodic i) one_pos t
        exact ⟨s, Ico_subset_Icc_self hs, congrArg (fun q => q.proj) hts⟩
      · exact ⟨t, ht, rfl⟩
    exact .inr (mem_iUnion.2 ⟨e, s, hs, congrArg g hst.symm⟩)
  · exact .inl ⟨x, hx, rfl⟩

/-- A closed ribbon graph is isotopic, inside any neighbourhood of it, to one off a closed set
covered by countably many curves. -/
theorem ClosedEmbeddedRibbonGraph.exists_isIsotopic_disjoint
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M) {ι : Type*} [Countable ι] {k : ι → ℝ → M}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) {K : Set M} (hK : IsClosed K)
    (hKk : K ⊆ ⋃ j, range (k j)) {V : Set M} (hV : IsOpen V) (hTV : T.1.image ⊆ V) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M,
      T.IsIsotopic T' ∧ T'.1.image ⊆ V ∧ Disjoint T'.1.image K := by
  obtain ⟨h, hh, hd⟩ := T.1.exists_isIsotopicToIdIn_disjoint_image hk hK hKk hV hTV
  have hmaps := hh.mapsTo
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh
  have hinj : ∀ s, Injective (Φ s) := fun s => (Φ s).injective
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ s) x) := fun s x =>
    ((Φ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  have himage := T.1.image_map (hΦ.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id))
    (hinj 1) (himm 1)
  exact ⟨_, T.isIsotopic_map (g := fun s => Φ s) hΦ hinj himm hΦ0,
    himage.trans_subset ((image_mono hTV).trans hmaps.image_subset),
    hd.mono_left himage.subset⟩

namespace Skein.GraphModel

variable {o : ManifoldOrientation (𝓡 3) M} (Γ : GraphModel o)

/-- A closed ribbon graph is isotopic, inside any neighbourhood of it, to one that avoids the
spine. -/
theorem exists_ribbonGraph_disjoint_spine (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M)
    {V : Set M} (hV : IsOpen V) (hTV : T.1.image ⊆ V) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M,
      T.IsIsotopic T' ∧ T'.1.image ⊆ V ∧ Disjoint T'.1.image Γ.spine := by
  obtain ⟨ι, _, k, hk, -, hcov⟩ := Γ.exists_periodic_cover_spine
  have hK : IsClosed Γ.spine :=
    (((isCompact_iUnion fun _ => isCompact_singleton).union (isCompact_iUnion fun _ =>
      isCompact_Icc.image ((Γ.isPositiveEmbedding_ball _).2.1.continuous.comp (by fun_prop)))).union
      (isCompact_iUnion fun _ =>
        isCompact_Icc.image ((Γ.isPositiveEmbedding_tube _).2.1.continuous.comp
          (by fun_prop)))).isClosed
  exact T.exists_isIsotopic_disjoint hk hK hcov hV hTV

end Skein.GraphModel

namespace RibbonSkeinModule

variable {o : ManifoldOrientation (𝓡 3) M} {R : Type w} [CommRing R]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- The skein module of a ribbon category is spanned by graphs that avoid the spine of a graph
model. -/
theorem span_disjoint_spine_eq_top (Γ : Skein.GraphModel o) :
    Submodule.span R (mk (V := V) o R '' {T | Disjoint T.1.image Γ.spine}) = ⊤ := by
  refine eq_top_iff.2 ((span_range_mk (o := o) (R := R) (V := V)).ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨T, rfl⟩
  obtain ⟨T', hiso, -, hd⟩ :=
    Γ.exists_ribbonGraph_disjoint_spine T isOpen_univ (subset_univ _)
  rw [mk_eq_mk_of_isIsotopic R hiso]
  exact Submodule.subset_span ⟨T', hd, rfl⟩

end RibbonSkeinModule

end Canon

end
