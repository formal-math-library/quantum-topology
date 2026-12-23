/-
Thin wedges exist for equivariant layouts.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Moved

/-!
# Thin wedges

The depth of thick points and the thinness of the wedges are asked of the finitely many orbits of
two-dimensional cells only, so for an equivariant layout suitable constants exist.

## Main results

* `SpineCalculus.Filling.Layout.IsEquivariant.stackHeight_rep`: heights move along.
* `SpineCalculus.Filling.exists_isSlim`: thin wedges exist.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells SpineCalculus.EpsteinPenner
open Finsupp (linearCombination)
open scoped Topology

namespace SpineCalculus.Filling

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι}
  (ρ : S.Action G) {L : Layout ι}

include ρ

omit [DecidableEq ι] in
/-- The combination of moved weights is the moved combination. -/
theorem linearCombination_mapDomain_smul (g : G) (c : ι →₀ ℝ) :
    linearCombination ℝ S.site (c.mapDomain (g • ·)) =
      ρ.rep g (linearCombination ℝ S.site c) := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun a _ => by simp [ρ.rep_site]

omit ρ in
/-- Moved weights are weights on the moved set. -/
theorem IsWeights.mapDomain_smul {A : Finset ι} {c : ι →₀ ℝ} (hc : IsWeights A c) (g : G) :
    IsWeights (A.image (g • ·)) (c.mapDomain (g • ·)) := by
  refine ⟨fun a => ?_, Finsupp.mapDomain_support.trans (Finset.image_subset_image
      hc.support_subset)⟩
  have e : a = g • (g⁻¹ • a) := (smul_inv_smul g a).symm
  rw [e, Finsupp.mapDomain_apply (MulAction.injective g)]
  exact hc.nonneg _

/-- Moved points of a cone lie in the moved cone. -/
theorem InCone.rep {A : Finset ι} {z : Space} (hz : InCone S.site A z) (g : G) :
    InCone S.site (A.image (g • ·)) (ρ.rep g z) := by
  obtain ⟨c, hc, rfl⟩ := hz
  exact ⟨_, hc.mapDomain_smul g, linearCombination_mapDomain_smul ρ g c⟩

/-- The mean of a moved set is the moved mean. -/
theorem siteMean_image (A : Finset ι) (g : G) :
    siteMean S (A.image (g • ·)) = ρ.rep g (siteMean S A) := by
  rw [siteMean, siteMean, map_smul, map_sum, Finset.card_image_of_injective _ (MulAction.injective
      g),
    Finset.sum_image (MulAction.injective g).injOn]
  simp [ρ.rep_site]

/-- Every two-dimensional cell is moved into one finite set of sites. -/
theorem exists_finset_twoCell :
    ∃ K : Finset (Finset ι), ∀ F, IsTwoCell S F → ∃ g : G, F.image (g • ·) ∈ K := by
  obtain ⟨F₀, hF₀⟩ := exists_finset_forall_vertex ρ
  refine ⟨F₀.powerset, fun F hF => ?_⟩
  obtain ⟨A, B, hA, -, -, rfl, -⟩ := hF
  obtain ⟨hv, hc⟩ := hA.centre_spec
  obtain ⟨g, hg⟩ := hF₀ _ hv
  refine ⟨g, Finset.mem_powerset.2 fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  exact hg (smul_mem_smul_set (hc.symm ▸ (Finset.mem_inter.1 hb).1))

variable {ρ}

namespace Layout.IsEquivariant

variable (hE : L.IsEquivariant ρ) (hL : IsLayout S L) {F : Finset ι} (hF : IsTwoCell S F)

include hE hL hF

/-- The forms and the directions move along. -/
theorem form_rep (g : G) : (∀ z, L.form S (F.image (g • ·)) (ρ.rep g z) = L.form S F z) ∧
    L.dir S (F.image (g • ·)) = ρ.rep g (L.dir S F) := by
  obtain ⟨hb, ha, -, -⟩ := hL.cells F hF
  obtain ⟨h1, h2, -, -, -⟩ := hE.twoCell g F hF
  have hform : ∀ z, L.form S (F.image (g • ·)) (ρ.rep g z) = L.form S F z := fun z => by
    rw [Layout.form, Layout.form, facetForm, facetForm, h1, h2, (isCellSet_image ρ hb g).2,
      (isCellSet_image ρ ha g).2, ← map_sub (ρ.rep g), ρ.polar_rep]
  refine ⟨hform, ?_⟩
  have := hform (siteMean S (L.below F))
  rw [← siteMean_image ρ (L.below F) g] at this
  simp only [Layout.form] at this
  rw [Layout.dir, Layout.dir, map_smul, map_sub, h1]
  rw [h1] at this
  rw [this, siteMean_image ρ, siteMean_image ρ]

/-- **The heights of the stacks move along.** -/
theorem stackHeight_rep (g : G) {k : ℕ} (z : Space) :
    L.stackHeight S (F.image (g • ·)) k (ρ.rep g z) = L.stackHeight S F k z := by
  obtain ⟨-, -, -, h4, -⟩ := hE.twoCell g F hF
  unfold Layout.stackHeight offset
  refine Finset.sum_congr rfl fun j _ => ?_
  exact thickness_map (hE.det_pos g).ne' (coneDet_map (ρ.rep g))
    (fun i => by rw [h4, ← ρ.rep_site]) (hE.form_rep hL hF g).2 z

end Layout.IsEquivariant

/-- **Thin wedges exist.** -/
theorem exists_isSlim (hE : L.IsEquivariant ρ) (hL : IsLayout S L) :
    ∃ κ ε, IsSlim S L κ ε := by
  classical
  obtain ⟨K, hK⟩ := exists_finset_twoCell ρ
  -- one depth for the representatives
  have hdepth : ∀ F ∈ K, ∀ᶠ e in 𝓝[>] (0 : ℝ), IsTwoCell S F → ∀ z, InCone S.site F z →
      InCone S.site F (z - (e * L.stackHeight S F (L.len F) z) • siteMean S F) := fun F _ => by
    by_cases hF : IsTwoCell S F
    · obtain ⟨e₀, he₀, hsub⟩ := (hL.isFlipSequence hF).exists_inCone_sub (f := siteMean S F)
        (InCone.mem_span ((InCone.sum F fun a ha => InCone.vertex ha).smul
          (inv_nonneg.2 (Nat.cast_nonneg _))))
      filter_upwards [Ioc_mem_nhdsGT he₀] with e he _ z hz
      exact hsub e he.1.le he.2 z hz
    · exact Filter.Eventually.of_forall fun _ h => absurd h hF
  obtain ⟨ε, hεK, hε⟩ :=
    (((Filter.eventually_all_finset K).2 hdepth).and self_mem_nhdsWithin).exists
  -- one thinness for the representatives
  have hsmall : ∀ F ∈ K, ∀ᶠ x in 𝓝[>] (0 : ℝ), IsTwoCell S F →
      4 * x ≤ ε * L.form S F (siteMean S (L.below F)) ∧
        ∀ H ∈ (L.below F).powerset, IsTwoCell S H → L.below F = L.below H → F ≠ H →
          4 * x ≤ ε * L.form S F (siteMean S H) := fun F _ => by
    by_cases hF : IsTwoCell S F
    · have small : ∀ r : ℝ, 0 < r → ∀ᶠ x in 𝓝[>] (0 : ℝ), 4 * x ≤ r := fun r hr => by
        filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < r / 4 by positivity)] with x hx
        linarith [hx.2]
      refine ((small _ (mul_pos hε (hL.dir_spec hF).1)).and
        ((Filter.eventually_all_finset _).2 fun H hH => ?_)).mono fun x hx _ => hx
      by_cases hh : IsTwoCell S H ∧ L.below F = L.below H ∧ F ≠ H
      · obtain ⟨hH2, he, hne⟩ := hh
        refine (small _ (mul_pos hε ?_)).mono fun x hx _ _ _ => hx
        obtain ⟨h1, h2, -, -⟩ := hL.cells F hF
        obtain ⟨hHb, -, h3, -, -⟩ := hL.twoCell_spec hH2
        obtain ⟨a, ha, hna⟩ := Finset.not_subset.1 fun hsub =>
          hne (hL.eq_of_subset_above hF hH2 he.symm hsub).symm
        rw [siteMean, map_smul, map_sum, smul_eq_mul]
        refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (by omega))) (Finset.sum_pos'
          (fun b hb => (h1.facetForm_nonneg h2 (he ▸ hHb hb)).1) ⟨a, ha, ?_⟩)
        exact (h1.facetForm_nonneg h2 (he ▸ hHb ha)).1.lt_of_ne' fun e =>
          hna ((h1.facetForm_nonneg h2 (he ▸ hHb ha)).2.1 e)
      · exact Filter.Eventually.of_forall fun x a b c => absurd ⟨a, b, c⟩ hh
    · exact Filter.Eventually.of_forall fun _ h => absurd h hF
  obtain ⟨κ, hκK, hκ⟩ :=
    (((Filter.eventually_all_finset K).2 hsmall).and self_mem_nhdsWithin).exists
  -- every two-dimensional cell is a translate of a representative
  have hrep : ∀ F, IsTwoCell S F → ∃ F₀ ∈ K, ∃ g : G, IsTwoCell S F₀ ∧ F = F₀.image (g • ·) :=
    fun F hF => by
      obtain ⟨g, hg⟩ := hK F hF
      refine ⟨_, hg, g⁻¹, isTwoCell_image ρ hF g, ?_⟩
      simp [Finset.image_image, Function.comp_def]
  refine ⟨κ, ε, hL, hκ, hε, fun F hF z hz => ?_, fun F hF => ?_, fun F H hF hH he hne => ?_⟩
  · obtain ⟨F₀, hK₀, g, hF₀, rfl⟩ := hrep F hF
    obtain ⟨-, -, h3, -, -⟩ := hE.twoCell g F₀ hF₀
    set z₀ := ρ.rep g⁻¹ z
    have hz₀ : InCone S.site F₀ z₀ := by
      have := hz.rep ρ g⁻¹
      simpa [Finset.image_image, Function.comp_def] using this
    have ez : ρ.rep g z₀ = z := by
      simp only [z₀, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
    have h := (hεK F₀ hK₀ hF₀ z₀ hz₀).rep ρ g
    rw [map_sub, map_smul, ez, ← siteMean_image ρ F₀ g] at h
    rwa [h3, ← ez, hE.stackHeight_rep hL hF₀ g, ez]
  · obtain ⟨F₀, hK₀, g, hF₀, rfl⟩ := hrep F hF
    rw [(hE.twoCell g F₀ hF₀).1, siteMean_image ρ, (hE.form_rep hL hF₀ g).1]
    exact (hκK F₀ hK₀ hF₀).1
  · obtain ⟨F₀, hK₀, g, hF₀, rfl⟩ := hrep F hF
    have hH' := isTwoCell_image ρ hH g⁻¹
    have hb : L.below (H.image (g⁻¹ • ·)) = L.below F₀ := by
      rw [(hE.twoCell g⁻¹ H hH).1, ← he, (hE.twoCell g F₀ hF₀).1]
      simp [Finset.image_image, Function.comp_def]
    have eH : H = (H.image (g⁻¹ • ·)).image (g • ·) := by
      simp [Finset.image_image, Function.comp_def]
    rw [eH, siteMean_image ρ, (hE.form_rep hL hF₀ g).1]
    refine (hκK F₀ hK₀ hF₀).2 _ (Finset.mem_powerset.2 (hb ▸ (hL.twoCell_spec hH').1)) hH' hb.symm
      fun e => hne ?_
    rw [e, ← eH]

end SpineCalculus.Filling
