import Canon.TangleGeneral.Generation.Proofs.StepLocal.PointPieces
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MarkedLocal

/-!
# Members with one of several properties near each point

Let properties of members of marked tangles be kept by new intervals and have box margins, as at
most one new point or one birth datum.  If near each point of a member the boxes see one of them,
a thin member has small pieces with one of them, so it is trimmable into the last stage over the
families all whose members have one of the properties, and by the thinning motion these families
include locally in all.

## Main results

* `TangleGeneral.Excision.CutModel.isTrimmable_iUnion_memberSub_of_points`.
* `TangleGeneral.Excision.CutModel.exists_nhds_forall_pair_regrid`: boxes near a point see a
  condition on pairs which holds near the diagonal there.
* `TangleGeneral.Continuous.isLocal_iUnion_memberSub_markedCutModel`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {ι : Type*}
  {P : ι → ∀ {K : Fin N → ℕ}, M.Member K → Prop}
  (hP : ∀ a {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
    P a μ → P a (M.regrid lo hi μ))

/-- **Small pieces of several properties.** A thin member near each point of which the boxes have
one of the properties is trimmable into the last stage over them. -/
theorem isTrimmable_iUnion_memberSub_of_points {d : (Fin N → SimplexCategory)ᵒᵖ}
    (v : (M.diagram.obj d) _⦋0⦌)
    (hinj : InjOn Prod.snd ((M.base (v.1 (stdSimplex.vertex 0))).part 0))
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    {a₀ : ι} (hnone : ∀ {K : Fin N → ℕ} (μ : M.Member K), (M.base μ).part 0 = ∅ → P a₀ μ)
    (hnear : ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0, ∃ a, ∃ O ∈ 𝓝 e,
      ∀ {K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
        (M.base (M.regrid lo hi (v.1 (stdSimplex.vertex 0)))).part 0 ⊆ O →
          P a (M.regrid lo hi (v.1 (stdSimplex.vertex 0)))) :
    M.trimming.IsTrimmable (lastStage (Sub.iUnion fun a ↦ M.memberSub (P a) (hP a))) v := by
  refine isTrimmable_lastStage_of_points (isHereditary_iUnion_memberSub hP) hinj hthin
    (fun w c _ h ↦ ⟨a₀, fun s ↦ hnone _ (h s)⟩) fun e he ↦ ?_
  obtain ⟨a, O, hO, hOP⟩ := hnear e he
  have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  refine ⟨O, hO, fun w c hw h ↦ ⟨a, fun s ↦ ?_⟩⟩
  have hs := h s
  rw [hw.eq_regrid s, show c s = stdSimplex.vertex 0 from Subsingleton.elim _ _] at hs ⊢
  exact hOP _ _ hs

/-- **Small boxes at a point.** A condition on pairs read in boxes which holds on the pairs of
points near a point of a member holds on all pairs of each box lying close to it. -/
theorem exists_nhds_forall_pair_regrid
    (Q : ∀ {K : Fin N → ℕ},
      M.Member K → Canon.Bordism.Ambient N → Canon.Bordism.Ambient N → Prop)
    (hregrid : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      ∀ e ∈ timesInside lo hi, ∀ e' ∈ timesInside lo hi,
        Q (M.regrid lo hi μ) e e' ↔ Q μ e e')
    {K : Fin N → ℕ} {μ : M.Member K} {e : Canon.Bordism.Ambient N}
    (h : ∀ᶠ p in 𝓝 (e, e), p.1 ∈ (M.base μ).part 0 → p.2 ∈ (M.base μ).part 0 → Q μ p.1 p.2) :
    ∃ O ∈ 𝓝 e, ∀ {K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
      (M.base (M.regrid lo hi μ)).part 0 ⊆ O →
        ∀ y ∈ (M.base (M.regrid lo hi μ)).part 0, ∀ y' ∈ (M.base (M.regrid lo hi μ)).part 0,
          Q (M.regrid lo hi μ) y y' := by
  obtain ⟨U, hU, U', hU', hsub⟩ := mem_nhds_prod_iff.1 h
  refine ⟨U ∩ U', Filter.inter_mem hU hU', fun lo hi hsub' y hy y' hy' ↦ ?_⟩
  have hyO := hsub' hy
  have hyO' := hsub' hy'
  rw [M.base_regrid] at hy hy'
  exact (hregrid lo hi μ y hy.2 y' hy'.2).2 (hsub (mk_mem_prod hyO.1 hyO'.2) hy.1 hy'.1)

end TangleGeneral.Excision.CutModel

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G : MarkCondition k n V} {ι : Type*}
  {P : ι → ∀ {K : Fin (k + n) → ℕ}, (markedCutModel G π).Member K → Prop}

/-- **Locality of several properties.** The marked families all whose members have one of
properties with box margins seen near every point include locally in all. -/
theorem isLocal_iUnion_memberSub_markedCutModel (hG : G.IsOpenCondition)
    (hP : ∀ a {K K' : Fin (k + n) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
      (μ : (markedCutModel G π).Member K), P a μ → P a ((markedCutModel G π).regrid lo hi μ))
    (hbox : ∀ a, (markedCutModel G π).HasBoxMargin (P a))
    {a₀ : ι} (hnone : ∀ {K : Fin (k + n) → ℕ} (μ : (markedCutModel G π).Member K),
      ((markedCutModel G π).base μ).part 0 = ∅ → P a₀ μ)
    (hnear : ∀ {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
      (v : ((markedCutModel G π).diagram.obj d) _⦋0⦌),
      ∀ e ∈ ((markedCutModel G π).base (v.1 (stdSimplex.vertex 0))).part 0, ∃ a, ∃ O ∈ 𝓝 e,
        ∀ {K' : Fin (k + n) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
          ((markedCutModel G π).base
              ((markedCutModel G π).regrid lo hi (v.1 (stdSimplex.vertex 0)))).part 0 ⊆ O →
            P a ((markedCutModel G π).regrid lo hi (v.1 (stdSimplex.vertex 0)))) :
    IsLocal (Sub.iUnion fun a ↦ (markedCutModel G π).memberSub (P a) (hP a)).ι := by
  have hmargin : (markedCutModel G π).trimming.HasMargin
      (lastStage (Sub.iUnion fun a ↦ (markedCutModel G π).memberSub (P a) (hP a))) :=
    hasMargin_stageTower (hasWindowMargin_smallBase_of_hasBoxMargin
      (Y := Sub.iUnion fun a ↦ (markedCutModel G π).memberSub (P a) (hP a)) P hbox
      (fun h ↦ h) fun a h ↦ ⟨a, h⟩)
  refine isLocal_ι_of_motions (isHereditary_iUnion_memberSub hP) hmargin
    (kanComplex_markedCutModel hG) fun x hx ↦ exists_marked_trimming_motion hG
      (isLocalInParameter_stageTower isLocalInParameter_smallBase _) hmargin (fun v hv ↦ ?_) x hx
  exact isTrimmable_iUnion_memberSub_of_points hP v
    (injOn_snd_markedCutModel v.2 _ 0) hv hnone (hnear v)

end TangleGeneral.Continuous
