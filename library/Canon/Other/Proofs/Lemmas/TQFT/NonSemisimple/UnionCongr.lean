import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedMap
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionShift

/-!
# Disjoint unions are unique up to diffeomorphism

Every disjoint union of two decorated cobordisms is diffeomorphic to the disjoint sum, as two
graphs that cover the same are carried onto one another; and
diffeomorphisms of the parts make one of the sums.

## Main results

* `Canon.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_disjointSum`;
* `Canon.DecoratedCobordism.IsDiffeomorphic.disjointSum`;
* `Canon.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon I M'}
  {U : EmbeddedRibbonGraph κ Coupon I N} {U' : EmbeddedRibbonGraph κ Coupon I N'}

omit [FiniteDimensional ℝ E] in
/-- Two maps carrying two graphs carry the graphs side by side. -/
theorem IsCarriedBy.disjointSum {f : M → N} {g : M' → N'} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (h : IsCarriedBy f T U) (h' : IsCarriedBy g T' U') :
    IsCarriedBy (Sum.map f g) (T.disjointSum T') (U.disjointSum U') := by
  have hfg : MDifferentiable I I (Sum.map f g) := (hf.sumMap hg).mdifferentiable (by simp)
  refine IsCarriedBy.union ?_ ?_ _ _
  · exact IsCarriedBy.map_source ContMDiff.inl Sum.inl_injective injective_mfderiv_inl
      (fun x _ ↦ hfg _) (h.comp_map ContMDiff.inl Sum.inl_injective injective_mfderiv_inl
        fun x _ ↦ hf.mdifferentiable (by simp) x)
  · exact IsCarriedBy.map_source ContMDiff.inr Sum.inr_injective injective_mfderiv_inr
      (fun x _ ↦ hfg _) (h'.comp_map ContMDiff.inr Sum.inr_injective injective_mfderiv_inr
        fun x _ ↦ hg.mdifferentiable (by simp) x)

end EmbeddedRibbonGraph

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T S' T' : DecoratedSurface r}

variable {M M₁ : DecoratedCobordism S T} {N N₁ : DecoratedCobordism S' T'}
  {K K₁ : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T')}

/-- A disjoint union is diffeomorphic to the disjoint sum. -/
theorem IsDisjointUnion.isDiffeomorphic_disjointSum (h : IsDisjointUnion M N K) :
    K.IsDiffeomorphic (M.disjointSum N) := by
  obtain ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ := h
  have himg' : φ '' K.graph.image = (M.disjointSum N).graph.image :=
    himg.trans (M.graph.image_disjointSum N.graph).symm
  refine IsDiffeomorphic.symm ?_
  let φ' : K.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (M.disjointSum N).Carrier := φ
  let g : C((M.disjointSum N).Complement, K.Complement) :=
    ⟨fun q ↦ ⟨φ.symm q.1, fun hq ↦ q.2 (himg'.subset ⟨_, hq, φ.apply_symm_apply q.1⟩)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hin' : ∀ x, φ.symm ((M.disjointSum N).bordism.inFace x) = K.bordism.inFace x := fun x ↦
    φ.injective ((φ.apply_symm_apply _).trans (hin x).symm)
  have hout' : ∀ y, φ.symm ((M.disjointSum N).bordism.outFace y) = K.bordism.outFace y := fun y ↦
    φ.injective ((φ.apply_symm_apply _).trans (hout y).symm)
  have hg : MapsTo g (Subtype.val ⁻¹' (M.disjointSum N).basePoints)
      (Subtype.val ⁻¹' K.basePoints) := by
    rintro q (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, ((congrArg φ.symm e.symm).trans (hin' x)).symm⟩
    · exact Or.inr ⟨y, hy, ((congrArg φ.symm e.symm).trans (hout' y)).symm⟩
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy φ' K.graph (M.disjointSum N).graph := by
    exact EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq φ'.contMDiff φ'.injective
      (fun x ↦ (φ'.mfderivToContinuousLinearEquiv (by simp) x).injective)
      (hst.trans (M.graph.strandsAlong_disjointSum N.graph).symm)
      (hcp.trans (M.graph.couponsAlong_disjointSum N.graph).symm)
  refine ⟨hw.symm, φ.symm, hφ.symm_diffeomorph, hin', hout', hcarried.symm, g, hg,
    fun _ ↦ rfl, ?_⟩
  refine RelativeCohomologyOne.eq_of_restrict_parts (M.complementInl N)
    (fun _ h ↦ (M.inl_mem_sumBase N).2 h) (M.complementInr N)
    (fun _ h ↦ (M.inr_mem_sumBase N).2 h) (M.complementSplit N) (M.mapsTo_complementSplit N)
    (fun z ↦ Subtype.ext ?_) ?_ ?_
  · refine Eq.trans ?_ (M.map_complementSplit N z)
    rcases M.complementSplit N z with a | a <;> rfl
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInl_sumClass N).symm
    refine Eq.trans ?_ hjω
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      (φ.symm_apply_eq.2 (hjv p).symm)) _ _ _
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInr_sumClass N).symm
    refine Eq.trans ?_ hkω
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      (φ.symm_apply_eq.2 (hkv p).symm)) _ _ _

/-- Diffeomorphisms of the parts give one of the disjoint sums. -/
theorem IsDiffeomorphic.disjointSum (h : M.IsDiffeomorphic M₁) (h' : N.IsDiffeomorphic N₁) :
    (M.disjointSum N).IsDiffeomorphic (M₁.disjointSum N₁) := by
  obtain ⟨hw, φ, hφ, hin, hout, hG, f, hf, hfφ, hfω⟩ := h
  obtain ⟨hw', ψ, hψ, hin', hout', hG', g, hg, hgψ, hgω⟩ := h'
  let Φ : (M.disjointSum N).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M₁.disjointSum N₁).Carrier := φ.sumCongr ψ
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy Φ (M.disjointSum N).graph
      (M₁.disjointSum N₁).graph :=
    hG.disjointSum φ.contMDiff ψ.contMDiff hG'
  let F : C((M.disjointSum N).Complement, (M₁.disjointSum N₁).Complement) :=
    ⟨fun q ↦ ⟨Φ q.1, fun hq ↦ by
        obtain ⟨x, hx, e⟩ := hcarried.image_eq.superset hq
        exact q.2 (Φ.injective e ▸ hx)⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hFin : ∀ x, Φ ((M.disjointSum N).bordism.inFace x) =
      (M₁.disjointSum N₁).bordism.inFace x := by
    rintro (x | x)
    exacts [congrArg Sum.inl (hin x), congrArg Sum.inr (hin' x)]
  have hFout : ∀ y, Φ ((M.disjointSum N).bordism.outFace y) =
      (M₁.disjointSum N₁).bordism.outFace y := by
    rintro (y | y)
    exacts [congrArg Sum.inl (hout y), congrArg Sum.inr (hout' y)]
  have hF : MapsTo F (Subtype.val ⁻¹' (M.disjointSum N).basePoints)
      (Subtype.val ⁻¹' (M₁.disjointSum N₁).basePoints) := by
    rintro q (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, ((congrArg Φ e.symm).trans (hFin x)).symm⟩
    · exact Or.inr ⟨y, hy, ((congrArg Φ e.symm).trans (hFout y)).symm⟩
  refine ⟨congrArg₂ (· + ·) hw hw', Φ, hφ.sumMap hψ (φ.mdifferentiable (by simp))
    (ψ.mdifferentiable (by simp)), hFin, hFout, hcarried, F, hF, fun _ ↦ rfl, ?_⟩
  refine RelativeCohomologyOne.eq_of_restrict_parts (M.complementInl N)
    (fun _ h ↦ (M.inl_mem_sumBase N).2 h) (M.complementInr N)
    (fun _ h ↦ (M.inr_mem_sumBase N).2 h) (M.complementSplit N) (M.mapsTo_complementSplit N)
    (fun z ↦ Subtype.ext ?_) ?_ ?_
  · refine Eq.trans ?_ (M.map_complementSplit N z)
    rcases M.complementSplit N z with a | a <;> rfl
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInl_sumClass N).symm
    rw [← hfω, ← M₁.map_complementInl_sumClass N₁]
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      (congrArg Sum.inl (hfφ p).symm)) _ _ _
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInr_sumClass N).symm
    rw [← hgω, ← M₁.map_complementInr_sumClass N₁]
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      (congrArg Sum.inr (hgψ p).symm)) _ _ _

/-- Disjoint unions of diffeomorphic cobordisms are diffeomorphic. -/
theorem IsDisjointUnion.isDiffeomorphic (h : IsDisjointUnion M N K)
    (h₁ : IsDisjointUnion M₁ N₁ K₁) (hM : M.IsDiffeomorphic M₁) (hN : N.IsDiffeomorphic N₁) :
    K.IsDiffeomorphic K₁ :=
  (h.isDiffeomorphic_disjointSum.trans (hM.disjointSum hN)).trans
    h₁.isDiffeomorphic_disjointSum.symm

end DecoratedCobordism

end Canon

end
