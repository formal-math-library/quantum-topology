import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn

/-!
# Exchanging the middle two of four cobordisms side by side

Four decorated cobordisms side by side, with the middle two exchanged, are the same cobordism
between the exchanged surfaces.

## Main result

* `Canon.DecoratedCobordism.isDiffeomorphic_relabel_sumFour`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R₁ R₂ R₃ R₄ S₁ S₂ S₃ S₄ : DecoratedSurface r}
  (M₁ : DecoratedCobordism R₁ S₁) (M₂ : DecoratedCobordism R₂ S₂)
  (M₃ : DecoratedCobordism R₃ S₃) (M₄ : DecoratedCobordism R₄ S₄)

private lemma map_three {X Y Z W Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace Y'] {A : Type} [AddCommGroup A]
    {s : Set X} {t : Set Y} {u : Set Z} {w : Set W} {t' : Set Y'} (a : C(X, Y)) (ha : MapsTo a s t)
    (b : C(Y, Z)) (hb : MapsTo b t u) (f : C(Z, W)) (hf : MapsTo f u w) (a' : C(X, Y'))
    (ha' : MapsTo a' s t') (b' : C(Y', W)) (hb' : MapsTo b' t' w)
    (e : ∀ x, f (b (a x)) = b' (a' x)) (c : RelativeCohomologyOne W A w) :
    RelativeCohomologyOne.map a ha (RelativeCohomologyOne.map b hb
        (RelativeCohomologyOne.map f hf c)) =
      RelativeCohomologyOne.map a' ha' (RelativeCohomologyOne.map b' hb' c) :=
  ((congrArg _ (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
    (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
      ((RelativeCohomologyOne.map_congr (g := b'.comp a') (ContinuousMap.ext e) _ _ _).trans
        (RelativeCohomologyOne.map_map a' ha' b' hb' c).symm)

/-- The four-fold disjoint sums with the middle parts exchanged are diffeomorphic. -/
theorem isDiffeomorphic_relabel_sumFour :
    (((M₁.disjointSum M₂).disjointSum (M₃.disjointSum M₄)).relabel
        (Relabelling.sumFour S₁ S₃ S₂ S₄)).IsDiffeomorphic
      (((M₁.disjointSum M₃).disjointSum (M₂.disjointSum M₄)).relabelIn
        (Relabelling.sumFour R₁ R₃ R₂ R₄)) := by
  let U := (M₁.disjointSum M₂).disjointSum (M₃.disjointSum M₄)
  let V := (M₁.disjointSum M₃).disjointSum (M₂.disjointSum M₄)
  let φ : U.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ V.Carrier :=
    diffeomorphSumFour (collarModel 2) M₁.Carrier M₂.Carrier M₃.Carrier M₄.Carrier ∞
  have hφ : MDifferentiable (collarModel 2) (collarModel 2) φ := φ.mdifferentiable (by simp)
  have hl : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) X]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y],
      MDifferentiable (collarModel 2) (collarModel 2) (Sum.inl : X → X ⊕ Y) ∧
        MDifferentiable (collarModel 2) (collarModel 2) (Sum.inr : Y → X ⊕ Y) :=
    fun {_ _} _ _ _ _ ↦ ⟨ContMDiff.inl.mdifferentiable one_ne_zero,
      ContMDiff.inr.mdifferentiable one_ne_zero⟩
  have hcar : EmbeddedRibbonGraph.IsCarriedBy φ U.graph V.graph := by
    refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq φ.contMDiff φ.injective
      (fun x ↦ (φ.mfderivToContinuousLinearEquiv (by simp) x).injective) ?_ ?_
    · show ((M₁.graph.disjointSum M₂.graph).disjointSum
          (M₃.graph.disjointSum M₄.graph)).strandsAlong (collarModel 2) φ univ =
        ((M₁.graph.disjointSum M₃.graph).disjointSum
          (M₂.graph.disjointSum M₄.graph)).strandsAlong (collarModel 2) id univ
      have e := fun {A B C : Type} [TopologicalSpace A]
          [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
          [IsManifold (collarModel 2) ∞ A] [TopologicalSpace B]
          [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) B]
          [IsManifold (collarModel 2) ∞ B] [TopologicalSpace C]
          [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) C] ↦
        fun (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) (collarModel 2) A)
          (T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) (collarModel 2) B) (g : A ⊕ B → C) hg ↦
        T.strandsAlong_disjointSum_sumElim T' (g := g) hg
      refine ((e _ _ φ hφ).trans (congrArg₂ (· ∪ ·) (e _ _ _ (hφ.comp hl.1))
        (e _ _ _ (hφ.comp hl.2)))).trans ((union_union_union_comm _ _ _ _).trans
          ((e _ _ id mdifferentiable_id).trans (congrArg₂ (· ∪ ·)
            (e _ _ _ (mdifferentiable_id.comp hl.1)) (e _ _ _
              (mdifferentiable_id.comp hl.2)))).symm)
    · show ((M₁.graph.disjointSum M₂.graph).disjointSum
          (M₃.graph.disjointSum M₄.graph)).couponsAlong φ =
        ((M₁.graph.disjointSum M₃.graph).disjointSum (M₂.graph.disjointSum M₄.graph)).couponsAlong
          id
      have e := fun {A B : Type} [TopologicalSpace A]
          [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
          [IsManifold (collarModel 2) ∞ A] [TopologicalSpace B]
          [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) B]
          [IsManifold (collarModel 2) ∞ B] ↦ fun {C : Type}
          (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) (collarModel 2) A)
          (T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) (collarModel 2) B) (g : A ⊕ B → C) ↦
        T.couponsAlong_disjointSum_sumElim T' g
      exact ((e _ _ φ).trans (congrArg₂ (· ∪ ·) (e _ _ _) (e _ _ _))).trans
        ((union_union_union_comm _ _ _ _).trans
          ((e _ _ id).trans (congrArg₂ (· ∪ ·) (e _ _ _) (e _ _ _))).symm)
  have him : ∀ x, φ x ∈ V.graph.image → x ∈ U.graph.image := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := hcar.image_eq.symm.subset hx
    exact φ.injective e ▸ hy
  let f : C(U.Complement, V.Complement) :=
    ⟨fun p ↦ ⟨φ p.1, fun h ↦ p.2 (him _ h)⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' U.basePoints) (Subtype.val ⁻¹' V.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨_, (Relabelling.sumFour R₁ R₃ R₂ R₄).range_basePoint.le ⟨x, hx, rfl⟩,
        (show _ = φ p.1 by rw [← e]; rcases x with (x | x) | (x | x) <;> rfl)⟩
    · exact Or.inr ⟨_, (Relabelling.sumFour S₁ S₃ S₂ S₄).range_basePoint.le ⟨y, hy, rfl⟩,
        (show _ = φ p.1 by rw [← e]; rcases y with (y | y) | (y | y) <;> rfl)⟩
  have hω : RelativeCohomologyOne.map f hf V.omega = U.omega := by
    refine eq_sumClass _ _ _ ?_ ?_
    · refine eq_sumClass M₁ M₂ _ ?_ ?_
      · refine Eq.trans ?_ ((congrArg _ ((M₁.disjointSum M₃).map_complementInl_sumClass
          (M₂.disjointSum M₄))).trans (M₁.map_complementInl_sumClass M₃))
        exact map_three _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _
      · refine Eq.trans ?_ ((congrArg _ ((M₁.disjointSum M₃).map_complementInr_sumClass
          (M₂.disjointSum M₄))).trans (M₂.map_complementInl_sumClass M₄))
        exact map_three _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _
    · refine eq_sumClass M₃ M₄ _ ?_ ?_
      · refine Eq.trans ?_ ((congrArg _ ((M₁.disjointSum M₃).map_complementInl_sumClass
          (M₂.disjointSum M₄))).trans (M₁.map_complementInr_sumClass M₃))
        exact map_three _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _
      · refine Eq.trans ?_ ((congrArg _ ((M₁.disjointSum M₃).map_complementInr_sumClass
          (M₂.disjointSum M₄))).trans (M₂.map_complementInr_sumClass M₄))
        exact map_three _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _
  refine ⟨?_, φ, isOrientationPreserving_diffeomorphSumFour (collarModel 2) _ _ _ _, ?_, ?_, hcar,
    f, fun p hp ↦ (precomp_basePoints V.bordism _).superset
      (hf ((postcomp_basePoints U.bordism _).subset hp)), fun _ ↦ rfl,
    RelativeCohomologyOne.map_map_id hω _ _ _⟩
  · show M₁.weight + M₂.weight + (M₃.weight + M₄.weight) =
      M₁.weight + M₃.weight + (M₂.weight + M₄.weight)
    ring
  · rintro ((x | x) | (x | x)) <;> rfl
  · rintro ((y | y) | (y | y)) <;> rfl

end Canon.DecoratedCobordism

end
