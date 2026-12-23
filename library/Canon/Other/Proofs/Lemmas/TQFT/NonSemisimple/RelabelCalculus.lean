import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionFour

/-!
# The calculus of relabellings of decorated cobordisms

Relabellings of the ends compose, commute and act on disjoint sums part by part, they depend
only on their diffeomorphisms, and the two bracketings of three cobordisms side by side are the
same cobordism between the rebracketed surfaces.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_relabelIn`,
  `Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_refl`,
  `Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_congr`;
* `Canon.DecoratedCobordism.isDiffeomorphic_disjointSum_relabelIn`,
  `Canon.DecoratedCobordism.isDiffeomorphic_disjointSum_relabel`;
* `Canon.DecoratedCobordism.isDiffeomorphic_relabel_sumAssoc`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T U R' S' T' : DecoratedSurface r}

private lemma map_four {X Y Z X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace X'] [TopologicalSpace Y'] {A : Type} [AddCommGroup A]
    {s : Set X} {t : Set Y} {u : Set Z} {s' : Set X'} {t' : Set Y'} (a : C(X, Y))
    (ha : MapsTo a s t) (b : C(Y, Z)) (hb : MapsTo b t u) (f : C(Z, Y')) (hf : MapsTo f u t')
    (a' : C(X, X')) (ha' : MapsTo a' s s') (b' : C(X', Y')) (hb' : MapsTo b' s' t')
    (e : ∀ x, f (b (a x)) = b' (a' x)) (c : RelativeCohomologyOne Y' A t')
    {d : RelativeCohomologyOne X' A s'} (hd : RelativeCohomologyOne.map b' hb' c = d) :
    RelativeCohomologyOne.map a ha (RelativeCohomologyOne.map b hb
        (RelativeCohomologyOne.map f hf c)) = RelativeCohomologyOne.map a' ha' d :=
  (((congrArg _ (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
    (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
      ((RelativeCohomologyOne.map_congr (g := b'.comp a') (ContinuousMap.ext e) _ _ _).trans
        (RelativeCohomologyOne.map_map a' ha' b' hb' c).symm)).trans (congrArg _ hd)

private lemma map_three {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {A : Type} [AddCommGroup A]
    {s : Set X} {t : Set Y} {s' : Set X'} {t' : Set Y'} (a : C(X, Y))
    (ha : MapsTo a s t) (f : C(Y, Y')) (hf : MapsTo f t t')
    (a' : C(X, X')) (ha' : MapsTo a' s s') (b' : C(X', Y')) (hb' : MapsTo b' s' t')
    (e : ∀ x, f (a x) = b' (a' x)) (c : RelativeCohomologyOne Y' A t')
    {d : RelativeCohomologyOne X' A s'} (hd : RelativeCohomologyOne.map b' hb' c = d) :
    RelativeCohomologyOne.map a ha (RelativeCohomologyOne.map f hf c) =
      RelativeCohomologyOne.map a' ha' d :=
  ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_congr (g := b'.comp a') (ContinuousMap.ext e) _ _ _).trans
        (RelativeCohomologyOne.map_map a' ha' b' hb' c).symm)).trans (congrArg _ hd)

/-- Two relabellings of the incoming surface are one. -/
theorem isDiffeomorphic_relabelIn_relabelIn (M : DecoratedCobordism T U) (L : Relabelling S T)
    (L' : Relabelling R S) :
    ((M.relabelIn L).relabelIn L').IsDiffeomorphic (M.relabelIn (L'.trans L)) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (precomp_basePoints M.bordism (L'.trans L)).superset
      ((precomp_basePoints M.bordism L).subset
        ((precomp_basePoints (M.relabelIn L).bordism L').subset hp)), fun _ ↦ rfl, ?_⟩
  exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_map _ _ _ _ _).symm

/-- Relabellings of the incoming surface by one diffeomorphism agree. -/
theorem isDiffeomorphic_relabelIn_congr (M : DecoratedCobordism T U) {L L' : Relabelling S T}
    (h : ∀ x, L.toDiffeomorph x = L'.toDiffeomorph x) :
    (M.relabelIn L).IsDiffeomorphic (M.relabelIn L') := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x ↦ congrArg M.bordism.inFace (h x), fun _ ↦ rfl, M.graph.isCarriedBy_id,
    ContinuousMap.id _,
    fun _ hp ↦ (precomp_basePoints M.bordism L').superset
      ((precomp_basePoints M.bordism L).subset hp), fun _ ↦ rfl, ?_⟩
  exact RelativeCohomologyOne.map_map _ _ _ _ _

/-- The identity relabelling changes nothing. -/
theorem isDiffeomorphic_relabelIn_refl (M : DecoratedCobordism T U) :
    (M.relabelIn (Relabelling.refl T)).IsDiffeomorphic M := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (precomp_basePoints M.bordism _).subset hp, fun _ ↦ rfl, ?_⟩
  exact rfl

/-- Relabellings of the two ends commute. -/
theorem isDiffeomorphic_relabelIn_relabel (M : DecoratedCobordism S T) (L : Relabelling R S)
    (L' : Relabelling T U) :
    ((M.relabelIn L).relabel L').IsDiffeomorphic ((M.relabel L').relabelIn L) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (precomp_basePoints (M.relabel L').bordism L).superset
      ((postcomp_basePoints M.bordism L').superset
        ((precomp_basePoints M.bordism L).subset
          ((postcomp_basePoints (M.relabelIn L).bordism L').subset hp))), fun _ ↦ rfl, ?_⟩
  exact ((congrArg _ (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
    (RelativeCohomologyOne.map_map _ _ _ _ _)).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm

/-- Out of an empty surface a relabelling changes only the empty surface. -/
theorem isDiffeomorphic_relabelIn_changeEmptyIn [IsEmpty R.surface.carrier]
    [IsEmpty S.surface.carrier] (M : DecoratedCobordism S T) (L : Relabelling R S) :
    (M.relabelIn L).IsDiffeomorphic M.changeEmptyIn := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · exact RelativeCohomologyOne.map_map _ _ _ _ _

/-- The disjoint sum of relabelled cobordisms is the sum relabelled part by part, at the incoming
ends. -/
theorem isDiffeomorphic_disjointSum_relabelIn (M : DecoratedCobordism S T) (L : Relabelling R S)
    (N : DecoratedCobordism S' T') (L' : Relabelling R' S') :
    ((M.relabelIn L).disjointSum (N.relabelIn L')).IsDiffeomorphic
      ((M.disjointSum N).relabelIn (L.sum L')) := by
  let V := M.disjointSum N
  let K := (M.relabelIn L).disjointSum (N.relabelIn L')
  have hin : ∀ x, K.bordism.inFace x = (V.relabelIn (L.sum L')).bordism.inFace x := by
    rintro (x | x) <;> rfl
  have hout : ∀ y, K.bordism.outFace y = (V.relabelIn (L.sum L')).bordism.outFace y := by
    rintro (y | y) <;> rfl
  let f : C(K.Complement, (V.relabelIn (L.sum L')).Complement) := ContinuousMap.id V.Complement
  have hf : MapsTo f (Subtype.val ⁻¹' K.basePoints)
      (Subtype.val ⁻¹' (V.relabelIn (L.sum L')).basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    exacts [Or.inl ⟨x, hx, (hin x).symm.trans e⟩, Or.inr ⟨y, hy, (hout y).symm.trans e⟩]
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, hin, hout,
    V.graph.isCarriedBy_id, f, hf, fun _ ↦ rfl, eq_sumClass _ _ _ ?_ ?_⟩
  · exact map_four _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _ (M.map_complementInl_sumClass N)
  · exact map_four _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _ (M.map_complementInr_sumClass N)

/-- The disjoint sum of relabelled cobordisms is the sum relabelled part by part, at the outgoing
ends. -/
theorem isDiffeomorphic_disjointSum_relabel (M : DecoratedCobordism R S) (L : Relabelling S T)
    (N : DecoratedCobordism R' S') (L' : Relabelling S' T') :
    ((M.relabel L).disjointSum (N.relabel L')).IsDiffeomorphic
      ((M.disjointSum N).relabel (L.sum L')) := by
  let V := M.disjointSum N
  let K := (M.relabel L).disjointSum (N.relabel L')
  have hin : ∀ x, K.bordism.inFace x = (V.relabel (L.sum L')).bordism.inFace x := by
    rintro (x | x) <;> rfl
  have hout : ∀ y, K.bordism.outFace y = (V.relabel (L.sum L')).bordism.outFace y := by
    rintro (y | y) <;> rfl
  let f : C(K.Complement, (V.relabel (L.sum L')).Complement) := ContinuousMap.id V.Complement
  have hf : MapsTo f (Subtype.val ⁻¹' K.basePoints)
      (Subtype.val ⁻¹' (V.relabel (L.sum L')).basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    exacts [Or.inl ⟨x, hx, (hin x).symm.trans e⟩, Or.inr ⟨y, hy, (hout y).symm.trans e⟩]
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, hin, hout,
    V.graph.isCarriedBy_id, f, hf, fun _ ↦ rfl, eq_sumClass _ _ _ ?_ ?_⟩
  · exact map_four _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _ (M.map_complementInl_sumClass N)
  · exact map_four _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) _ (M.map_complementInr_sumClass N)

variable {R₁ R₂ R₃ S₁ S₂ S₃ : DecoratedSurface r} (M₁ : DecoratedCobordism R₁ S₁)
  (M₂ : DecoratedCobordism R₂ S₂) (M₃ : DecoratedCobordism R₃ S₃)

/-- The two bracketings of three disjoint sums are diffeomorphic. -/
theorem isDiffeomorphic_relabel_sumAssoc :
    (((M₁.disjointSum M₂).disjointSum M₃).relabel
        (Relabelling.sumAssoc S₁ S₂ S₃)).IsDiffeomorphic
      ((M₁.disjointSum (M₂.disjointSum M₃)).relabelIn (Relabelling.sumAssoc R₁ R₂ R₃)) := by
  let U := (M₁.disjointSum M₂).disjointSum M₃
  let V := M₁.disjointSum (M₂.disjointSum M₃)
  let φ : U.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ V.Carrier :=
    Diffeomorph.sumAssoc (collarModel 2) M₁.Carrier ∞ M₂.Carrier M₃.Carrier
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
    · show ((M₁.graph.disjointSum M₂.graph).disjointSum M₃.graph).strandsAlong (collarModel 2) φ
          univ = (M₁.graph.disjointSum (M₂.graph.disjointSum M₃.graph)).strandsAlong
            (collarModel 2) id univ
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
      refine ((e (M₁.graph.disjointSum M₂.graph) M₃.graph φ hφ).trans
        (congrArg (· ∪ _) (e M₁.graph M₂.graph _ (hφ.comp hl.1)))).trans
        ((union_assoc _ _ _).trans
          ((e M₁.graph (M₂.graph.disjointSum M₃.graph) id mdifferentiable_id).trans
            (congrArg (_ ∪ ·) (e M₂.graph M₃.graph _ (mdifferentiable_id.comp hl.2)))).symm)
    · show ((M₁.graph.disjointSum M₂.graph).disjointSum M₃.graph).couponsAlong φ =
        (M₁.graph.disjointSum (M₂.graph.disjointSum M₃.graph)).couponsAlong id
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
      exact ((e (M₁.graph.disjointSum M₂.graph) M₃.graph φ).trans
        (congrArg (· ∪ _) (e M₁.graph M₂.graph _))).trans ((union_assoc _ _ _).trans
        ((e M₁.graph (M₂.graph.disjointSum M₃.graph) id).trans
          (congrArg (_ ∪ ·) (e M₂.graph M₃.graph _))).symm)
  have him : ∀ x, φ x ∈ V.graph.image → x ∈ U.graph.image := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := hcar.image_eq.symm.subset hx
    exact φ.injective e ▸ hy
  let f : C(U.Complement, V.Complement) :=
    ⟨fun p ↦ ⟨φ p.1, fun h ↦ p.2 (him _ h)⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' U.basePoints) (Subtype.val ⁻¹' V.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨_, (Relabelling.sumAssoc R₁ R₂ R₃).range_basePoint.le ⟨x, hx, rfl⟩,
        (show _ = φ p.1 by rw [← e]; rcases x with (x | x) | x <;> rfl)⟩
    · exact Or.inr ⟨_, (Relabelling.sumAssoc S₁ S₂ S₃).range_basePoint.le ⟨y, hy, rfl⟩,
        (show _ = φ p.1 by rw [← e]; rcases y with (y | y) | y <;> rfl)⟩
  have hω : RelativeCohomologyOne.map f hf V.omega = U.omega := by
    refine eq_sumClass _ _ _ (eq_sumClass M₁ M₂ _ ?_ ?_) ?_
    · exact (map_four _ _ _ _ _ _ (ContinuousMap.id M₁.Complement) (mapsTo_id _)
        (M₁.complementInl (M₂.disjointSum M₃)) (fun _ h ↦ (M₁.inl_mem_sumBase _).2 h)
        (fun _ ↦ rfl) _ (M₁.map_complementInl_sumClass _)).trans
          (RelativeCohomologyOne.map_id _)
    · exact (map_four _ _ _ _ _ _ (M₂.complementInl M₃)
        (fun _ h ↦ (M₂.inl_mem_sumBase M₃).2 h) (M₁.complementInr (M₂.disjointSum M₃))
        (fun _ h ↦ (M₁.inr_mem_sumBase _).2 h)
        (fun _ ↦ rfl) _ (M₁.map_complementInr_sumClass _)).trans
          (M₂.map_complementInl_sumClass M₃)
    · refine Eq.trans ?_ (M₂.map_complementInr_sumClass M₃)
      refine map_three ((M₁.disjointSum M₂).complementInr M₃)
        (fun _ h ↦ ((M₁.disjointSum M₂).inr_mem_sumBase M₃).2 h) f hf (M₂.complementInr M₃)
        (fun _ h ↦ (M₂.inr_mem_sumBase M₃).2 h) (M₁.complementInr (M₂.disjointSum M₃))
        (fun _ h ↦ (M₁.inr_mem_sumBase _).2 h) (fun _ ↦ Subtype.ext rfl) V.omega ?_
      exact M₁.map_complementInr_sumClass (M₂.disjointSum M₃)
  refine ⟨add_assoc _ _ _, φ, isOrientationPreserving_sumAssoc _ _ _ (by simp), ?_, ?_, hcar,
    f, fun p hp ↦ (precomp_basePoints V.bordism _).superset
      (hf ((postcomp_basePoints U.bordism _).subset hp)), fun _ ↦ rfl,
    RelativeCohomologyOne.map_map_id hω _ _ _⟩
  · rintro ((x | x) | x) <;> rfl
  · rintro (y | (y | y)) <;> rfl

end Canon.DecoratedCobordism

end
