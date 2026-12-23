import Canon.Other.Proofs.Lemmas.Manifold.Chart.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ProdAssocOrientation
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.Circle

/-!
# Products with the circle

The product `S¹ × X` of the circle with a closed oriented `d`-manifold is a closed oriented
`(d + 1)`-manifold, and the product `S¹ × W` with a bordism from `X` to `Y` is a bordism from
`S¹ × X` to `S¹ × Y`. Charts of a product are read in Euclidean space through `consEquiv`.

## Main definitions

* `Canon.ClosedOrientedManifold.timesCircle X`, with `timesCircleDiffeomorph X`;
* `Canon.Bordism.timesCircle W`, with `Bordism.timesCircleDiffeomorph W`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The first coordinate and the remaining `d` as one point of `ℝ^(d + 1)`. -/
def consEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ({ toFun := fun p => WithLp.toLp 2 (Fin.cons (p.1 0) p.2.ofLp : Fin (d + 1) → ℝ)
     invFun := fun y => (WithLp.toLp 2 fun _ => y 0, WithLp.toLp 2 fun i => y i.succ)
     map_add' := fun p q => by
       ext i
       refine Fin.cases ?_ (fun j => ?_) i <;> simp
     map_smul' := fun c p => by
       ext i
       refine Fin.cases ?_ (fun j => ?_) i <;> simp
     left_inv := fun p => by
       refine Prod.ext ?_ ?_
       · ext i
         simp [Subsingleton.elim i 0]
       · ext i
         simp
     right_inv := fun y => by
       ext i
       refine Fin.cases ?_ (fun j => ?_) i <;> simp } :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearEquiv

/-- The model space of a product with the circle, as Euclidean space. -/
def consModel (d : ℕ) : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d)) ≃ₜ
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (consEquiv d).toHomeomorph

theorem consModel_spec (d : ℕ) :
    ∀ x, (𝓡 (d + 1)) (consModel d x) = consEquiv d (((𝓡 1).prod (𝓡 d)) x) :=
  fun _ => rfl

/-- The same for collared manifolds, the half-line last. -/
def consCollarEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin 1))).symm.trans
      ((consEquiv d).prodCongr (ContinuousLinearEquiv.refl ℝ _))

/-- The model space of the product of the circle with a collared manifold, as a collar model. -/
def consCollarModel (d : ℕ) : ModelProd (EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) ≃ₜ
    ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1) :=
  (Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d))
    (EuclideanHalfSpace 1)).symm.trans ((consModel d).prodCongr (Homeomorph.refl _))

theorem consCollarModel_spec (d : ℕ) :
    ∀ x, collarModel (d + 1) (consCollarModel d x) =
      consCollarEquiv d (((𝓡 1).prod (collarModel d)) x) :=
  fun _ => rfl

namespace ClosedOrientedManifold

variable {d : ℕ}

/-- The underlying space of `S¹ × X`, charted on `ℝ^(d + 1)`. -/
abbrev TimesCircle (X : ClosedOrientedManifold d) : Type :=
  ChartTransport (consModel d) (TQFT.circle.carrier × X.carrier)

instance {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d))) M]
    [IsManifold ((𝓡 1).prod (𝓡 d)) ∞ M] :
    IsManifold (𝓡 (d + 1)) ∞ (ChartTransport (consModel d) M) :=
  ChartTransport.isManifold (I := (𝓡 1).prod (𝓡 d)) (consModel_spec d)

/-- The identification of pairs of points with the points of `S¹ × X`. -/
def timesCircleDiffeomorph (X : ClosedOrientedManifold d) :
    (TQFT.circle.carrier × X.carrier) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 d), 𝓡 (d + 1)⟯ X.TimesCircle :=
  ChartTransport.diffeomorph (consModel_spec d)

/-- The product `S¹ × X` of the circle with a closed oriented manifold: the product manifold with
the product orientation, the circle first.

-/
@[reducible]
def timesCircle (X : ClosedOrientedManifold d) : ClosedOrientedManifold (d + 1) where
  carrier := X.TimesCircle
  orientation := (TQFT.circle.orientation.prod X.orientation).comap X.timesCircleDiffeomorph.symm
    (X.timesCircleDiffeomorph.symm.contMDiff.of_le (by simp))
    fun z => bijective_differential (X.timesCircleDiffeomorph.symm.isLocalDiffeomorph z) (by simp)

theorem isOrientationPreserving_timesCircleDiffeomorph (X : ClosedOrientedManifold d) :
    IsOrientationPreserving (TQFT.circle.orientation.prod X.orientation) X.timesCircle.orientation
      X.timesCircleDiffeomorph :=
  IsOrientationPreserving.symm_diffeomorph (φ := X.timesCircleDiffeomorph.symm)
    ((TQFT.circle.orientation.prod X.orientation).isOrientationPreserving_comap _
      (X.timesCircleDiffeomorph.symm.contMDiff.of_le (by simp)) _)

end ClosedOrientedManifold

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The underlying space of `S¹ × W`, charted on `ℝ^(d + 1) × [0, ∞)`. -/
abbrev TimesCircle (W : Bordism X Y) : Type :=
  ChartTransport (consCollarModel d) (TQFT.circle.carrier × W.carrier)

instance {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))) M]
    [IsManifold ((𝓡 1).prod (collarModel d)) ∞ M] :
    IsManifold (collarModel (d + 1)) ∞ (ChartTransport (consCollarModel d) M) :=
  ChartTransport.isManifold (I := (𝓡 1).prod (collarModel d)) (consCollarModel_spec d)

/-- The identification of pairs of points with the points of `S¹ × W`. -/
def timesCircleDiffeomorph (W : Bordism X Y) :
    (TQFT.circle.carrier × W.carrier) ≃ₘ^∞⟮(𝓡 1).prod (collarModel d), collarModel (d + 1)⟯
      W.TimesCircle :=
  ChartTransport.diffeomorph (consCollarModel_spec d)

/-- The orientation of `S¹ × W`, the circle first. -/
def timesCircleOrientation (W : Bordism X Y) :
    ManifoldOrientation (collarModel (d + 1)) W.TimesCircle :=
  (TQFT.circle.orientation.prod W.orientation).comap W.timesCircleDiffeomorph.symm
    (W.timesCircleDiffeomorph.symm.contMDiff.of_le (by simp))
    fun z => bijective_differential (W.timesCircleDiffeomorph.symm.isLocalDiffeomorph z) (by simp)

theorem isOrientationPreserving_timesCircleDiffeomorph (W : Bordism X Y) :
    IsOrientationPreserving (TQFT.circle.orientation.prod W.orientation) W.timesCircleOrientation
      W.timesCircleDiffeomorph :=
  IsOrientationPreserving.symm_diffeomorph (φ := W.timesCircleDiffeomorph.symm)
    (ManifoldOrientation.isOrientationPreserving_comap _ _ _ _)

/-- A collar of `Z` in `W` gives one of `S¹ × Z` in `S¹ × W`. -/
def timesCircleCollar (W : Bordism X Y) (Z : ClosedOrientedManifold d)
    (c : Z.Collar → W.carrier) (p : Z.timesCircle.Collar) : W.TimesCircle :=
  W.timesCircleDiffeomorph
    ((Z.timesCircleDiffeomorph.symm p.1).1, c ((Z.timesCircleDiffeomorph.symm p.1).2, p.2))

variable {W : Bordism X Y} {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier}

theorem timesCircleCollar_eq :
    timesCircleCollar W Z c = W.timesCircleDiffeomorph ∘ Prod.map id c ∘
      prodAssocDiffeomorph (𝓡 1) (𝓡 d) (𝓡∂ 1) TQFT.circle.carrier Z.carrier
          (EuclideanHalfSpace 1) ∞ ∘ Prod.map Z.timesCircleDiffeomorph.symm id :=
  rfl

theorem isLocalDiffeomorph_timesCircleCollar
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) :
    IsLocalDiffeomorph (collarModel (d + 1)) (collarModel (d + 1)) ∞
      (timesCircleCollar W Z c) := fun p =>
  ((((Z.timesCircleDiffeomorph.symm.isLocalDiffeomorph p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      ((prodAssocDiffeomorph (𝓡 1) (𝓡 d) (𝓡∂ 1) TQFT.circle.carrier Z.carrier
        (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _)).comp _ _
    (((Diffeomorph.refl (𝓡 1) _ ∞).isLocalDiffeomorph _).prodMap (hc _))).comp _ _
    (W.timesCircleDiffeomorph.isLocalDiffeomorph _)

theorem isOpenEmbedding_timesCircleCollar (hc : IsOpenEmbedding c) :
    IsOpenEmbedding (timesCircleCollar W Z c) :=
  W.timesCircleDiffeomorph.toHomeomorph.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap hc).comp
      ((prodAssocDiffeomorph (𝓡 1) (𝓡 d) (𝓡∂ 1) TQFT.circle.carrier Z.carrier
        (EuclideanHalfSpace 1) ∞).toHomeomorph.isOpenEmbedding.comp
          (Z.timesCircleDiffeomorph.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)))

theorem isOrientationPreserving_timesCircleCollar
    (o : ManifoldOrientation (collarModel d) W.carrier)
    (hc : IsOrientationPreserving Z.collarOrientation o c)
    (hcd : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    {oT : ManifoldOrientation (collarModel (d + 1)) W.TimesCircle}
    (hT : IsOrientationPreserving (TQFT.circle.orientation.prod o) oT W.timesCircleDiffeomorph) :
    IsOrientationPreserving Z.timesCircle.collarOrientation oT (timesCircleCollar W Z c) := by
  have hr : IsOrientationPreserving Z.timesCircle.orientation
      (TQFT.circle.orientation.prod Z.orientation) Z.timesCircleDiffeomorph.symm :=
    (TQFT.circle.orientation.prod Z.orientation).isOrientationPreserving_comap _
      (Z.timesCircleDiffeomorph.symm.contMDiff.of_le (by simp)) _
  have hd₁ : MDifferentiable (collarModel (d + 1)) (((𝓡 1).prod (𝓡 d)).prod (𝓡∂ 1))
      (Prod.map Z.timesCircleDiffeomorph.symm (id : EuclideanHalfSpace 1 → _)) :=
    (Z.timesCircleDiffeomorph.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id
  have hd₂ : MDifferentiable (((𝓡 1).prod (𝓡 d)).prod (𝓡∂ 1)) ((𝓡 1).prod (collarModel d))
      (Equiv.prodAssoc TQFT.circle.carrier Z.carrier (EuclideanHalfSpace 1)) :=
    (prodAssocDiffeomorph (𝓡 1) (𝓡 d) (𝓡∂ 1) TQFT.circle.carrier Z.carrier
      (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp)
  have hd₃ : MDifferentiable ((𝓡 1).prod (collarModel d)) ((𝓡 1).prod (collarModel d))
      (Prod.map (id : TQFT.circle.carrier → _) c) :=
    mdifferentiable_id.prodMap (hcd.mdifferentiable (by simp))
  have h₁ := hr.prodMap (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
    (Z.timesCircleDiffeomorph.symm.mdifferentiable (by simp)) mdifferentiable_id
  have h₂ := isOrientationPreserving_prodAssoc TQFT.circle.orientation Z.orientation
    (ManifoldOrientation.halfSpace 1)
  have h₃ := (isOrientationPreserving_id TQFT.circle.orientation).prodMap hc
    mdifferentiable_id (hcd.mdifferentiable (by simp))
  have h₂₁ := h₂.comp h₁ hd₂ hd₁
  have h₃₂ := h₃.comp h₂₁ hd₃ (hd₂.comp hd₁)
  rw [timesCircleCollar_eq]
  exact hT.comp h₃₂ (W.timesCircleDiffeomorph.mdifferentiable (by simp))
    (hd₃.comp (hd₂.comp hd₁))

theorem range_timesCircleCollar :
    range (timesCircleCollar W Z c) = W.timesCircleDiffeomorph '' (univ ×ˢ range c) := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨mem_univ _, mem_range_self _⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨-, ⟨y, t⟩, rfl⟩, rfl⟩
    exact ⟨(Z.timesCircleDiffeomorph (z, y), t), by simp [timesCircleCollar]⟩

theorem image_timesCircleCollar_zero :
    timesCircleCollar W Z c '' {p | p.2 = 0} =
      W.timesCircleDiffeomorph '' (univ ×ˢ (c '' {p | p.2 = 0})) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨mem_univ _, ⟨_, hp, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨-, ⟨y, t⟩, ht, rfl⟩, rfl⟩
    exact ⟨(Z.timesCircleDiffeomorph (z, y), t), ht, by simp [timesCircleCollar]⟩

/-- The product `S¹ × W` of the circle with a bordism, from `S¹ × X` to `S¹ × Y`: the product
manifold, oriented with the circle first, with the products of the circle and the two collars as
collars.

-/
def timesCircle (W : Bordism X Y) : Bordism X.timesCircle Y.timesCircle where
  carrier := W.TimesCircle
  orientation := W.timesCircleOrientation
  inCollar := timesCircleCollar W X W.inCollar
  outCollar := timesCircleCollar W Y W.outCollar
  isOpenEmbedding_inCollar := isOpenEmbedding_timesCircleCollar W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := isOpenEmbedding_timesCircleCollar W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_timesCircleCollar W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_timesCircleCollar W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar :=
    isOrientationPreserving_timesCircleCollar W.orientation W.isOrientationPreserving_inCollar
      W.isLocalDiffeomorph_inCollar W.isOrientationPreserving_timesCircleDiffeomorph
  isOrientationReversing_outCollar :=
    isOrientationPreserving_timesCircleCollar (-W.orientation) W.isOrientationReversing_outCollar
      W.isLocalDiffeomorph_outCollar (oT := -W.timesCircleOrientation) (by
        rw [← ManifoldOrientation.neg_prod_right]
        exact isOrientationPreserving_neg_neg_iff.2
            W.isOrientationPreserving_timesCircleDiffeomorph)
  disjoint_collars := by
    rw [range_timesCircleCollar, range_timesCircleCollar]
    exact disjoint_image_of_injective W.timesCircleDiffeomorph.injective
      (Disjoint.set_prod_right W.disjoint_collars _ _)
  boundary_eq := by
    rw [image_timesCircleCollar_zero, image_timesCircleCollar_zero, ← image_union, ← prod_union,
      ← W.boundary_eq]
    have hb : ((𝓡 1).prod (collarModel d)).boundary (TQFT.circle.carrier × W.carrier) =
        univ ×ˢ (collarModel d).boundary W.carrier :=
      ModelWithCorners.boundary_of_boundaryless_left
    rw [← hb]
    ext q
    obtain ⟨p, rfl⟩ := EquivLike.surjective W.timesCircleDiffeomorph q
    refine ((W.timesCircleDiffeomorph.isLocalDiffeomorph p).isBoundaryPoint_iff
      (by simp)).symm.trans
      ⟨fun hp => ⟨p, hp, rfl⟩, ?_⟩
    rintro ⟨r, hr, he⟩
    exact EquivLike.injective W.timesCircleDiffeomorph he ▸ hr

end Bordism

end Canon
