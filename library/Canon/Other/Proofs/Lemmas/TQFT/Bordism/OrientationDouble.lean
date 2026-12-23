import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationCover.Lift
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.UnorientedBordism

/-!
# The oriented double of an unoriented bordism

The orientation cover of a closed manifold is a closed oriented manifold, and that of a bordism,
with the lifted collars, is an oriented bordism between the covers of the ends.

## Main definitions

* `ClosedManifold.orientationDouble`;
* `UnorientedBordism.orientationDouble`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

variable {d : ℕ}

namespace ClosedManifold

/-- The orientation cover of a closed manifold, as a closed oriented manifold. -/
@[reducible]
def orientationDouble (X : ClosedManifold d) : ClosedOrientedManifold d where
  carrier := OrientationCover (𝓡 d) X.carrier
  orientation := OrientationCover.orientation

/-- The projection of the collar of the double onto the collar. -/
def collarBase (X : ClosedManifold d) : X.orientationDouble.Collar → X.Collar :=
  Prod.map OrientationCover.base id

/-- The exchange of the sheets on the collar of the double. -/
def collarFlip (X : ClosedManifold d) : X.orientationDouble.Collar → X.orientationDouble.Collar :=
  Prod.map OrientationCover.flip id

variable {X : ClosedManifold d}

theorem isLocalDiffeomorph_collarBase :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ X.collarBase := fun p ↦
  (OrientationCover.isLocalDiffeomorph_base p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)

theorem contMDiff_collarFlip :
    ContMDiff (collarModel d) (collarModel d) ∞ X.collarFlip :=
  OrientationCover.contMDiff_flip.prodMap contMDiff_id

theorem isOrientationReversing_collarFlip :
    IsOrientationReversing X.orientationDouble.collarOrientation
      X.orientationDouble.collarOrientation X.collarFlip := by
  have h := IsOrientationPreserving.prodMap
    (OrientationCover.isOrientationReversing_flip (I := 𝓡 d) (M := X.carrier))
    (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
    ((OrientationCover.contMDiff_flip (n := ∞)).mdifferentiable (by simp)) mdifferentiable_id
  have hp : -(X.orientationDouble.orientation.prod (ManifoldOrientation.halfSpace 1)) =
      (-X.orientationDouble.orientation).prod (ManifoldOrientation.halfSpace 1) := by
    ext1
    funext p
    exact (prodOrientation_neg_left _ _).symm
  unfold IsOrientationReversing ClosedOrientedManifold.collarOrientation
  rw [hp]
  exact h

end ClosedManifold

/-! ### Lifts of collars -/

section Collar

variable {X : ClosedManifold d} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M] {c : X.Collar → M}
  (o : ManifoldOrientation (collarModel d) X.orientationDouble.Collar)
  (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)

omit [IsManifold (collarModel d) ∞ M] in
theorem bijective_differential_collar_comp_base (hc : IsLocalDiffeomorph (collarModel d)
    (collarModel d) ∞ c) (p : X.orientationDouble.Collar) :
    Bijective (differential (collarModel d) (collarModel d) (c ∘ X.collarBase) p) :=
  bijective_differential ((ClosedManifold.isLocalDiffeomorph_collarBase p).comp _ _ (hc _))
    (by simp)

/-- A collar read on the doubles. -/
def liftedCollar (p : X.orientationDouble.Collar) : OrientationCover (collarModel d) M :=
  OrientationCover.lift o (c ∘ X.collarBase) (bijective_differential_collar_comp_base hc) p

omit [IsManifold (collarModel d) ∞ M] in
@[simp]
theorem base_liftedCollar (p : X.orientationDouble.Collar) :
    (liftedCollar o hc p).base = c (p.1.base, p.2) := rfl

theorem isLocalDiffeomorph_liftedCollar :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ (liftedCollar o hc) := fun p ↦
  OrientationCover.isLocalDiffeomorphAt_lift (by simp)
    (hc.contMDiff.comp ClosedManifold.isLocalDiffeomorph_collarBase.contMDiff)
    ((ClosedManifold.isLocalDiffeomorph_collarBase p).comp _ _ (hc _))

theorem isOrientationPreserving_liftedCollar :
    IsOrientationPreserving o OrientationCover.orientation (liftedCollar o hc) :=
  OrientationCover.isOrientationPreserving_lift
    ((hc.contMDiff.comp ClosedManifold.isLocalDiffeomorph_collarBase.contMDiff).of_le (by simp))

variable {o}

theorem liftedCollar_flip (ho : IsOrientationReversing o o X.collarFlip)
    (p : X.orientationDouble.Collar) :
    liftedCollar o hc (X.collarFlip p) = OrientationCover.flip (liftedCollar o hc p) := by
  refine Eq.trans ?_ (OrientationCover.lift_neg p)
  exact OrientationCover.lift_comp (o' := -o) (h := X.collarFlip)
    (hb' := bijective_differential_collar_comp_base hc)
    ((hc.contMDiff.comp ClosedManifold.isLocalDiffeomorph_collarBase.contMDiff).of_le (by simp))
    ((ClosedManifold.contMDiff_collarFlip p).mdifferentiableAt (by simp))
    (preservesOrientationAt_neg_left_iff.2 (ho p))

variable (ho : IsOrientationReversing o o X.collarFlip) (hinj : Injective c)

include ho hinj in
theorem injective_liftedCollar : Injective (liftedCollar o hc) := by
  intro p q h
  have hpq : X.collarBase p = X.collarBase q := hinj (congrArg OrientationCover.base h)
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain rfl : p₂ = q₂ := congrArg Prod.snd hpq
  rcases OrientationCover.eq_or_eq_flip (congrArg Prod.fst hpq : p₁.base = q₁.base) with h' | h'
  · rw [h']
  · subst h'
    exact absurd ((liftedCollar_flip hc ho (q₁, p₂)).symm.trans h) (OrientationCover.flip_ne _)

include ho hinj in
theorem isOpenEmbedding_liftedCollar : IsOpenEmbedding (liftedCollar o hc) :=
  (isLocalDiffeomorph_liftedCollar o hc).isOpenEmbedding (injective_liftedCollar hc ho hinj)

include ho in
theorem mem_image_liftedCollar {q : OrientationCover (collarModel d) M}
    (h : q.base ∈ c '' {p | p.2 = 0}) : q ∈ liftedCollar o hc '' {p | p.2 = 0} := by
  obtain ⟨⟨x, t⟩, ht, hx⟩ := h
  obtain ⟨x', rfl⟩ : ∃ x' : X.orientationDouble.carrier, x'.base = x :=
    ⟨⟨x, (Module.finBasis ℝ _).orientation⟩, rfl⟩
  rcases OrientationCover.eq_or_eq_flip (p := q) (q := liftedCollar o hc (x', t)) hx.symm with
    e | e
  · exact ⟨(x', t), ht, e.symm⟩
  · exact ⟨X.collarFlip (x', t), ht, (liftedCollar_flip hc ho (x', t)).trans e.symm⟩

end Collar

namespace UnorientedBordism

variable {X Y : ClosedManifold d}

/-- The orientation cover of a bordism, a bordism between the covers of its ends. -/
def orientationDouble (W : UnorientedBordism X Y) :
    Bordism X.orientationDouble Y.orientationDouble where
  carrier := OrientationCover (collarModel d) W.carrier
  orientation := OrientationCover.orientation
  inCollar := liftedCollar X.orientationDouble.collarOrientation W.isLocalDiffeomorph_inCollar
  outCollar :=
    liftedCollar (-Y.orientationDouble.collarOrientation) W.isLocalDiffeomorph_outCollar
  isOpenEmbedding_inCollar := isOpenEmbedding_liftedCollar _
    ClosedManifold.isOrientationReversing_collarFlip W.isOpenEmbedding_inCollar.injective
  isOpenEmbedding_outCollar := isOpenEmbedding_liftedCollar _
    (isOrientationPreserving_neg_neg_iff.2 ClosedManifold.isOrientationReversing_collarFlip)
    W.isOpenEmbedding_outCollar.injective
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_liftedCollar _ _
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_liftedCollar _ _
  isOrientationPreserving_inCollar := isOrientationPreserving_liftedCollar _ _
  isOrientationReversing_outCollar :=
    isOrientationPreserving_neg_neg_iff.1
      (by simpa using isOrientationPreserving_liftedCollar
            (-Y.orientationDouble.collarOrientation) W.isLocalDiffeomorph_outCollar)
  disjoint_collars := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ ↦
    disjoint_left.1 W.disjoint_collars ⟨X.collarBase p, rfl⟩
      ⟨Y.collarBase q, congrArg OrientationCover.base (hq.trans hp.symm)⟩
  boundary_eq := by
    ext q
    have hq : (collarModel d).IsBoundaryPoint q ↔ (collarModel d).IsBoundaryPoint q.base :=
      (OrientationCover.isLocalDiffeomorph_base (n := ∞) q).isBoundaryPoint_iff (by simp)
    refine ⟨fun h ↦ ?_, fun h ↦ hq.2 ?_⟩
    · have h' : q.base ∈ (collarModel d).boundary W.carrier := hq.1 h
      rw [W.boundary_eq] at h'
      exact h'.imp (mem_image_liftedCollar _ ClosedManifold.isOrientationReversing_collarFlip)
        (mem_image_liftedCollar _
          (isOrientationPreserving_neg_neg_iff.2 ClosedManifold.isOrientationReversing_collarFlip))
    · show q.base ∈ (collarModel d).boundary W.carrier
      rw [W.boundary_eq]
      rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      exacts [Or.inl ⟨X.collarBase p, hp, rfl⟩, Or.inr ⟨Y.collarBase p, hp, rfl⟩]

end UnorientedBordism

end Canon
