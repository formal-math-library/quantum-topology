import Canon.Other.Proofs.Lemmas.Manifold.Glue.Faces
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.ShuffleOrientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Faces

/-!
# Mapping cylinders

An orientation-preserving diffeomorphism of bordisms relative to the boundary has a mapping
cylinder, a bordism with corners.

## Main definitions

* `Canon.Bordism.Iso W W'`: diffeomorphisms relative to the boundary, as data;
* `Canon.CornerBordism.mappingCylinder_o φ`, `Canon.CornerBordism.refl W`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- An orientation-preserving diffeomorphism of bordisms which agrees with both pairs of collars
near the zero sections.

-/
structure Iso (W W' : Bordism X Y) extends W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W'.carrier
    where
  isOrientationPreserving : IsOrientationPreserving W.orientation W'.orientation toDiffeomorph
  inCollar_eq : ∀ x, toDiffeomorph ∘ W.inCollar =ᶠ[𝓝 (x, 0)] W'.inCollar
  outCollar_eq : ∀ y, toDiffeomorph ∘ W.outCollar =ᶠ[𝓝 (y, 0)] W'.outCollar

namespace Iso

variable {W W' W'' : Bordism X Y}

theorem inCollar_symm (φ : Iso W W') (x : X.carrier) :
    φ.toDiffeomorph.symm ∘ W'.inCollar =ᶠ[𝓝 (x, 0)] W.inCollar :=
  (φ.inCollar_eq x).mono fun _ hp ↦ φ.toDiffeomorph.symm_apply_eq.2 hp.symm

theorem outCollar_symm (φ : Iso W W') (y : Y.carrier) :
    φ.toDiffeomorph.symm ∘ W'.outCollar =ᶠ[𝓝 (y, 0)] W.outCollar :=
  (φ.outCollar_eq y).mono fun _ hp ↦ φ.toDiffeomorph.symm_apply_eq.2 hp.symm

/-- The identity of a bordism. -/
def refl (W : Bordism X Y) : Iso W W :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- The inverse. -/
def symm (φ : Iso W W') : Iso W' W :=
  ⟨φ.toDiffeomorph.symm, φ.isOrientationPreserving.symm_diffeomorph, φ.inCollar_symm,
    φ.outCollar_symm⟩

/-- The composite. -/
def trans (φ : Iso W W') (ψ : Iso W' W'') : Iso W W'' where
  toDiffeomorph := φ.toDiffeomorph.trans ψ.toDiffeomorph
  isOrientationPreserving := ψ.isOrientationPreserving.comp φ.isOrientationPreserving
    (ψ.toDiffeomorph.mdifferentiable (by simp)) (φ.toDiffeomorph.mdifferentiable (by simp))
  inCollar_eq x := by
    filter_upwards [φ.inCollar_eq x, ψ.inCollar_eq x] with p hp hp'
    simp_all
  outCollar_eq y := by
    filter_upwards [φ.outCollar_eq y, ψ.outCollar_eq y] with p hp hp'
    simp_all

theorem isEquivalent (φ : Iso W W') : W.IsEquivalent W' :=
  ⟨φ.toDiffeomorph, φ.isOrientationPreserving, φ.inCollar_eq, φ.outCollar_eq⟩

theorem nonempty_iff : Nonempty (Iso W W') ↔ W.IsEquivalent W' :=
  ⟨fun ⟨φ⟩ ↦ φ.isEquivalent, fun ⟨φ, h₁, h₂, h₃⟩ ↦ ⟨⟨φ, h₁, h₂, h₃⟩⟩⟩

end Iso

end Bordism

namespace CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The side of a cylinder over a bordism, obtained from one of its collars. -/
def cylinderSide {Z : ClosedOrientedManifold d} {A : Type} (c : Z.Collar → A) :
    Z.SideCollar → A × Icc (0 : ℝ) 1 :=
  fun p ↦ (c (p.1.1, p.2), p.1.2)

theorem cylinderSide_eq {Z : ClosedOrientedManifold d} {A : Type} (c : Z.Collar → A) :
    cylinderSide c = Prod.map c id ∘ shuffleDiffeomorph (𝓡 d) Z.carrier (Icc (0 : ℝ) 1)
      (EuclideanHalfSpace 1) :=
  rfl

variable {W W' : Bordism X Y}

theorem isOpenEmbedding_cylinderSide {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier}
    (hc : IsOpenEmbedding c) : IsOpenEmbedding (cylinderSide c) :=
  (hc.prodMap IsOpenEmbedding.id).comp (shuffleDiffeomorph (𝓡 d) Z.carrier (Icc (0 : ℝ) 1)
    (EuclideanHalfSpace 1)).toHomeomorph.isOpenEmbedding

theorem isLocalDiffeomorph_cylinderSide {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier}
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (cylinderSide c) :=
  (hc.prodMap (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph).comp
    (shuffleDiffeomorph (𝓡 d) Z.carrier (Icc (0 : ℝ) 1)
      (EuclideanHalfSpace 1)).isLocalDiffeomorph

theorem isOrientationPreserving_cylinderSide {Z : ClosedOrientedManifold d}
    {c : Z.Collar → W.carrier} (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    {oT : ManifoldOrientation (collarModel d) W.carrier}
    (ho : IsOrientationPreserving Z.collarOrientation oT c) :
    IsOrientationPreserving (-Z.sideCollarOrientation) (oT.prod (ManifoldOrientation.Icc 0 1))
      (cylinderSide c) := fun p ↦ by
  have hs := isOrientationReversing_shuffleDiffeomorph Z.orientation
    (ManifoldOrientation.Icc 0 1) (ManifoldOrientation.halfSpace 1) p
  refine preservesOrientationAt_neg_left_iff.2 ?_
  exact PreservesOrientationAt.comp (f := shuffleDiffeomorph (𝓡 d) Z.carrier (Icc (0 : ℝ) 1)
      (EuclideanHalfSpace 1)) (g := Prod.map c id)
    (preservesOrientationAt_neg_neg_iff.2
      (PreservesOrientationAt.prodMap (f := c) (g := id) (p := ManifoldOrientation.Icc 0 1)
        (p' := ManifoldOrientation.Icc 0 1) (ho (p.1.1, p.2)) (preservesOrientationAt_id p.1.2)
        ((hc _).mdifferentiableAt (by simp)) mdifferentiableAt_id))
    hs
    (((hc _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
    ((shuffleDiffeomorph (𝓡 d) Z.carrier (Icc (0 : ℝ) 1)
      (EuclideanHalfSpace 1)).mdifferentiable (by simp) p)

theorem cylinder_boundary_eq (φ : Bordism.Iso W W') :
    (cornerModel d).boundary (W.carrier × Icc (0 : ℝ) 1) =
      (cylinderCollarBot W.carrier '' {p | p.2 = 0} ∪
        (cylinderCollarTop W.carrier ∘ Prod.map φ.toDiffeomorph.symm id) '' {p | p.2 = 0}) ∪
      (cylinderSide W.inCollar '' {p | p.2 = 0} ∪ cylinderSide W.outCollar '' {p | p.2 = 0}) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc, W.boundary_eq]
  refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) (union_subset ?_ ?_))
  · rintro ⟨w, u⟩ (⟨-, rfl | rfl⟩ | ⟨⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩, -⟩)
    · exact Or.inl (Or.inl ⟨(w, 0), rfl, cylinderCollarBot_zero w⟩)
    · exact Or.inl (Or.inr ⟨(φ.toDiffeomorph w, 0), rfl, by
        simp [cylinderCollarTop_zero]; rfl⟩)
    · exact Or.inr (Or.inl ⟨((x, u), 0), rfl, by rw [show t = 0 from ht]; rfl⟩)
    · exact Or.inr (Or.inr ⟨((y, u), 0), rfl, by rw [show t = 0 from ht]; rfl⟩)
  · rintro _ ⟨⟨w, t⟩, ht, rfl⟩
    obtain rfl : t = 0 := ht
    rw [cylinderCollarBot_zero]
    exact Or.inl ⟨mem_univ _, Or.inl rfl⟩
  · rintro _ ⟨⟨w, t⟩, ht, rfl⟩
    obtain rfl : t = 0 := ht
    rw [comp_apply, Prod.map_apply, id, cylinderCollarTop_zero]
    exact Or.inl ⟨mem_univ _, Or.inr rfl⟩
  · rintro _ ⟨⟨⟨x, u⟩, t⟩, ht, rfl⟩
    exact Or.inr ⟨Or.inl ⟨(x, t), ht, rfl⟩, mem_univ _⟩
  · rintro _ ⟨⟨⟨y, u⟩, t⟩, ht, rfl⟩
    exact Or.inr ⟨Or.inr ⟨(y, t), ht, rfl⟩, mem_univ _⟩

/-- The mapping cylinder of a diffeomorphism `φ` of bordisms relative to the boundary: `W × [0, 1]`
with bottom `w ↦ (w, 0)` and top `w' ↦ (φ⁻¹ w', 1)`, and sides from the collars of `W`.
-/
def mappingCylinder_o (φ : Bordism.Iso W W') : CornerBordism W W' where
  carrier := W.carrier × Icc (0 : ℝ) 1
  orientation := W.orientation.prod (ManifoldOrientation.Icc 0 1)
  botCollar := cylinderCollarBot W.carrier
  topCollar := cylinderCollarTop W.carrier ∘ Prod.map φ.toDiffeomorph.symm id
  inSide := cylinderSide W.inCollar
  outSide := cylinderSide W.outCollar
  isOpenEmbedding_botCollar := isOpenEmbedding_cylinderCollarBot
  isOpenEmbedding_topCollar := isOpenEmbedding_cylinderCollarTop.comp
    (φ.toDiffeomorph.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isOpenEmbedding_inSide := isOpenEmbedding_cylinderSide W.isOpenEmbedding_inCollar
  isOpenEmbedding_outSide := isOpenEmbedding_cylinderSide W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_botCollar := isLocalDiffeomorph_cylinderCollarBot
  isLocalDiffeomorph_topCollar := isLocalDiffeomorph_cylinderCollarTop.comp
    (φ.toDiffeomorph.symm.isLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)
  isLocalDiffeomorph_inSide := isLocalDiffeomorph_cylinderSide W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outSide := isLocalDiffeomorph_cylinderSide W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_botCollar :=
    (isOrientationPreserving_id W.orientation).prodMap isOrientationPreserving_intervalCollar
      mdifferentiable_id (contMDiff_intervalCollar.mdifferentiable (by simp))
  isOrientationReversing_topCollar := fun p ↦ by
    have hd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) intervalCollar :=
      contMDiff_intervalCollar.mdifferentiable (by simp)
    have hf : IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
        (-ManifoldOrientation.Icc 0 1) (intervalFlip ∘ intervalCollar) :=
      isOrientationReversing_intervalFlip.comp isOrientationPreserving_intervalCollar
        (intervalFlip.mdifferentiable (by simp)) hd
    show PreservesOrientationAt W'.collarOrientation
      (-(W.orientation.prod (ManifoldOrientation.Icc 0 1))) _ p
    rw [ManifoldOrientation.neg_prod_right]
    exact (φ.isOrientationPreserving.symm_diffeomorph.prodMap hf
      (φ.toDiffeomorph.symm.mdifferentiable (by simp))
      ((intervalFlip.mdifferentiable (by simp)).comp hd)) p
  isOrientationReversing_inSide := fun p ↦
    preservesOrientationAt_neg_left_iff.1
      (isOrientationPreserving_cylinderSide W.isLocalDiffeomorph_inCollar
        W.isOrientationPreserving_inCollar p)
  isOrientationPreserving_outSide := fun p ↦ by
    have h := isOrientationPreserving_cylinderSide (oT := -W.orientation)
      W.isLocalDiffeomorph_outCollar W.isOrientationReversing_outCollar p
    have hneg : (-W.orientation).prod (ManifoldOrientation.Icc 0 1) =
        -W.orientation.prod (ManifoldOrientation.Icc 0 1) := by
      ext1
      funext q
      exact prodOrientation_neg_left _ _
    rw [hneg] at h
    exact preservesOrientationAt_neg_neg_iff.1 h
  disjoint_faces :=
    disjoint_range_cylinderCollar.mono_right (range_comp_subset_range _ _)
  disjoint_sides := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 W.disjoint_collars ⟨_, rfl⟩ ⟨_, congrArg Prod.fst hq⟩
  boundary_eq := cylinder_boundary_eq φ
  botCollar_inCollar _ := Eventually.of_forall fun _ ↦ rfl
  botCollar_outCollar _ := Eventually.of_forall fun _ ↦ rfl
  topCollar_inCollar x :=
    ((continuous_fst.tendsto' ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (x, 0)
      rfl).eventually (φ.inCollar_symm x)).mono fun q hq ↦
        congrArg (fun w ↦ (w, intervalFlip (intervalCollar q.2))) hq
  topCollar_outCollar y :=
    ((continuous_fst.tendsto' ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (y, 0)
      rfl).eventually (φ.outCollar_symm y)).mono fun q hq ↦
        congrArg (fun w ↦ (w, intervalFlip (intervalCollar q.2))) hq

/-- The identity of a bordism among bordisms with corners: its cylinder. -/
def refl (W : Bordism X Y) : CornerBordism W W :=
  mappingCylinder_o (Bordism.Iso.refl W)

end CornerBordism

end Canon
