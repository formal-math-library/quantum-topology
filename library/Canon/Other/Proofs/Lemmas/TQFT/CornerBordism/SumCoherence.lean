import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Sum

/-!
# Associativity and symmetry of the disjoint union of bordisms with corners

A bordism with corners can be moved along diffeomorphisms of its source or target object. Up to
this and to the diffeomorphisms between the bottoms and between the tops, disjoint union of
bordisms with corners is associative and symmetric.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Bordism.Iso

variable {d : ℕ} {X Y X' Y' X'' Y'' : ClosedOrientedManifold d}

/-- The associativity diffeomorphism of disjoint unions of bordisms. -/
def sumAssoc (f : Bordism X Y) (g : Bordism X' Y') (h : Bordism X'' Y'')
    (hα : IsOrientationPreserving ((X.disjointUnion X').disjointUnion X'').orientation
      (X.disjointUnion (X'.disjointUnion X'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ X'.carrier X''.carrier))
    (hα' : IsOrientationPreserving ((Y.disjointUnion Y').disjointUnion Y'').orientation
      (Y.disjointUnion (Y'.disjointUnion Y'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) Y.carrier ∞ Y'.carrier Y''.carrier)) :
    Iso (((f.sum g).sum h).postcomp _ hα') ((f.sum (g.sum h)).precomp _ hα) where
  toDiffeomorph := Diffeomorph.sumAssoc (collarModel d) f.carrier ∞ g.carrier h.carrier
  isOrientationPreserving := isOrientationPreserving_sumAssoc _ _ _ (by simp)
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨(a | a) | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a | a, t⟩ <;> rfl)

/-- The symmetry diffeomorphism of disjoint unions of bordisms. -/
def sumComm (f : Bordism X Y) (g : Bordism X' Y')
    (hβ : IsOrientationPreserving (X.disjointUnion X').orientation
      (X'.disjointUnion X).orientation (Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X'.carrier))
    (hβ' : IsOrientationPreserving (Y.disjointUnion Y').orientation
      (Y'.disjointUnion Y).orientation (Diffeomorph.sumComm (𝓡 d) Y.carrier ∞ Y'.carrier)) :
    Iso ((f.sum g).postcomp _ hβ') ((g.sum f).precomp _ hβ) where
  toDiffeomorph := Diffeomorph.sumComm (collarModel d) f.carrier ∞ g.carrier
  isOrientationPreserving := isOrientationPreserving_sumComm _ _
  inCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)
  outCollar_eq _ := Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)

/-- The unit diffeomorphism of the disjoint union with an empty bordism on the right. -/
def sumEmpty {U V : ClosedOrientedManifold d} [IsEmpty U.carrier] [IsEmpty V.carrier]
    (f : Bordism X Y) (e : Bordism U V) [IsEmpty e.carrier]
    (hr : IsOrientationPreserving (X.disjointUnion U).orientation X.orientation
      (Diffeomorph.sumEmpty (𝓡 d) X.carrier (M' := U.carrier) ∞))
    (hr' : IsOrientationPreserving (Y.disjointUnion V).orientation Y.orientation
      (Diffeomorph.sumEmpty (𝓡 d) Y.carrier (M' := V.carrier) ∞)) :
    Iso ((f.sum e).postcomp _ hr') (f.precomp _ hr) where
  toDiffeomorph := Diffeomorph.sumEmpty (collarModel d) f.carrier (M' := e.carrier) ∞
  isOrientationPreserving := isOrientationPreserving_sumEmpty _ _ (by simp)
  inCollar_eq _ := Eventually.of_forall (by
    rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a)
  outCollar_eq _ := Eventually.of_forall fun _ ↦ rfl

end Canon.Bordism.Iso

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y X' Y' X'' Y'' : ClosedOrientedManifold d} {W W' : Bordism X Y}
  {V V' : Bordism X' Y'} {T T' : Bordism X'' Y''}

/-- A bordism with corners with its source object moved along a diffeomorphism. -/
def precompSource {X₀ : ClosedOrientedManifold d} (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (M : CornerBordism W W') :
    CornerBordism (W.precomp φ hφ) (W'.precomp φ hφ) where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar
  topCollar := M.topCollar
  inSide := M.inSide ∘ Prod.map (Prod.map φ id) id
  outSide := M.outSide
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide.comp
    ((φ.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id)
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide.comp
    ((φ.isLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph).prodMap
      (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph)
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar
  isOrientationReversing_topCollar := M.isOrientationReversing_topCollar
  isOrientationReversing_inSide := IsOrientationPreserving.comp M.isOrientationReversing_inSide
    ((hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp))
      mdifferentiable_id).prodMap (isOrientationPreserving_id _)
        ((φ.mdifferentiable (by simp)).prodMap mdifferentiable_id) mdifferentiable_id)
    (M.isLocalDiffeomorph_inSide.mdifferentiable (by simp))
    (((φ.mdifferentiable (by simp)).prodMap mdifferentiable_id).prodMap mdifferentiable_id)
  isOrientationPreserving_outSide := M.isOrientationPreserving_outSide
  disjoint_faces := M.disjoint_faces
  disjoint_sides := M.disjoint_sides.mono_left (range_comp_subset_range _ _)
  boundary_eq := M.boundary_eq.trans
    (by rw [← image_zero_comp_prodMap (φ.toEquiv.prodCongr (Equiv.refl _)) M.inSide]; rfl)
  botCollar_inCollar x :=
    (((φ.continuous.prodMap continuous_id).prodMap continuous_id).tendsto'
      ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) ((φ x, 0), 0) rfl).eventually
      (M.botCollar_inCollar (φ x))
  botCollar_outCollar := M.botCollar_outCollar
  topCollar_inCollar x :=
    (((φ.continuous.prodMap continuous_id).prodMap continuous_id).tendsto'
      ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) ((φ x, 0), 0) rfl).eventually
      (M.topCollar_inCollar (φ x))
  topCollar_outCollar := M.topCollar_outCollar

/-- A bordism with corners with its target object moved along a diffeomorphism. -/
def postcompTarget {Y₁ : ClosedOrientedManifold d} (M : CornerBordism W W')
    (φ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hφ : IsOrientationPreserving Y.orientation Y₁.orientation φ) :
    CornerBordism (W.postcomp φ hφ) (W'.postcomp φ hφ) where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar
  topCollar := M.topCollar
  inSide := M.inSide
  outSide := M.outSide ∘ Prod.map (Prod.map φ.symm id) id
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide.comp
    ((φ.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id)
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide.comp
    ((φ.symm.isLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph).prodMap
      (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph)
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar
  isOrientationReversing_topCollar := M.isOrientationReversing_topCollar
  isOrientationReversing_inSide := M.isOrientationReversing_inSide
  isOrientationPreserving_outSide := M.isOrientationPreserving_outSide.comp
    ((hφ.symm_diffeomorph.prodMap (isOrientationPreserving_id _)
      (φ.symm.mdifferentiable (by simp)) mdifferentiable_id).prodMap (isOrientationPreserving_id _)
        ((φ.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id) mdifferentiable_id)
    (M.isLocalDiffeomorph_outSide.mdifferentiable (by simp))
    (((φ.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id).prodMap mdifferentiable_id)
  disjoint_faces := M.disjoint_faces
  disjoint_sides := M.disjoint_sides.mono_right (range_comp_subset_range _ _)
  boundary_eq := M.boundary_eq.trans
    (by rw [← image_zero_comp_prodMap (φ.symm.toEquiv.prodCongr (Equiv.refl _)) M.outSide]; rfl)
  botCollar_inCollar := M.botCollar_inCollar
  botCollar_outCollar y :=
    (((φ.symm.continuous.prodMap continuous_id).prodMap continuous_id).tendsto'
      ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) ((φ.symm y, 0), 0)
      rfl).eventually (M.botCollar_outCollar (φ.symm y))
  topCollar_inCollar := M.topCollar_inCollar
  topCollar_outCollar y :=
    (((φ.symm.continuous.prodMap continuous_id).prodMap continuous_id).tendsto'
      ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) ((φ.symm y, 0), 0)
      rfl).eventually (M.topCollar_outCollar (φ.symm y))

/-- Disjoint union is associative, along the associativity diffeomorphisms of objects, bottoms
and tops. -/
theorem isEquivalentVia_sum_assoc (M : CornerBordism W W') (N : CornerBordism V V')
    (P : CornerBordism T T')
    (hα : IsOrientationPreserving ((X.disjointUnion X').disjointUnion X'').orientation
      (X.disjointUnion (X'.disjointUnion X'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) X.carrier ∞ X'.carrier X''.carrier))
    (hα' : IsOrientationPreserving ((Y.disjointUnion Y').disjointUnion Y'').orientation
      (Y.disjointUnion (Y'.disjointUnion Y'')).orientation
      (Diffeomorph.sumAssoc (𝓡 d) Y.carrier ∞ Y'.carrier Y''.carrier)) :
    IsEquivalentVia (((M.sum N).sum P).postcompTarget _ hα')
      ((((M.sum (N.sum P)).precompSource _ hα).precomp
        (Bordism.Iso.sumAssoc W V T hα hα')).postcomp
          (Bordism.Iso.sumAssoc W' V' T' hα hα').symm)
      (Diffeomorph.sumAssoc (cornerModel d) M.carrier ∞ N.carrier
          P.carrier).continuous.connectedComponentsMap := by
  refine ⟨Diffeomorph.sumAssoc (cornerModel d) M.carrier ∞ N.carrier P.carrier,
    isOrientationPreserving_sumAssoc _ _ _ (by simp), fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ ?_, fun _ ↦ rfl⟩
  all_goals refine Eventually.of_forall ?_
  · rintro ⟨(a | a) | a, t⟩ <;> rfl
  · rintro ⟨(a | a) | a, t⟩ <;> rfl
  · rintro ⟨⟨(a | a) | a, u⟩, t⟩ <;> rfl
  · rintro ⟨⟨a | a | a, u⟩, t⟩ <;> rfl

/-- Disjoint union is symmetric, along the symmetry diffeomorphisms of objects, bottoms and
tops. -/
theorem isEquivalentVia_sum_comm (M : CornerBordism W W') (N : CornerBordism V V')
    (hβ : IsOrientationPreserving (X.disjointUnion X').orientation
      (X'.disjointUnion X).orientation (Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X'.carrier))
    (hβ' : IsOrientationPreserving (Y.disjointUnion Y').orientation
      (Y'.disjointUnion Y).orientation (Diffeomorph.sumComm (𝓡 d) Y.carrier ∞ Y'.carrier)) :
    IsEquivalentVia ((M.sum N).postcompTarget _ hβ')
      ((((N.sum M).precompSource _ hβ).precomp
        (Bordism.Iso.sumComm W V hβ hβ')).postcomp
          (Bordism.Iso.sumComm W' V' hβ hβ').symm)
      (Diffeomorph.sumComm (cornerModel d) M.carrier ∞
          N.carrier).continuous.connectedComponentsMap := by
  refine ⟨Diffeomorph.sumComm (cornerModel d) M.carrier ∞ N.carrier,
    isOrientationPreserving_sumComm _ _, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
        fun _ ↦ rfl⟩
  all_goals refine Eventually.of_forall ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨⟨a | a, u⟩, t⟩ <;> rfl
  · rintro ⟨⟨a | a, u⟩, t⟩ <;> rfl

end Canon.CornerBordism
