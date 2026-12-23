import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.UniversalTensor

/-!
# Products of vectors of the universal construction

Putting bordisms side by side is bilinear on vectors, and the product it gives is injective on the
tensor product: pairs of tests separate it. Once side by side bordisms span, it is an isomorphism.

## Main definitions

* `Canon.bhmvSpace.tensorEquiv`: the isomorphism of a disjoint union with the tensor product.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon.bhmvSpace

/-- Two copies of the empty surface go to one by a diffeomorphism that preserves orientations. -/
theorem isOrientationPreserving_emptyDouble_symm : IsOrientationPreserving
    (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.orientation
    ExtendedSurface.empty.surface.orientation LinkedBordism.emptyDouble.symm :=
  fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier)
    (LinkedBordism.emptyDouble.symm z)

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S S' : ExtendedSurface}

variable (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')


variable (S S') in
include hθ in
/-- Putting bordisms side by side is bilinear on vectors. -/
theorem exists_joinMap : ∃ f : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S' →ₗ[ℂ]
    bhmvSpace θ (S.disjointUnion S'), ∀ x y, f (vector θ x) (vector θ y) =
      vector θ (x.join y) := by
  choose J hJ using @LinkedBordism.exists_join_eq_comp
  let c := LinkedBordism.cylinder (S := S'.disjointUnion S) (T := S.disjointUnion S')
    (Diffeomorph.sumComm (𝓡 2) S'.surface.carrier ∞ S.surface.carrier)
    (isOrientationPreserving_sumComm _ _ (n := ∞))
  let g : LinkedBordism ExtendedSurface.empty S →
      bhmvSpace θ S' →ₗ[ℂ] bhmvSpace θ (S.disjointUnion S') :=
    fun x => map hθ ((J x).comp c)
  have hg : ∀ x y, g x (vector θ y) = map hθ (J y) (vector θ x) := fun x y => by
    rw [map_vector, map_vector]
    exact (vector_congr hθ
      ((y.comp_assoc (J x) c).symm.trans
          ((((hJ x y).symm).comp (.refl c)).trans (y.join_comp_sumComm x)))).trans
      (vector_congr hθ (hJ y x))
  let G := Finsupp.linearCombination ℂ g
  have hG : ∀ (z : LinkedBordism ExtendedSurface.empty S →₀ ℂ) y,
      G z (vector θ y) = map hθ (J y) (Submodule.Quotient.mk z) := by
    intro z y
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact (map_zero _).symm
    | add z z' h h' =>
      rw [map_add, LinearMap.add_apply, h, h']
      exact (map_add (map hθ (J y)) _ _).symm
    | single x r =>
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply, hg]
      refine (map_smul _ r (vector θ x)).symm.trans (congrArg _ ?_)
      refine (Submodule.Quotient.mk_smul _ r (Finsupp.single x (1 : ℂ))).symm.trans ?_
      rw [Finsupp.smul_single', mul_one]
  refine ⟨Submodule.liftQ _ G fun z hz => hom_ext fun y => ?_, fun x y => ?_⟩
  · rw [hG, (Submodule.Quotient.mk_eq_zero _).2 hz]
    exact map_zero _
  · refine (hG (Finsupp.single x 1) y).trans ?_
    exact (map_vector hθ (J y) x).trans (vector_congr hθ (hJ y x).symm)

/-- The product of vectors that putting bordisms side by side gives. -/
def joinMap (S S' : ExtendedSurface) :
    bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S' →ₗ[ℂ] bhmvSpace θ (S.disjointUnion S') :=
  (exists_joinMap S S' hθ).choose

@[simp]
theorem joinMap_vector (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') :
    joinMap hθ S S' (vector θ x) (vector θ y) = vector θ (x.join y) :=
  (exists_joinMap S S' hθ).choose_spec x y

variable (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
    θ (W.comp V) = θ W * θ V)

include hmul in
/-- Pairs of tests separate the tensor product, so its map to the disjoint union is injective. -/
theorem injective_lift_joinMap (S S' : ExtendedSurface) :
    Function.Injective (TensorProduct.lift (joinMap hθ S S')) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  refine universalSpace.tensor_eq_zero fun u v => ?_
  let c := LinkedBordism.cylinder LinkedBordism.emptyDouble.symm
    isOrientationPreserving_emptyDouble_symm
  have key : (evaluate θ ((u.sum v).comp c)).comp
        (TensorProduct.lift (joinMap hθ S S')) =
      (TensorProduct.lid ℂ ℂ).toLinearMap.comp
        (TensorProduct.map (evaluate θ u) (evaluate θ v)) := by
    refine TensorProduct.ext (hom_ext fun x => hom_ext fun y => ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      TensorProduct.lift.tmul, joinMap_vector, evaluate_vector, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul]
    rw [← hmul]
    exact hθ (((x.join y).comp_assoc (u.sum v) c).symm.trans
      (((x.join_comp_sum y u v).comp (.refl c)).trans
        ((x.comp u).comp_eq_join_comp (y.comp v) _ _).symm))
  have h := LinearMap.congr_fun key t
  rw [LinearMap.comp_apply, ht, map_zero] at h
  exact h.symm

variable (hspan : ∀ P Q : ExtendedSurface,
  Submodule.span ℂ (Set.range fun z :
      LinkedBordism ExtendedSurface.empty P × LinkedBordism ExtendedSurface.empty Q =>
    vector θ (z.1.join z.2)) = ⊤)

include hspan in
/-- Side by side bordisms span, so the map from the tensor product is onto. -/
theorem surjective_lift_joinMap (S S' : ExtendedSurface) :
    Function.Surjective (TensorProduct.lift (joinMap hθ S S')) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hspan S S').ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨vector θ x ⊗ₜ vector θ y, by simp⟩

include hmul hspan in
/-- The product of vectors identifies the tensor product with the space of the disjoint union. -/
theorem bijective_lift_joinMap (S S' : ExtendedSurface) :
    Function.Bijective (TensorProduct.lift (joinMap hθ S S')) :=
  ⟨injective_lift_joinMap hθ hmul S S',
    surjective_lift_joinMap hθ hspan S S'⟩

/-- The space of a disjoint union as the tensor product of the spaces of the two parts. -/
def tensorEquiv (S S' : ExtendedSurface) :
    bhmvSpace θ S ⊗[ℂ] bhmvSpace θ S' ≃ₗ[ℂ] bhmvSpace θ (S.disjointUnion S') :=
  LinearEquiv.ofBijective (TensorProduct.lift (joinMap hθ S S'))
    (bijective_lift_joinMap hθ hmul hspan S S')

@[simp]
theorem tensorEquiv_vector (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') :
    tensorEquiv hθ hmul hspan S S' (vector θ x ⊗ₜ vector θ y) =
      vector θ (x.join y) := by
  simp [tensorEquiv]

end Canon.bhmvSpace

end
