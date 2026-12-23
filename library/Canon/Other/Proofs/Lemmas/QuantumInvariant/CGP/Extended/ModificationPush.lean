import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverRegion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DiffeomorphicAdmissible
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong

/-!
# Modifications carried along diffeomorphisms

A graph carried onto another along a diffeomorphism makes, with the class moved along it, a
diffeomorphic triple; and the image of a modification of a triple is a modification of the image,
diffeomorphic to the given one.

## Main results

* `Canon.ColouredTriple.exists_isDiffeomorphic_of_isCarriedBy`
* `Canon.ColouredTriple.IsModificationWith.exists_map`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

namespace EmbeddedRibbonGraph

/-- Along an injective map a graph is moved to one that covers in the image of a region what it
covers in the region, pushed. -/
theorem strandsAlong_map_image (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) {h : M → N}
    (hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hinj : Injective h)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (U : Set M) :
    (T.map hh hinj himm).strandsAlong (𝓡 3) id (h '' U) =
      pushStrand (𝓡 3) h '' T.strandsAlong (𝓡 3) id U := by
  have huniv : (T.map hh hinj himm).strandsAlong (𝓡 3) id univ =
      pushStrand (𝓡 3) h '' T.strandsAlong (𝓡 3) id univ :=
    (T.strandsAlong_map hh hinj himm fun _ => mdifferentiableAt_id).trans
      (T.strandsAlong_comp mdifferentiable_id (hh.mdifferentiable (by simp)))
  rw [← univ_inter (h '' U), strandsAlong_inter, huniv, ← univ_inter U, strandsAlong_inter,
    univ_inter]
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hU⟩
    exact ⟨p, ⟨hp, hinj.mem_set_image.1 hU⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hU⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, mem_image_of_mem h hU⟩

end EmbeddedRibbonGraph

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A placed point of a strand pushed along a map is placed along the composite. -/
lemma pushStrand_placeStrand {φ : E3 → M} {h : M → N} (q : κ × E3 × E3)
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ q.2.1)
    (hh : MDifferentiableAt (𝓡 3) (𝓡 3) h (φ q.2.1)) :
    EmbeddedRibbonGraph.pushStrand (𝓡 3) h (placeStrand φ q) = placeStrand (h ∘ φ) q := by
  simp only [EmbeddedRibbonGraph.pushStrand, placeStrand, differential_comp hh hφ, image_image]
  exact Prod.ext rfl (Prod.ext rfl (image_congr fun a _ =>
    (differential (𝓡 3) (𝓡 3) h (φ q.2.1)).map_smul a _))

namespace ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {N : ClosedOrientedManifold 3}
  (h : Diffeomorph (𝓡 3) (𝓡 3) X.manifold.carrier N.carrier ∞)
  (ho : IsOrientationPreserving X.manifold.orientation N.orientation h)

include ho in
/-- A graph to which a triple's graph is carried along a diffeomorphism makes, with the class
moved along it, a diffeomorphic triple. -/
theorem exists_isDiffeomorphic_of_isCarriedBy
    {S : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) N.carrier} (hS : S.numEnds = 0) (hc : EmbeddedRibbonGraph.IsCarriedBy h X.graph S) :
    ∃ ω₁, X.IsDiffeomorphic ⟨N, S, hS, ω₁⟩ ∧
      ∀ f : C(↥X.graph.imageᶜ, ↥S.imageᶜ), (∀ p, (f p : N.carrier) = h p) →
        ∀ z, ω₁ (singularHomologyMap 1 f z) = X.omega z := by
  have himg := hc.image_eq
  let g : C(↥S.imageᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun p => ⟨h.symm p, fun hp => p.2 (himg.subset ⟨_, hp, h.apply_symm_apply _⟩)⟩,
      (h.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let f : C(↥X.graph.imageᶜ, ↥S.imageᶜ) :=
    ⟨fun p => ⟨h p, fun hp => p.2 (h.injective.mem_set_image.1 (himg.superset hp))⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hω : ∀ f : C(↥X.graph.imageᶜ, ↥S.imageᶜ), (∀ p, (f p : N.carrier) = h p) → ∀ z,
      (X.omega.comp (singularHomologyMap 1 g)) (singularHomologyMap 1 f z) = X.omega z := by
    intro f hf z
    rw [AddMonoidHom.comp_apply, ← singularHomologyMap_comp,
      show g.comp f = ContinuousMap.id _ from ContinuousMap.ext fun p => Subtype.ext
        ((congrArg h.symm (hf p)).trans (h.symm_apply_apply _)), singularHomologyMap_id]
  exact ⟨_, ⟨h, ho, hc, f, fun _ => rfl, hω f fun _ => rfl⟩, hω⟩

variable {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

include ho in
/-- The image of a modification is a modification of the image, diffeomorphic to the given
one. -/
theorem IsModificationWith.exists_map (m : X.IsModificationWith φ f g G ω') (hG : G.numEnds = 0)
    {ω₁ : singularHomology 1 ↥(X.graph.map h.contMDiff h.injective
        fun x => (h.mfderivToContinuousLinearEquiv (by simp) x).injective).imageᶜ →+
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hω₁ : ∀ k : C(↥X.graph.imageᶜ, ↥(X.graph.map h.contMDiff h.injective
        fun x => (h.mfderivToContinuousLinearEquiv (by simp) x).injective).imageᶜ),
      (∀ p, (k p : N.carrier) = h p) →
        ∀ z, ω₁ (singularHomologyMap 1 k z) = X.omega z) :
    ∃ G₁ hG₁ ω₁',
      IsModificationWith ⟨N, X.graph.map h.contMDiff h.injective
        (fun x => (h.mfderivToContinuousLinearEquiv (by simp) x).injective), X.isClosed, ω₁⟩
        (h ∘ φ) f g G₁ ω₁' ∧
      IsDiffeomorphic ⟨X.manifold, G, hG, ω'⟩ ⟨N, G₁, hG₁, ω₁'⟩ := by
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun x =>
    (h.mfderivToContinuousLinearEquiv (by simp) x).injective
  set G₁ := G.map h.contMDiff h.injective himm
  have hcar : EmbeddedRibbonGraph.IsCarriedBy h G G₁ :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  obtain ⟨ω₁', hd, hω₁'⟩ :=
    exists_isDiffeomorphic_of_isCarriedBy (X := ⟨X.manifold, G, hG, ω'⟩) h ho (S := G₁) hG hcar
  have hφd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x =>
    (m.isModificationBox.isLocalDiffeomorphAt x).mdifferentiableAt (by simp)
  have hbox : (h ∘ φ) '' modificationBox = h '' (φ '' modificationBox) := image_comp h φ _
  have hcompl : ((h ∘ φ) '' modificationBox)ᶜ = h '' (φ '' modificationBox)ᶜ := by
    rw [hbox]
    exact (image_compl_eq h.bijective).symm
  have hplace : ∀ A : Set (UnrolledWeightModule r × E3 × E3),
      EmbeddedRibbonGraph.pushStrand (𝓡 3) h '' (placeStrand φ '' A) =
        placeStrand (h ∘ φ) '' A := fun A => by
    rw [image_image]
    exact image_congr fun q _ =>
      pushStrand_placeStrand q (hφd _) (h.mdifferentiable (by simp) _)
  obtain ⟨j, j', hj, hj', hag⟩ := m.agreesOutside
  obtain ⟨_, hcomp⟩ := id m.isCompatible
  refine ⟨G₁, hG, ω₁', ⟨⟨m.isModificationBox.projective,
    fun x => (m.isModificationBox.isLocalDiffeomorphAt x).comp
      (hg := h.isLocalDiffeomorph (φ x)), h.injective.comp m.isModificationBox.injective,
    ho.comp m.isModificationBox.isOrientationPreserving (h.mdifferentiable (by simp)) hφd,
    fun c => ?_, ?_⟩, m.ne_int, m.comp_eq_id, ?_, ?_, ?_, ⟨hG, hcomp.of_isDiffeomorphic hd⟩,
    ?_⟩, hd⟩
  · show Disjoint ((h ∘ X.graph.coupon c) '' _) _
    rw [hbox, image_comp h]
    exact (disjoint_image_iff h.injective).2 (m.isModificationBox.disjoint_coupon c)
  · show (X.graph.map h.contMDiff h.injective himm).strandsAlong (𝓡 3) id _ = _
    rw [hbox, EmbeddedRibbonGraph.strandsAlong_map_image,
      m.isModificationBox.strandsAlong_eq, hplace]
  · rw [hbox, EmbeddedRibbonGraph.strandsAlong_map_image, m.strandsAlong_box, hplace]
  · show _ = (X.graph.map h.contMDiff h.injective himm).strandsAlong (𝓡 3) id _
    rw [hcompl, EmbeddedRibbonGraph.strandsAlong_map_image,
      EmbeddedRibbonGraph.strandsAlong_map_image, m.strandsAlong_compl]
  · show G₁.couponsAlong id = (X.graph.map h.contMDiff h.injective himm).couponsAlong id ∪ _
    rw [EmbeddedRibbonGraph.couponsAlong_map, EmbeddedRibbonGraph.couponsAlong_map]
    show G.couponsAlong (h ∘ id) = X.graph.couponsAlong (h ∘ id) ∪ _
    rw [EmbeddedRibbonGraph.couponsAlong_comp, EmbeddedRibbonGraph.couponsAlong_comp,
      m.couponsAlong_eq, image_union, image_image]
    rfl
  · let X₁ := X.graph.map h.contMDiff h.injective himm
    let B₁ := (h ∘ φ) '' modificationBox
    let k : C(↥(X₁.image ∪ B₁)ᶜ, ↥(X.graph.image ∪ φ '' modificationBox)ᶜ) :=
      ⟨fun p => ⟨h.symm p, fun hp => p.2 (by
          rcases hp with hp | hp
          · exact .inl ((EmbeddedRibbonGraph.image_map ..).symm.subset
              ⟨_, hp, h.apply_symm_apply _⟩)
          · exact .inr (hbox.symm.subset ⟨_, hp, h.apply_symm_apply _⟩))⟩,
        (h.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let fX : C(↥X.graph.imageᶜ, ↥X₁.imageᶜ) :=
      ⟨fun p => ⟨h p, fun hp => p.2 (h.injective.mem_set_image.1
        ((EmbeddedRibbonGraph.image_map ..).subset hp))⟩,
        (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let fG : C(↥G.imageᶜ, ↥G₁.imageᶜ) :=
      ⟨fun p => ⟨h p, fun hp => p.2 (h.injective.mem_set_image.1
        ((EmbeddedRibbonGraph.image_map ..).subset hp))⟩,
        (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨fX.comp (j.comp k), fG.comp (j'.comp k),
      fun p => (congrArg h (hj (k p))).trans (h.apply_symm_apply _),
      fun p => (congrArg h (hj' (k p))).trans (h.apply_symm_apply _), fun z => ?_⟩
    show ω₁' (singularHomologyMap 1 (fG.comp (j'.comp k)) z) =
      ω₁ (singularHomologyMap 1 (fX.comp (j.comp k)) z)
    rw [singularHomologyMap_comp fG, singularHomologyMap_comp fX]
    refine (hω₁' fG (fun _ => rfl) _).trans (Eq.trans ?_ (hω₁ fX (fun _ => rfl) _).symm)
    rw [singularHomologyMap_comp, singularHomologyMap_comp]
    exact hag _

end ColouredTriple

end Canon

end
