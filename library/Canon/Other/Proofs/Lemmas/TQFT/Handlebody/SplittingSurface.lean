import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.RoundedRegion
import Canon.Other.Proofs.Manifold.HeegaardSplitting

/-!
# The surface of a Heegaard splitting

A handlebody of genus `g` is parametrised by the rounded handlebody, whose surface goes to the
boundary. So the common boundary of the handlebodies of a splitting of genus `g` is the standard
surface of genus `g`.

## Main definitions

* `Canon.HandlebodyProfile.IsSideParametrisation`

## Main results

* `Canon.IsHandlebody.exists_isSideParametrisation`
* `Canon.IsHeegaardSplitting.nonempty_homeomorph_surface`
-/

noncomputable section

open Set Topology

namespace Canon

open HandlebodyProfile RegularFunction

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

/-- The map `h` takes the rounded handlebody onto `S`, its surface alone into `T`, and there it is
the homeomorphism `ψ` onto `S ∩ T`. -/
structure HandlebodyProfile.IsSideParametrisation (S T : Set M)
    (h : EuclideanSpace ℝ (Fin 3) → M) (ψ : Surface g ≃ₜ ↥(S ∩ T)) : Prop where
  /-- The map is continuous on the rounded handlebody. -/
  continuousOn : ContinuousOn h (roundedRegion g)
  /-- It is injective there. -/
  injOn : InjOn h (roundedRegion g)
  /-- It takes the rounded handlebody onto `S`. -/
  image_eq : h '' roundedRegion g = S
  /-- Exactly the surface goes into `T`. -/
  mem_iff : ∀ q, 0 ≤ rounded g q → (h q ∈ T ↔ rounded g q = 0)
  /-- On the surface it is `ψ`. -/
  apply_incl : ∀ y, h (incl y) = ψ y

/-- A handlebody whose boundary is its meeting with `T` is parametrised by the rounded one. -/
theorem IsHandlebody.exists_isSideParametrisation {S T : Set M} (hS : IsHandlebody g S)
    (hb : Subtype.val '' manifoldBoundary 3 S = S ∩ T) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → M) (ψ : Surface g ≃ₜ ↥(S ∩ T)),
      IsSideParametrisation S T h ψ := by
  classical
  have : Nonempty S := hS.connectedSpace.toNonempty
  obtain ⟨e⟩ := hS
  obtain ⟨k⟩ := nonempty_homeomorph_standardHandlebody g
  set H := k.trans e.symm
  have hiff : ∀ q : roundedRegion g, (H q : M) ∈ T ↔ rounded g q = 0 := fun q => by
    have e1 : (H q : M) ∈ T ↔ H q ∈ manifoldBoundary 3 S :=
      ⟨fun h => by
        obtain ⟨y, hy, hyq⟩ : (H q : M) ∈ Subtype.val '' manifoldBoundary 3 S :=
          hb.symm ▸ ⟨(H q).2, h⟩
        exact Subtype.ext hyq ▸ hy,
      fun h => (hb ▸ mem_image_of_mem Subtype.val h : (H q : M) ∈ S ∩ T).2⟩
    rw [e1, ← image_manifoldBoundary H, H.injective.mem_set_image,
      ← Subtype.val_injective.mem_set_image,
      image_manifoldBoundary_eq_frontier (by simp) (isClosed_roundedRegion g),
      frontier_roundedRegion]
    exact Iff.rfl
  let j : Surface g → roundedRegion g := fun y => ⟨incl y, (toFun_incl y).ge⟩
  have hj : Continuous j := isEmbedding_incl.continuous.subtype_mk _
  let ψ : Surface g ≃ₜ ↥(S ∩ T) :=
    { toFun := fun y => ⟨H (j y), (H (j y)).2, (hiff _).2 (toFun_incl y)⟩
      invFun := fun m => (⟨(H.symm ⟨m, m.2.1⟩ : EuclideanSpace ℝ (Fin 3)),
        (hiff (H.symm ⟨m, m.2.1⟩)).1 (by rw [H.apply_symm_apply]; exact m.2.2)⟩ : Surface g)
      left_inv := fun y => isEmbedding_incl.injective
        (congrArg Subtype.val (H.symm_apply_apply (j y)) :)
      right_inv := fun m =>
        Subtype.ext (congrArg Subtype.val (H.apply_symm_apply ⟨m, m.2.1⟩) :)
      continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp hj)).subtype_mk _
      continuous_invFun := by
        refine isEmbedding_incl.isInducing.continuous_iff.2 ?_
        show Continuous fun m : ↥(S ∩ T) =>
          ((H.symm ⟨m, m.2.1⟩ : roundedRegion g) : EuclideanSpace ℝ (Fin 3))
        exact continuous_subtype_val.comp (H.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun m => m.2.1)) }
  refine ⟨fun q => if hq : q ∈ roundedRegion g then (H ⟨q, hq⟩ : M) else
      (Classical.arbitrary S : M), ψ,
    ?_, fun p hp q hq he => ?_, ?_, fun q hq => ?_, fun y => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp H.continuous).congr fun q => ?_)
    simp [Set.domRestrict]
  · simp only [dif_pos hp, dif_pos hq] at he
    exact congrArg Subtype.val (H.injective (Subtype.ext he))
  · ext m
    refine ⟨?_, fun hm => ⟨H.symm ⟨m, hm⟩, (H.symm ⟨m, hm⟩).2, by simp⟩⟩
    rintro ⟨q, hq, rfl⟩
    simp only [dif_pos hq, Subtype.coe_prop]
  · simp only [dif_pos (show q ∈ roundedRegion g from hq)]
    exact hiff ⟨q, hq⟩
  · simp only [dif_pos (show incl y ∈ roundedRegion g from (toFun_incl y).ge)]
    rfl

/-- The surface of a splitting of genus `g` is the standard surface of genus `g`. -/
theorem IsHeegaardSplitting.nonempty_homeomorph_surface {U V : Set M}
    (h : IsHeegaardSplitting g U V) : Nonempty (↥(U ∩ V) ≃ₜ Surface g) :=
  let ⟨_, ψ, _⟩ := h.isHandlebody_left.exists_isSideParametrisation h.inter_eq_boundary_left
  ⟨ψ.symm⟩

end Canon

end
