/-
Polyhedra that are dual spines of gluings.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpecialHomeomorph
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineSpecial

/-!
# Recognising dual spines

A polyhedron is homeomorphic to the dual spine of a gluing when both map injectively onto one set.
Then it is special and has one vertex for each tetrahedron.

This file contains lemmas.
-/

noncomputable section

open Set Topology SpineModel SpinePointKinds

namespace TetrahedralGluing

variable {τ : Type} [Finite τ] (G : TetrahedralGluing τ) {X Y : Type*} [TopologicalSpace X]

/-- **Recognition of dual spines.** -/
theorem nonempty_homeomorph_spineSet [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {ι : X → Y}
    (hι : Continuous ι) (hinj : Function.Injective ι) {κ : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Y}
    (hκ : Continuous κ) (hglue : ∀ p q, G.Glued p q → κ p = κ q)
    (hsep : ∀ p q, κ p = κ q → Quot.mk G.Glued p = Quot.mk G.Glued q)
    (himg : range ι = κ '' {p | IsSpinePoint p.2}) : Nonempty (X ≃ₜ G.spineSet) := by
  have := G.compactSpace_spineSet
  let k : G.spineSet → Y := fun x => Quot.lift κ hglue x
  have hk : Continuous k := (continuous_quot_lift hglue hκ).comp continuous_subtype_val
  have hk' : Function.Injective k := by
    rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩ h
    exact Subtype.ext (hsep p q h)
  have hr : range ι = range k := by
    rw [himg]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, p, hp, rfl⟩, rfl⟩
    · rintro ⟨⟨_, p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  exact ⟨(hι.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans
    (hk.isClosedEmbedding hk').isEmbedding.toHomeomorph.symm)⟩

/-- A space homeomorphic to the dual spine is special, with one vertex in each tetrahedron. -/
theorem isSpecialPolyhedron_of_homeomorph [Nonempty τ] (e : X ≃ₜ G.spineSet) :
    IsSpecialPolyhedron X ∧ (spineVertices X).ncard = Nat.card τ := by
  refine ⟨SpinePointKinds.isSpecialPolyhedron_of_homeomorph e G.isSpecialPolyhedron_spineSet, ?_⟩
  have := G.t2Space_space
  have := e.symm.t2Space
  have hV : e '' spineVertices X = range G.spineCentre := by
    rw [← G.spineVertices_spineSet]
    ext x
    rw [← e.apply_symm_apply x, e.injective.mem_set_image]
    exact (kind_openEmbedding_iff e.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone _).symm
  rw [← ncard_image_of_injective _ e.injective, hV, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective]
  intro s t h
  exact congrArg Sigma.fst (eq_of_mk_eq_of_interior (fun c => (cornerWeights_pos (by simp) c).ne')
    (G.mk_eq_of_spineMk_eq h))

end TetrahedralGluing

end
