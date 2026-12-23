/-
Tests for the solid torus as a bordism.
-/
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Surface.Circle
import Canon.Published3.Bordism.SolidTorus

/-!
# Tests for the solid torus as a bordism

* The product of the circle and the disc with its collar is the solid torus.
* The surface at the end of a solid torus is identified with the whole torus, and the solid torus is
  determined by this identification.
* The second circle of the torus is the meridian: a closed curve of the torus along it is
  null-homotopic in the solid torus, and the first circle is not.
-/

namespace Published3.SolidTorusSanity

open BordismB Function
open scoped Manifold ContDiff

/-- The product of the circle and the disc with its collar is the solid torus. -/
theorem isSolidTorus_solidTorus : IsSolidTorus SolidTorus.solidTorus fun p =>
    ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm (SolidTorus.torusDiffeomorph p).1,
      (SolidTorus.torusDiffeomorph p).2) := by
  refine ⟨inferInstance, Diffeomorph.prodCongr (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm
    (Diffeomorph.refl (𝓡∂ 2) disc.carrier ∞), ?_, fun y => rfl⟩
  exact Manifold.Orientation.Preserves.prodMap (Manifold.ModelChange.preserves_equiv_symm _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.mdifferentiable (by simp))
    ((Diffeomorph.refl (𝓡∂ 2) disc.carrier ∞).mdifferentiable (by simp))

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N} {W W' : TwoBordism S T}
  {e : T.carrier → Circle × Circle}

/-- The surface at the end of a solid torus is identified with the whole torus. -/
theorem bijective_of_isSolidTorus (h : IsSolidTorus W e) : Bijective e := by
  obtain ⟨hS, ψ, -, hy⟩ := h
  have hM : IsEmpty M.carrier := ⟨fun x => hS.false (S.inEnd x)⟩
  have hN : IsEmpty N.carrier := ⟨fun y => hS.false (S.outEnd y)⟩
  have := Function.isEmpty (cylinderDiffeomorph M)
  have := Function.isEmpty (cylinderDiffeomorph N)
  refine ⟨fun y y' he => ?_, fun q => ?_⟩
  · exact (Prod.mk.inj (W.injective_targetCollar (ψ.injective
      ((hy y).trans ((he ▸ rfl : _ = _).trans (hy y').symm))))).2
  · have h1 : (q.1, disc.outEnd q.2) ∈ ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × disc.carrier) := by
      rw [ModelWithCorners.boundary_of_boundaryless_left, disc.boundary_eq]
      exact ⟨trivial, Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩⟩
    rw [← ψ.image_boundary (by simp), W.boundary_eq] at h1
    obtain ⟨w, (⟨p, -, -⟩ | ⟨p, hp, rfl⟩) | (⟨p, -, -⟩ | ⟨p, -, -⟩), hw⟩ := h1
    · exact isEmptyElim p.2
    · have hp1 : p = (Manifold.halfLineMk 0, p.2) := by
        refine Prod.ext ?_ rfl
        rw [← Manifold.halfLineMk_coord p.1]
        exact congrArg _ hp
      rw [hp1, hy] at hw
      obtain ⟨h2, h3⟩ := Prod.mk.inj hw
      exact ⟨p.2, Prod.ext h2 (Prod.mk.inj (disc.injective_outCollar h3)).2⟩
    · exact isEmptyElim p.2
    · exact isEmptyElim p.2

/-- The solid torus is determined by the identification of its boundary with the torus. -/
theorem exists_diffeomorph (h : IsSolidTorus W e) (h' : IsSolidTorus W' e) :
    ∃ φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation φ ∧ ∀ y,
        φ (W.targetCollar (Manifold.halfLineMk 0, y)) =
          W'.targetCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨-, ψ, hψ, hy⟩ := h
  obtain ⟨-, ψ', hψ', hy'⟩ := h'
  refine ⟨ψ.trans ψ'.symm, hψ.diffeomorph_trans hψ'.diffeomorph_symm, fun y => ?_⟩
  change ψ'.symm (ψ _) = _
  rw [hy, ← hy', ψ'.symm_apply_apply]

/-- A closed curve on the boundary torus along the second circle is null-homotopic in the solid
torus. -/
theorem nullhomotopic_of_fst_eq (h : IsSolidTorus W e) {γ : C(Circle, T.carrier)} {z : Circle}
    (hγ : ∀ u, (e (γ u)).1 = z) {δ : C(Circle, W.carrier)}
    (hδ : ∀ u, δ u = W.targetCollar (Manifold.halfLineMk 0, γ u)) : δ.Nullhomotopic := by
  obtain ⟨-, ψ, -, hy⟩ := h
  obtain ⟨ι, hι⟩ := disc_spec
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace disc.carrier := (hι.1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hι.2.1)).contractibleSpace
  let d : C(Circle, disc.carrier) := ⟨fun u => (ψ (δ u)).2, by fun_prop⟩
  let g : C(disc.carrier, W.carrier) := ⟨fun w => ψ.symm (z, w), by fun_prop⟩
  have hg : δ = g.comp ((ContinuousMap.id _).comp d) := by
    ext u
    have h1 : ψ (δ u) = (z, (ψ (δ u)).2) := by rw [hδ, hy, hγ]
    exact ((congrArg ψ.symm h1.symm).trans (ψ.symm_apply_apply _)).symm
  rw [hg]
  exact ((id_nullhomotopic _).comp_left d).comp_right g

/-- A closed curve on the boundary torus along the first circle is not null-homotopic in the solid
torus. -/
theorem not_nullhomotopic_of_fst_eq (h : IsSolidTorus W e) {γ : C(Circle, T.carrier)}
    (hγ : ∀ u, (e (γ u)).1 = u) {δ : C(Circle, W.carrier)}
    (hδ : ∀ u, δ u = W.targetCollar (Manifold.halfLineMk 0, γ u)) : ¬ δ.Nullhomotopic := by
  obtain ⟨-, ψ, -, hy⟩ := h
  intro hn
  let f : C(W.carrier, Circle) := ⟨fun w => (ψ w).1, by fun_prop⟩
  have hf : f.comp δ = ContinuousMap.id Circle := by
    ext u
    exact congrArg _ ((congrArg (fun w => (ψ w).1) (hδ u)).trans
      ((congrArg Prod.fst (hy (γ u))).trans (hγ u)))
  exact Circle.not_nullhomotopic_id (hf ▸ hn.comp_right f)

end Published3.SolidTorusSanity
