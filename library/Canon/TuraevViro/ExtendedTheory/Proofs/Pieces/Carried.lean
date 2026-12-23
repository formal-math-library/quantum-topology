/-
A piece carried along an isomorphism, with its value.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueRelabel

/-!
# Pieces carried along isomorphisms

An isomorphism of bordisms carries a piece to one of its target, and its value between the two is
the relabelling of the states.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_carried`: the carried piece and the value.
-/

universe w v u

open CategoryTheory hiding SimpleClass Injective
open Set Function MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N} (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The carried piece** has its points along the isomorphism, and the value of the isomorphism
into it relabels the states. -/
theorem exists_carried (P : Piece A B f) (q : CollarDiffeo f g) :
    ∃ (P' : Piece A B g)
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices)
      (h : IsRelabelling P.surface.closure P'.surface.closure τ (Equiv.refl _)),
      (∀ s, s.image τ ∈ P'.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      (∀ (y : P.surface.triangulation.complex.stdRealization)
        (y' : P'.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin P'.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
        P'.surface.triangulation.toHomeomorph y' =
          (bendInDiffeo q).toDiffeomorph (P.surface.triangulation.toHomeomorph y)) ∧
      ∀ (Y : B.Letter → Center C) (X : A.Letter → Center C), D.1 ≠ 0 →
        ∀ x : P.space k ⟨r.1, r.2.1⟩ Y X,
          (P.value k r D P' Y X (Class.ofDiffeo q) x).1 =
            h.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩ x.1 := by
  obtain ⟨ε, hε, hi⟩ := q.inCollar
  obtain ⟨δ, hδ, ho⟩ := q.outCollar
  obtain ⟨P', τ, hτ, hfaces, hpt⟩ := P.exists_transport q.toDiffeomorph q.preserves
    (MarkedCurve.Correspondence.refl A) (MarkedCurve.Correspondence.refl B)
    (fun y => hi (Manifold.halfLineMk 0, y) (lt_of_eq_of_lt (max_self 0) hε))
    (fun y => ho (Manifold.halfLineMk 0, y) (lt_of_eq_of_lt (max_self 0) hδ))
  rw [show ((MarkedCurve.Correspondence.refl B).letters.sumCongr
      (MarkedCurve.Correspondence.refl A).letters).symm = Equiv.refl _ from
    Equiv.ext fun c => by rcases c with c | c <;> rfl] at hτ
  exact ⟨P', τ, hτ, hfaces, hpt, fun Y X hD₀ x =>
    coe_value_ofDiffeo_eq_relabel k r D P P' Y X hD₀ q hτ hfaces hpt x⟩

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
