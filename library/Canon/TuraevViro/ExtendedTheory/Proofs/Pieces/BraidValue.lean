/-
The braiding of the circle read on the pieces of the pair of pants.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved

/-!
# The value of the exchange of legs on pieces

In a standard model the braiding of the circle is a half twist `T` from the pair of pants onto the
pair of pants with exchanged legs, which is the same surface.  So a piece of the first, and every
triangulation of it, moves by the identity to one of the second.  When a vector moved there is the
value of `T` on another vector, the two vectors are related alike on every other surface.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_relabel_symm_map`: **the step on pieces.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Function Set BordismB DefectTQFT TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViro (bendTwo rangeValue)
open BordismB.ClosedOrientedManifold (OrientedDiffeo)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable {W : BordismB (circle.sum circle) circle} {A : MarkedCurve (circle.sum circle)}
  {B : MarkedCurve circle}

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

set_option maxHeartbeats 400000 in
-- the spaces of pieces are unfolded to those of their surfaces
open Classical in
/-- **The half twist on pieces.**  Let `Q` be the piece `P` moved by the identity onto the pair of
pants with exchanged legs, and let a surface `U` be renumbered likewise to `U''`.  If a vector `w`
moves to the value of an isomorphism `T` on `x`, then on `U` it is the image of `x` under the
value of `T` into `U''`, read back. -/
theorem exists_relabel_symm_map (P : Piece A B W) (Q : Piece A B (W.readIn legSwap))
    (T : CollarDiffeo W (W.readIn legSwap))
    {τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    {ea : A.Letter ≃ A.Letter}
    (RQ : IsRelabelling P.surface.closure Q.surface.closure τ ((Equiv.refl _).sumCongr ea))
    (hQfaces : ∀ s, s.image τ ∈ Q.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hQpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' = P.surface.triangulation.toHomeomorph y)
    (hdisc : ∀ i, ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr i)),
      (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1))
    {U : SurfaceTriangulation false W.bendIn (B.sum A.reverse).point}
    (hU : U.IsChordFree) (hPU : P.surface.AgreeOnCircles U)
    {U'' : SurfaceTriangulation false (W.readIn legSwap).bendIn (B.sum A.reverse).point}
    {τ' : Fin U.triangulation.numVertices ≃ Fin U''.triangulation.numVertices}
    (hrel : IsRelabelling U.closure U''.closure τ' ((Equiv.refl _).sumCongr ea))
    (hfaces : ∀ s, s.image τ' ∈ U''.triangulation.faces ↔ s ∈ U.triangulation.faces)
    (hpt : ∀ (y : U.triangulation.complex.stdRealization)
      (y' : U''.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin U''.triangulation.numVertices → ℝ) (τ' u) =
        (y : Fin U.triangulation.numVertices → ℝ) u) →
      U''.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y)
    (hQU : Q.surface.AgreeOnCircles U'') (hD₀ : D.1 ≠ 0) (Y : B.Letter → Center C)
    (X : A.Letter → Center C) {E : TwoBordism W.bendIn W.bendIn}
    (hE : Class.mk E = Class.id W.bendIn) (K₁ : CobordismTriangulation E P.surface U) :
    ∃ (Wc : TwoBordism W.bendIn (W.readIn legSwap).bendIn) (K : CobordismTriangulation Wc U U''),
      Class.mk Wc = Class.ofDiffeo (bendInDiffeo T) ∧
      ∀ (x : P.space k ⟨r.1, r.2.1⟩ Y X) (w : P.space k ⟨r.1, r.2.1⟩ Y (X ∘ ea)),
        moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ (Y := Y) (X := X) rfl rfl w =
          P.value k r D Q Y X (Class.ofDiffeo T) x →
        (hrel.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩).symm
            (K.relative.map k (Sum.elim Y X) r D (rangeValue k r D K₁ (Sum.elim Y X) x).1) =
          (rangeValue k r D K₁ _ (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩
            (colours_sumCongr (eb := Equiv.refl _) (Y := Y) (X := X) rfl rfl) w)).1 := by
  let id' : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (W.readIn legSwap).carrier := Diffeomorph.refl _ _ _
  have hover : BordismB.IsOver (S := W) (T := W.readIn legSwap) legSwap.1
      (OrientedDiffeo.refl circle).1 id' :=
    ⟨Manifold.Orientation.Preserves.id _, 1, one_pos, fun q _ => by
      show W.inCollar q = W.inCollar (q.1, legSwap.1 (legSwap.1 q.2))
      rcases q with ⟨t, y | y⟩ <;> rfl, fun q _ => rfl⟩
  -- the identity class from the moved piece into the renumbered surface
  obtain ⟨E', K₂, hE', hmove⟩ := exists_movedTriangulation k r D
    (overEnds legSwap (OrientedDiffeo.refl circle))
    (bendOver legSwap (OrientedDiffeo.refl circle) id' hover)
    (bendOver legSwap (OrientedDiffeo.refl circle) id' hover) RQ hrel hQfaces hfaces hQpt hpt
    hdisc hQU Q.isChordFree_surface.haveNoCommonChord K₁
  have hE'' : Class.mk E' = Class.id (W.readIn legSwap).bendIn := by
    refine hE'.trans (Eq.trans ?_ (Class.vcomp_ofDiffeo_symm'
      (bendOver legSwap (OrientedDiffeo.refl circle) id' hover)))
    rw [hE, Class.relabelOut_id, Class.id_vcomp]
  obtain ⟨V, hV⟩ := (Class.ofDiffeo T).exists_rep
  obtain ⟨K⟩ := nonempty_cobordismTriangulation (bendTwo V)
    ((hPU.symm.trans (P.agreeOnCircles_surface Q)).trans hQU) hU.haveNoCommonChord
  refine ⟨bendTwo V, K, mk_bendTwo_eq_ofDiffeo hV, fun x w hw => ?_⟩
  have key := P.rangeValue_value k r D hD₀ Q hE K₁ hE'' K₂ K Y X x
  rw [hV, ← hw] at key
  have key' := (hmove (Sum.elim Y X) (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩
    (colours_sumCongr (eb := Equiv.refl _) (Y := Y) (X := X) rfl rfl) w)).symm.trans key
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  refine (congrArg Subtype.val key').trans ?_
  refine (LinearMap.congr_fun (projector_comp_map k K.relative (Sum.elim Y X) r D hD₀) _).trans ?_
  exact congrArg (K.relative.map k (Sum.elim Y X) r D) ((mem_range_projector_iff k _ _
    (categoryDim_ne_zero k D.2 hD₀) _ _).1 (rangeValue k r D K₁ (Sum.elim Y X) x).2)

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
