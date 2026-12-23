/-
The values of classes between pieces out of the empty curve compose.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnbentPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# Composition of the values of classes

Pieces out of the empty curve are surfaces with marked points as they stand, so the values of
classes between them are state sums of cobordisms, which compose along vertical composites.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.value_value_of_isVComp`: the composition.
-/

universe w v u

open Function CategoryTheory MonoidalCategory TensorCat BordismB TuraevViro
open ShortProofs.TuraevViro (rangeValue)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- **The values of classes compose** between pieces out of the empty curve. -/
theorem value_value_of_isVComp {N : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve (BordismB.ClosedOrientedManifold.empty 1)} {B : MarkedCurve N}
    {S S' S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    (P : Piece A B S) (Q : Piece A B S') (R : Piece A B S'') (Y : B.Letter → Center C)
    (X : A.Letter → Center C) {c : Class S S'} {d : Class S' S''} {e : Class S S''}
    (h : Class.IsVComp c d e) (v : P.space k ⟨r.1, r.2.1⟩ Y X) :
    Q.value k r D R Y X d (P.value k r D Q Y X c v) = P.value k r D R Y X e v := by
  classical
  have : Fintype B.Letter := Fintype.ofFinite _
  obtain ⟨W, rfl⟩ := c.exists_rep
  obtain ⟨W', rfl⟩ := d.exists_rep
  obtain ⟨W'', rfl⟩ := e.exists_rep
  have hp : ∀ j, B.point (Equiv.refl B.Letter j) = B.point j := fun _ => rfl
  have hX : ∀ j, Y (Equiv.refl B.Letter j) = Y j := fun _ => rfl
  obtain ⟨K⟩ := nonempty_cobordismTriangulation W (P.agreeOnCircles_unbent _ hp Q)
    (P.isChordFree_unbent _ hp).haveNoCommonChord
  obtain ⟨K'⟩ := nonempty_cobordismTriangulation W' (Q.agreeOnCircles_unbent _ hp R)
    (Q.isChordFree_unbent _ hp).haveNoCommonChord
  obtain ⟨K''⟩ := nonempty_cobordismTriangulation W'' (P.agreeOnCircles_unbent _ hp R)
    (P.isChordFree_unbent _ hp).haveNoCommonChord
  obtain ⟨x, rfl⟩ := (P.unbentEquiv _ hp k r hX (X₀ := X)).surjective v
  rw [← unbentEquiv_rangeValue _ hp k r hX D hD₀ P Q K,
    ← unbentEquiv_rangeValue _ hp k r hX D hD₀ Q R K',
    ← unbentEquiv_rangeValue _ hp k r hX D hD₀ P R K'']
  exact congrArg _ (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K K' K''
    (projector_comp_map k K'.relative _ r D hD₀) h) x)

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
