/-
The unit of the empty word.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.EmptyPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitVectors

/-!
# The unit of the empty word

The piece of the cylinder of the empty word has no vertices, and the product of two states of such
pieces is the state.  So the nonzero idempotent at the empty word is the state.

## Main results

* `UnitVectors.IsUnit.coe_vec_unit`: **the unit of the empty word is the state.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open TuraevViro.Excision (spaceCast exists_union_tprod cellWord)
open ShortProofs.TuraevViro (IsDisjointUnion IsPart)
open TwoBordism (Class)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

namespace UnitVectors

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {r' : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {hD₀ : D.1 ≠ 0}

/-- The empty word has no circles. -/
instance isEmpty_circles_unit : IsEmpty (BordismPresentation.Surfaces.circles
    (.unit : FreeMonoidalCategory PUnit.{1})).carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

/-- The cylinder of the empty word has no points. -/
instance isEmpty_cylinder_unit :
    IsEmpty (BordismB.cylinder (BordismPresentation.Surfaces.circles
      (.unit : FreeMonoidalCategory PUnit.{1}))).carrier :=
  ⟨fun p => isEmptyElim (cylinderDiffeomorph _ p).2⟩

/-- The empty curve has no letters. -/
instance isEmpty_markedEmpty : IsEmpty (wordCurve A₀ .unit).Letter :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The empty word has no letters. -/
instance isEmpty_letter_unit :
    IsEmpty ((wordCurve A₀ .unit).sum (wordCurve A₀ .unit).reverse).Letter :=
  ⟨fun a => a.elim PEmpty.elim PEmpty.elim⟩

omit [IsAlgClosed k] in
/-- An idempotent multiple of an idempotent is that idempotent. -/
theorem eq_of_idempotent_smul {V : Type*} [AddCommGroup V] [Module k V] (b : V →ₗ[k] V →ₗ[k] V)
    {x e : V} {c : k} (hx : x = c • e) (he : b e e = e) (hxx : b x x = x) (hx0 : x ≠ 0) :
    x = e := by
  subst hx
  have hc : c ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
  rw [map_smul, map_smul, LinearMap.smul_apply, he, smul_smul] at hxx
  rw [(mul_eq_left₀ hc).1 (smul_left_injective k (fun h => hx0 (by rw [h, smul_zero])) hxx),
    one_smul]

set_option maxRecDepth 4096 in
-- the pieces of the seam are compared with that of the gluing
set_option maxHeartbeats 800000 in
-- the gluings are compared as they stand
include hD₀ in
/-- The product of two states on a piece of the empty word is the state. -/
theorem selfGlue_emptyState {P : Piece (wordCurve A₀ .unit) (wordCurve A₀ .unit)
      (BordismB.cylinder (BordismPresentation.Surfaces.circles
        (.unit : FreeMonoidalCategory PUnit.{1})))}
    [IsEmpty (Fin P.surface.triangulation.numVertices)]
    (X : WordColour κ.Colour (.unit : FreeMonoidalCategory PUnit.{1}))
    (e : colourSpace r' κ P X X) (he : e.1 = emptyState k P.surface.closure
      (Sum.elim (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X))) :
    P.selfGlue D hD₀ X e e = e := by
  have : IsEmpty (BordismB.glue (BordismB.glue (BordismB.cylinder
      (BordismPresentation.Surfaces.circles (.unit : FreeMonoidalCategory PUnit.{1})))
      (BordismB.cylinder (BordismPresentation.Surfaces.circles .unit)))
      (BordismB.cylinder (BordismPresentation.Surfaces.circles .unit))).carrier :=
    ⟨fun x => by
      rcases glue_cases _ _ x with ⟨y, -⟩ | ⟨y, -⟩
      · rcases glue_cases _ _ y with ⟨z, -⟩ | ⟨z, -⟩ <;> exact isEmptyElim z
      · exact isEmptyElim y⟩
  have : IsEmpty (Fin (Piece.seamPiece P P).surface.triangulation.numVertices) :=
    @Piece.isEmpty_vertices _ _ this (Piece.seamPiece P P).surface.triangulation
  have hglue : (Piece.seamGlue P P X X X e e).1 =
      emptyState k (Piece.seamPiece P P).surface.closure
      (Sum.elim (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)) := by
    delta Piece.seamGlue Piece.seamGlued
    exact Piece.IsPrismPiece.coe_glue_emptyState.{0} k ⟨r'.1, r'.2.1⟩
      (P := P) (Q := P) (R := Piece.seamPiece P P)
      (Piece.exists_isPrismPiece_seamPiece P P).choose_spec.choose_spec
      (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl r'.2.2.1
      (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)
      (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)
      _ e e he he
  have hval := Piece.coe_value_emptyState k r' D hD₀ (Piece.seamPiece P P) P
    (cylinderSeam .unit) (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)
    (Piece.seamGlue P P X X X e e) hglue
  have hself : P.selfGlue D hD₀ X e e = (Piece.seamPiece P P).value k r' D P
      (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)
      (Class.ofDiffeo (cylinderSeam .unit)) (Piece.seamGlue P P X X X e e) :=
    LinearMap.compr₂_apply _ _ _ _
  exact Subtype.ext ((congrArg Subtype.val hself).trans (hval.trans he.symm))

/-- **The unit of the empty word is the state.** -/
theorem IsUnit.coe_vec_unit {U : UnitVectors A₀ r' κ} (hU : U.IsUnit D hD₀)
    (X : WordColour κ.Colour (.unit : FreeMonoidalCategory PUnit.{1}))
    [IsEmpty (Fin (U.piece .unit).surface.triangulation.numVertices)] :
    (U.vec .unit X).1 = emptyState k (U.piece .unit).surface.closure
      (Sum.elim (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_emptyState k (U.piece .unit).surface.closure
    (Sum.elim (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)) (U.vec .unit X).1
  obtain ⟨e, he, hv⟩ : ∃ e : colourSpace r' κ (U.piece .unit) X X,
      e.1 = emptyState k (U.piece .unit).surface.closure
        (Sum.elim (κ.obj ∘ letterColour .unit X) (κ.dual ∘ letterColour .unit X)) ∧
      U.vec .unit X = c • e := by
    have hc₀ : c ≠ 0 := fun h => hU.ne_zero .unit X
      (Subtype.ext (hc.trans ((congrArg (· • _) h).trans (zero_smul k _))))
    refine ⟨c⁻¹ • U.vec .unit X, ?_, (smul_inv_smul₀ hc₀ _).symm⟩
    exact (congrArg (c⁻¹ • ·) hc).trans (inv_smul_smul₀ hc₀ _)
  exact (congrArg Subtype.val (eq_of_idempotent_smul k ((U.piece .unit).selfGlue D hD₀ X) hv
    (selfGlue_emptyState k D X e he) (hU.idempotent .unit X) (hU.ne_zero .unit X))).trans he

end UnitVectors

end ShortProofs.TuraevViroExtended.Pieces

end
