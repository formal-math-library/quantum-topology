import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.SlicedNet

/-!
# The picture of a chain of two vertices on a strand

Two vertices with two ends each, joined by a death below them, and the picture of a turn with the
same bottom line. With the colours of a junction and of a vertex of an identity strand, in either
order, their values agree.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet.SlicedNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The picture of two vertices side by side, the second one lower, whose neighbouring ends are
joined below by a death. -/
def chainPicture (α β : TangleEnd C) (φ : 𝟙_ C ⟶ endsObject id [α, β])
    (ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]) : SlicedNet C [α, α.flip] :=
  death [α] [α.flip] β
    (vertex [α, β] [] (vertex [] [] empty [α, β] φ) [β.flip, α.flip] ψ)

/-- The picture of a turn. -/
def turnPicture (α : TangleEnd C) : SlicedNet C [α, α.flip] :=
  birth [] [] empty α

/-- The vertices of a chain. -/
theorem vertices_chainPicture (α β : TangleEnd C) (φ : 𝟙_ C ⟶ endsObject id [α, β])
    (ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]) :
    (chainPicture α β φ ψ).vertices =
      [PictureVertex.squeeze (PictureVertex.squeeze
          ⟨eventPoint 0 0 0 2, [α, β], φ, outgoing [] [] [α, β]⟩),
        PictureVertex.squeeze
          ⟨eventPoint 2 0 0 2, [β.flip, α.flip], ψ, outgoing [α, β] [] [β.flip, α.flip]⟩] :=
  rfl

/-- The edge pieces of a chain. -/
theorem segments_chainPicture (α β : TangleEnd C) (φ : 𝟙_ C ⟶ endsObject id [α, β])
    (ψ : 𝟙_ C ⟶ endsObject id [β.flip, α.flip]) :
    (chainPicture α β φ ψ).segments =
      [endSegment ⟨1 / 2, 13 / 16⟩ ⟨1 / 3, 3 / 4⟩ α, endSegment ⟨1 / 2, 13 / 16⟩ ⟨2 / 3, 3 / 4⟩ β,
        endSegment ⟨1 / 3, 3 / 4⟩ ⟨1 / 5, 1 / 2⟩ α, endSegment ⟨2 / 3, 3 / 4⟩ ⟨2 / 5, 1 / 2⟩ β,
        endSegment ⟨23 / 30, 5 / 8⟩ ⟨3 / 5, 1 / 2⟩ β.flip,
        endSegment ⟨23 / 30, 5 / 8⟩ ⟨4 / 5, 1 / 2⟩ α.flip,
        endSegment ⟨1 / 5, 1 / 2⟩ ⟨1 / 3, 0⟩ α, endSegment ⟨4 / 5, 1 / 2⟩ ⟨2 / 3, 0⟩ α.flip,
        endSegment ⟨2 / 5, 1 / 2⟩ ⟨1 / 2, 1 / 4⟩ β,
        endSegment ⟨3 / 5, 1 / 2⟩ ⟨1 / 2, 1 / 4⟩ β.flip] := by
  obtain ⟨X, _ | _⟩ := α <;> obtain ⟨Y, _ | _⟩ := β <;>
    simp [chainPicture, segments, passing, outgoing, incoming, endSegment, TangleEnd.flip,
      Segment.squeeze, squeeze, eventPoint, bottomPoint, middlePoint, abscissa, List.ofFn_succ] <;>
    norm_num

/-- The edge pieces of a turn. -/
theorem segments_turnPicture (α : TangleEnd C) :
    (turnPicture α).segments =
      [endSegment ⟨1 / 2, 1 / 4⟩ ⟨1 / 3, 0⟩ α, endSegment ⟨1 / 2, 1 / 4⟩ ⟨2 / 3, 0⟩ α.flip] := by
  obtain ⟨X, _ | _⟩ := α <;>
    simp [turnPicture, segments, passing, outgoing, endSegment, TangleEnd.flip, eventPoint,
      bottomPoint, abscissa, List.ofFn_succ] <;>
    norm_num

variable [PivotalCategory C]

/-- A junction followed by the vertex of an identity strand is a turn. -/
theorem value_chainPicture_junction (X : C) :
    (chainPicture (X, false) (Xᘁ, false) (birthMap (Xᘁ, true)) (birthMap (X, false))).value =
      (turnPicture (X, false)).value := by
  simp only [chainPicture, turnPicture, value, padEnds, birthMap, deathMap, TangleEnd.flip,
    List.nil_append, List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject, signedObject, cond, not]
  set g := pivotalCoevaluation X with hg
  calc
    _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) ((Xᘁ)ᘁ) ▷ 𝟙_ C ≫ ((Xᘁ : C) ⊗ (Xᘁ)ᘁ) ◁ g) ⊗≫
        (Xᘁ : C) ◁ (ε_ (Xᘁ : C) ((Xᘁ)ᘁ) ▷ X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫
        ((η_ (Xᘁ : C) ((Xᘁ)ᘁ) ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ)ᘁ)) ▷ X) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The vertex of an identity strand followed by a junction is a turn. -/
theorem value_chainPicture_identity (X : C) :
    (chainPicture (Xᘁ, true) (X, true) (birthMap (X, false)) (birthMap (Xᘁ, true))).value =
      (turnPicture (Xᘁ, true)).value := by
  simp only [chainPicture, turnPicture, value, padEnds, birthMap, deathMap, TangleEnd.flip,
    List.nil_append, List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [TangleEnd.flip, endObject, signedObject, cond, not]
  set p := η_ (Xᘁ : C) ((Xᘁ)ᘁ) with hp
  calc
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation X ▷ 𝟙_ C ≫ ((Xᘁ : C) ⊗ X) ◁ p) ⊗≫
        (Xᘁ : C) ◁ (pivotalEvaluation X ▷ ((Xᘁ)ᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ p ⊗≫ (((λ_ (Xᘁ : C)).inv ≫ pivotalCoevaluation X ▷ (Xᘁ : C) ≫
        (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ pivotalEvaluation X ≫
          (ρ_ (Xᘁ : C)).hom) ▷ ((Xᘁ)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [pivotalCoevaluation_pivotalEvaluation']; monoidal

end Canon.StringNet.SlicedNet
