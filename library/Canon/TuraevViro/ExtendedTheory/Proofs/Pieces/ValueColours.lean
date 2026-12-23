/-
The values of pants and annuli at equal colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AnnulusRimValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsValue
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union

/-!
# Values at equal colours

A map with the values of pants has the values of pants on colours equal to the given ones, when
its states are read there, and so has a state with a value on the annulus.  A glued vector is an
insertion into the two surfaces side by side, and a union of two vectors is that of the vectors in
the other order.

## Main results

* `IsPantsValue.comp_rangeCast`, `IsAnnulusValue.rangeCast`: **the values at equal colours.**
* `Piece.IsPrismPiece.coe_glued_glue`, `Piece.IsPrismPiece.coe_glued_glue_union`: **a glued vector
  as an insertion.**
* `Piece.IsUnion.coe_rangeCast_unionEquiv`: a union of vectors at equal colours.
-/

universe s w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet BordismB DefectTQFT TuraevViro TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion)
open TuraevViro.Surfaces (bandShape bandOrder isShapeOf_bandShape)
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Values

variable {n : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {U : DiscClosure K P v} {Y Y' : ι → Center C} {Γ : Set K.OrdEdge}

/-- **The values of pants at equal colours.** -/
theorem IsPantsValue.comp_rangeCast {N : ℕ} {y L R : DrinfeldCenter C}
    {Q : Fin 5 → Fin (N + 1) → K.Dart} {cU cL cR : ι} {a : (Y cU : DrinfeldCenter C) ≅ y}
    {b : (Y cL : DrinfeldCenter C) ≅ L} {c : (Y cR : DrinfeldCenter C) ≅ R}
    {Φ : LinearMap.range (U.projector k Y r) →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R))}
    (h : IsPantsValue r w U Y Γ Q cU cL cR a b c Φ) (hY : Y' = Y)
    {a' : (Y' cU : DrinfeldCenter C) ≅ y} {b' : (Y' cL : DrinfeldCenter C) ≅ L}
    {c' : (Y' cR : DrinfeldCenter C) ≅ R} (ha : HEq a' a) (hb : HEq b' b) (hc : HEq c' c) :
    IsPantsValue r w U Y' Γ Q cU cL cR a' b' c'
      (Φ ∘ₗ (Pieces.Piece.rangeCast k U r hY).toLinearMap) := by
  subst hY
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  exact h

/-- **The value on an annulus at equal colours.** -/
theorem IsAnnulusValue.rangeCast {cU cL : ι} {x₀ : DrinfeldCenter C}
    {a : (Y cU : DrinfeldCenter C) ≅ x₀}
    {q : (Y cL : DrinfeldCenter C) ≅ (HasRightDual.rightDual x₀ : DrinfeldCenter C)}
    {Q : Fin 3 → List K.Dart} {x : LinearMap.range (U.projector k Y r)} {c₀ : k}
    (h : IsAnnulusValue r w U Y Γ cU cL a q Q x c₀) (hY : Y = Y')
    {a' : (Y' cU : DrinfeldCenter C) ≅ x₀}
    {q' : (Y' cL : DrinfeldCenter C) ≅ (HasRightDual.rightDual x₀ : DrinfeldCenter C)}
    (ha : HEq a' a) (hq : HEq q' q) :
    IsAnnulusValue r w U Y' Γ cU cL a' q' Q (Pieces.Piece.rangeCast k U r hY x) c₀ := by
  subst hY
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hq
  exact h

end Values

namespace Pieces

variable {M N M' N' L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {E : MarkedCurve L} {f : BordismB M N}
  {f' : BordismB M' N'} {g : BordismB (N.sum N') L} {h : BordismB (M.sum M') L}
  {P : Piece (A.sum A') (B.sum B') (f.sum f')} {P₁ : Piece A B f} {P₂ : Piece A' B' f'}
  {Q : Piece (B.sum B') E g} {R : Piece (A.sum A') E h}
  {i₁ : Fin P₁.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}

/-- States read twice at equal colours. -/
theorem Piece.rangeCast_rangeCast {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K O v) {Y Y' Y'' : ι → Center C}
    (e : Y = Y') (e' : Y' = Y'') (x : LinearMap.range (S.projector k Y r)) :
    Piece.rangeCast k S r e' (Piece.rangeCast k S r e x) =
      Piece.rangeCast k S r (e.trans e') x := by
  subst e e'
  rfl

/-- A linear map on states read at equal colours and back. -/
theorem Piece.comp_rangeCast_apply {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K O v} {Y Y' : ι → Center C}
    {W : Type*} [AddCommMonoid W] [Module k W] (e : Y' = Y) (e' : Y = Y')
    (Φ : LinearMap.range (S.projector k Y r) →ₗ[k] W) (x : LinearMap.range (S.projector k Y r)) :
    (Φ ∘ₗ (Piece.rangeCast k S r e).toLinearMap) (Piece.rangeCast k S r e' x) = Φ x := by
  subst e
  rfl

/-- The union of two vectors read at equal colours, with the parts in the other order. -/
theorem spaceCast_rangeUnion_symm {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {O₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {O₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {S : DiscClosure K O v} {S₁ : DiscClosure K₁ O₁ v₁} {S₂ : DiscClosure K₂ O₂ v₂}
    {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {Y Z : ι → Center C} (e : Y = Z)
    {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C} (h₁ : Y₁ = Y ∘ j₁) (h₂ : Y₂ = Y ∘ j₂)
    (h₁' : Y₁ = Z ∘ j₁) (h₂' : Y₂ = Z ∘ j₂) (a : LinearMap.range (S₁.projector k Y₁ r))
    (b : LinearMap.range (S₂.projector k Y₂ r)) :
    spaceCast k S e (h.rangeUnion k Y r
        (Piece.rangeCast k S₁ r h₁ a ⊗ₜ Piece.rangeCast k S₂ r h₂ b)).1 =
      h.symm.spaceUnion k Z
        ((Piece.rangeCast k S₂ r h₂' b).1 ⊗ₜ (Piece.rangeCast k S₁ r h₁' a).1) := by
  subst e h₁ h₂
  rw [h.coe_rangeUnion_tmul k, h.spaceUnion_symm k]
  rfl

/-- The union of two vectors read at equal colours, with the pieces in the other order. -/
theorem Piece.IsUnion.coe_rangeCast_unionEquiv (hU : Piece.IsUnion P P₁ P₂ i₁ i₂)
    {Y₁ : B.Letter → Center C} {Y₂ : B'.Letter → Center C} {X₁ : A.Letter → Center C}
    {X₂ : A'.Letter → Center C} {Z : ((B.sum B').sum (A.sum A').reverse).Letter → Center C}
    (hZ : Sum.elim (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) = Z)
    (h₁ : Sum.elim Y₁ X₁ = Z ∘ leftLetter) (h₂ : Sum.elim Y₂ X₂ = Z ∘ rightLetter)
    (a : P₁.space k r Y₁ X₁) (b : P₂.space k r Y₂ X₂) :
    (Piece.rangeCast k P.surface.closure r hZ (hU.unionEquiv k r Y₁ Y₂ X₁ X₂ (a ⊗ₜ b))).1 =
      hU.isSumSurface.closure.symm.spaceUnion k Z
          ((Piece.rangeCast k P₂.surface.closure r h₂ b).1 ⊗ₜ
            (Piece.rangeCast k P₁.surface.closure r h₁ a).1) :=
  spaceCast_rangeUnion_symm hU.isSumSurface.closure hZ (Piece.colours_left Y₁ Y₂ X₁ X₂)
    (Piece.colours_right Y₁ Y₂ X₁ X₂) h₁ h₂ a b

/-- A glued vector as an insertion, with the first piece first. -/
theorem Glued.coe_glue_symm {A : MarkedCurve M} {B : MarkedCurve N} {E : MarkedCurve L}
    {f : BordismB M N} {g : BordismB N L} {h : BordismB M L} {P : Piece A B f} {Q : Piece B E g}
    {R : Piece A E h} (G : Glued.{s} k r P Q R) (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (X : A.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (x : P.space k r z X) (y : Q.space k r Y z') :
    (G.glue Y z' z X π x y).1 =
      G.ins (Glued.joinColours Y z' z X) π (G.isUnion.symm.spaceUnion k _
        ((Piece.rangeCast k P.surface.closure r (Glued.joinColours_left Y z' z X) x).1 ⊗ₜ
          (Piece.rangeCast k Q.surface.closure r (Glued.joinColours_right Y z' z X) y).1)) :=
  congrArg (G.ins (Glued.joinColours Y z' z X) π) (G.isUnion.spaceUnion_symm k _ _ _).symm

section Glued

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L} {P : Piece A B f}
  {Q : Piece B E g} {R : Piece A E h} {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

open Classical in
include hR hG₁ hG₂ hjP in
/-- The part of a glued surface is the union of the two pieces. -/
theorem Piece.IsPrismPiece.isUnion_partClosure :
    IsDisjointUnion (hR.partClosure hG₁ hG₂ hjP) P.surface.closure
      Q.surface.closure (P.surfaceMap R gA) (Q.surfaceMap R gR)
      (leftDisc (A := A) (B := B) (E := E)) (rightDisc (A := A) (B := B) (E := E)) :=
  (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
    (hR.orderings_of_isGluing hG₁ hG₂ hjP).2
    (hR.banded_inSuccessor hG₁ hG₂ hjP)).choose_spec.symm

open Classical in
/-- A glued vector as an insertion, with the first piece first. -/
theorem Piece.IsPrismPiece.coe_glued_glue (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (X : A.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (x : P.space k r z X) (y : Q.space k r Y z') :
    ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).glue Y z' z X π x y).1 =
      (hR.banded_inSuccessor hG₁ hG₂ hjP).insertion k r B.letter_mark R.surface.closure
        (hR.partClosure hG₁ hG₂ hjP) (fun j => bandShape Q.inSuccessor (B.mark j))
        (fun j => bandOrder Q.inSuccessor (B.mark j))
        (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j))
        (Glued.joinColours (A := A) (B := B) (E := E) Y z' z X) π
        ((hR.isUnion_partClosure hG₁ hG₂ hjP).spaceUnion k
          (Glued.joinColours (A := A) (B := B) (E := E) Y z' z X)
          ((Piece.rangeCast k P.surface.closure r
              (Glued.joinColours_left (A := A) (B := B) (E := E) Y z' z X) x).1 ⊗ₜ
            (Piece.rangeCast k Q.surface.closure r
              (Glued.joinColours_right (A := A) (B := B) (E := E) Y z' z X) y).1)) := by
  refine (Glued.coe_glue_symm _ Y z' z X π x y).trans ?_
  dsimp only [Piece.IsPrismPiece.glued, outerDisc]
  congr 1

end Glued

variable {jP : (f.sum f').carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 (N.sum N').carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  (hU : Piece.IsUnion P P₁ P₂ i₁ i₂) (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB (M.sum M') (N.sum N')} {k₁ : (f.sum f').carrier → y.carrier}
  {k₂ : (BordismB.cylinder (N.sum N')).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing (f.sum f') (BordismB.cylinder (N.sum N')) y k₁ k₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ k₁)
  (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

open Classical in
/-- A union of two vectors glued to a third one, as an insertion. -/
theorem Piece.IsPrismPiece.coe_glued_glue_union {Y₁ : B.Letter → Center C}
    {Y₂ : B'.Letter → Center C} {X₁ : A.Letter → Center C} {X₂ : A'.Letter → Center C}
    (Y : E.Letter → Center C) (z' z : (B.sum B').Letter → Center C)
    (X : (A.sum A').Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (hZ : Sum.elim (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) = Sum.elim z X)
    (h₁ : Sum.elim Y₁ X₁ = Glued.joinColours Y z' z X ∘
      leftDisc (A := A.sum A') (B := B.sum B') (E := E) ∘ leftLetter)
    (h₂ : Sum.elim Y₂ X₂ = Glued.joinColours Y z' z X ∘
      leftDisc (A := A.sum A') (B := B.sum B') (E := E) ∘ rightLetter)
    (a : P₁.space k r Y₁ X₁) (b : P₂.space k r Y₂ X₂) (c : Q.space k r Y z') :
    ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).glue Y z' z X π
        (Piece.rangeCast k P.surface.closure r hZ (hU.unionEquiv k r Y₁ Y₂ X₁ X₂ (a ⊗ₜ b))) c).1 =
      (hR.banded_inSuccessor hG₁ hG₂ hjP).insertion k r (B.sum B').letter_mark R.surface.closure
        (hR.partClosure hG₁ hG₂ hjP) (fun j => bandShape Q.inSuccessor ((B.sum B').mark j))
        (fun j => bandOrder Q.inSuccessor ((B.sum B').mark j))
        (fun j => isShapeOf_bandShape Q.inSuccessor ((B.sum B').mark j))
        (Glued.joinColours (A := A.sum A') (B := B.sum B') (E := E) Y z' z X) π
        ((hR.isUnion_partClosure hG₁ hG₂ hjP).spaceUnion k
          (Glued.joinColours (A := A.sum A') (B := B.sum B') (E := E) Y z' z X)
          (hU.isSumSurface.closure.symm.spaceUnion k
            (Glued.joinColours (A := A.sum A') (B := B.sum B') (E := E) Y z' z X ∘
              leftDisc (A := A.sum A') (B := B.sum B') (E := E))
            ((Piece.rangeCast k P₂.surface.closure r h₂ b).1 ⊗ₜ
              (Piece.rangeCast k P₁.surface.closure r h₁ a).1) ⊗ₜ
            (Piece.rangeCast k Q.surface.closure r (Glued.joinColours_right
              (A := A.sum A') (B := B.sum B') (E := E) Y z' z X) c).1)) := by
  have hx := hU.coe_rangeCast_unionEquiv (r := r)
    (hZ.trans (Glued.joinColours_left Y z' z X)) h₁ h₂ a b
  refine (hR.coe_glued_glue hG₁ hG₂ hjP hdual Y z' z X π _ c).trans ?_
  congr 3
  exact (congrArg Subtype.val (Piece.rangeCast_rangeCast _ hZ _ _)).trans hx

end Pieces

end ShortProofs.TuraevViroExtended

end
