/-
The part of a glued union is the union of the parts of the two glued pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Interchange
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union

/-!
# The parts of glued unions

When a piece glued from two unions is the union of two glued pieces, its part below the bands is
the disjoint union of their parts, and the states of the four pieces give one state in either
pairing.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.leftPartDisc`, `rightPartDisc`: the discs of the parts
  of the two glued pieces among those of the part of the glued union.

## Main results

* `Piece.IsUnion.isDisjointUnion_parts`: the part of the glued union.
* `Piece.IsUnion.spaceUnion_parts`: the states in the two pairings.
-/

universe w v u

open Set Function CategoryTheory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Surfaces (rimDisc)
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {L L' M M' N N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L}
  {A' : MarkedCurve L'} {B : MarkedCurve M} {B' : MarkedCurve M'} {E : MarkedCurve N}
  {E' : MarkedCurve N'}

/-- The discs of the part of the first glued piece among those of the glued union. -/
def leftPartDisc : (E.sum A.reverse).Letter ⊕ {j : B.Letter // j ∉ (∅ : Set B.Letter)} × Bool →
    ((E.sum E').sum (A.sum A').reverse).Letter ⊕
      {j : (B.sum B').Letter // j ∉ (∅ : Set (B.sum B').Letter)} × Bool :=
  Sum.elim (fun a => Sum.inl (leftLetter a)) fun x => rimDisc (Sum.inl x.1.1) x.2

/-- The discs of the part of the second glued piece among those of the glued union. -/
def rightPartDisc :
    (E'.sum A'.reverse).Letter ⊕ {j : B'.Letter // j ∉ (∅ : Set B'.Letter)} × Bool →
    ((E.sum E').sum (A.sum A').reverse).Letter ⊕
      {j : (B.sum B').Letter // j ∉ (∅ : Set (B.sum B').Letter)} × Bool :=
  Sum.elim (fun a => Sum.inl (rightLetter a)) fun x => rimDisc (Sum.inr x.1.1) x.2

/-- The discs of the left piece of the first glued piece, in the two pairings. -/
theorem leftPartDisc_comp_leftDisc :
    leftPartDisc (A := A) (A' := A') (B := B) (B' := B') (E := E) (E' := E') ∘
        leftDisc (A := A) (B := B) (E := E) =
      leftDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ leftLetter :=
  funext fun a => by rcases a with a | a <;> rfl

/-- The discs of the right piece of the first glued piece, in the two pairings. -/
theorem leftPartDisc_comp_rightDisc :
    leftPartDisc (A := A) (A' := A') (B := B) (B' := B') (E := E) (E' := E') ∘
        rightDisc (A := A) (B := B) (E := E) =
      rightDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ leftLetter :=
  funext fun a => by rcases a with a | a <;> rfl

/-- The discs of the left piece of the second glued piece, in the two pairings. -/
theorem rightPartDisc_comp_leftDisc :
    rightPartDisc (A := A) (A' := A') (B := B) (B' := B') (E := E) (E' := E') ∘
        leftDisc (A := A') (B := B') (E := E') =
      leftDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ rightLetter :=
  funext fun a => by rcases a with a | a <;> rfl

/-- The discs of the right piece of the second glued piece, in the two pairings. -/
theorem rightPartDisc_comp_rightDisc :
    rightPartDisc (A := A) (A' := A') (B := B) (B' := B') (E := E) (E' := E') ∘
        rightDisc (A := A') (B := B') (E := E') =
      rightDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ rightLetter :=
  funext fun a => by rcases a with a | a <;> rfl

namespace Piece.IsUnion

variable {f : BordismB L M} {f' : BordismB L' M'} {g : BordismB M N} {g' : BordismB M' N'}
  {P : Piece A B f} {Q : Piece B E g} {P' : Piece A' B' f'} {Q' : Piece B' E' g'}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {W : Piece (B.sum B') (E.sum E') (g.sum g')}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂) {n n₁ n₂ : ℕ}
  {K : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)}
  {v : ((E.sum E').sum (A.sum A').reverse).Letter ⊕
    {j : (B.sum B').Letter // j ∉ (∅ : Set (B.sum B').Letter)} × Bool → Fin n}
  {T : DiscClosure K O v}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {O₁ : Set (Fin 3 → Fin n₁)}
  {v₁ : (E.sum A.reverse).Letter ⊕ {j : B.Letter // j ∉ (∅ : Set B.Letter)} × Bool → Fin n₁}
  {T₁ : DiscClosure K₁ O₁ v₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {O₂ : Set (Fin 3 → Fin n₂)}
  {v₂ : (E'.sum A'.reverse).Letter ⊕ {j : B'.Letter // j ∉ (∅ : Set B'.Letter)} × Bool → Fin n₂}
  {T₂ : DiscClosure K₂ O₂ v₂}
  {aW : Fin W.surface.triangulation.numVertices → Fin n}
  {aU : Fin U.surface.triangulation.numVertices → Fin n}
  (hT : IsDisjointUnion T W.surface.closure U.surface.closure aW aU rightDisc leftDisc)
  {aQ : Fin Q.surface.triangulation.numVertices → Fin n₁}
  {aP : Fin P.surface.triangulation.numVertices → Fin n₁}
  (hT₁ : IsDisjointUnion T₁ Q.surface.closure P.surface.closure aQ aP rightDisc leftDisc)
  {aQ' : Fin Q'.surface.triangulation.numVertices → Fin n₂}
  {aP' : Fin P'.surface.triangulation.numVertices → Fin n₂}
  (hT₂ : IsDisjointUnion T₂ Q'.surface.closure P'.surface.closure aQ' aP' rightDisc leftDisc)
  {F : Fin n₁ → Fin n} {F' : Fin n₂ → Fin n} (h₁ : ∀ x, F (aP x) = aU (i₁ x))
  (h₂ : ∀ y, F (aQ y) = aW (l₁ y)) (h₃ : ∀ x, F' (aP' x) = aU (i₂ x))
  (h₄ : ∀ y, F' (aQ' y) = aW (l₂ y))

include hU hW hT hT₁ hT₂ h₁ h₂ h₃ h₄ in
/-- **The part of the glued union** is the union of the parts of the glued pieces. -/
theorem isDisjointUnion_parts (hF : StrictMono F) (hF' : StrictMono F') :
    IsDisjointUnion T T₁ T₂ F F' leftPartDisc rightPartDisc :=
  IsDisjointUnion.interchange hW.isSumSurface.closure hU.isSumSurface.closure hT hT₁ hT₂
    (funext h₂) (funext h₁) (funext h₄) (funext h₃) leftPartDisc_comp_rightDisc
    leftPartDisc_comp_leftDisc rightPartDisc_comp_rightDisc rightPartDisc_comp_leftDisc hF hF'

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Z : ((E.sum E').sum (A.sum A').reverse).Letter ⊕
    {j : (B.sum B').Letter // j ∉ (∅ : Set (B.sum B').Letter)} × Bool → Center C)
  (hP : IsDisjointUnion T T₁ T₂ F F' leftPartDisc rightPartDisc)

include h₁ h₂ h₃ h₄ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- **The states of four pieces in the two pairings** give one state of the part. -/
theorem spaceUnion_parts (b : Q.surface.closure.space k ((Z ∘ rightDisc) ∘ leftLetter))
    (b' : Q'.surface.closure.space k ((Z ∘ rightDisc) ∘ rightLetter))
    (a : P.surface.closure.space k ((Z ∘ leftDisc) ∘ leftLetter))
    (a' : P'.surface.closure.space k ((Z ∘ leftDisc) ∘ rightLetter)) :
    hT.spaceUnion k Z
        (hW.isSumSurface.closure.spaceUnion k (Z ∘ rightDisc) (b ⊗ₜ b') ⊗ₜ
          hU.isSumSurface.closure.spaceUnion k (Z ∘ leftDisc) (a ⊗ₜ a')) =
      hP.spaceUnion k Z
        (hT₁.spaceUnion k (Z ∘ leftPartDisc)
            (Excision.spaceCast k Q.surface.closure
                (ShortProofs.TuraevViro.colours_pairing Z leftPartDisc_comp_rightDisc) b ⊗ₜ
              Excision.spaceCast k P.surface.closure
                (ShortProofs.TuraevViro.colours_pairing Z leftPartDisc_comp_leftDisc) a) ⊗ₜ
          hT₂.spaceUnion k (Z ∘ rightPartDisc)
            (Excision.spaceCast k Q'.surface.closure
                (ShortProofs.TuraevViro.colours_pairing Z rightPartDisc_comp_rightDisc) b' ⊗ₜ
              Excision.spaceCast k P'.surface.closure
                (ShortProofs.TuraevViro.colours_pairing Z rightPartDisc_comp_leftDisc) a')) :=
  IsDisjointUnion.spaceUnion_interchange hW.isSumSurface.closure hU.isSumSurface.closure hT hT₁
    hT₂ (funext h₂) (funext h₁) (funext h₄) (funext h₃) leftPartDisc_comp_rightDisc
    leftPartDisc_comp_leftDisc rightPartDisc_comp_rightDisc rightPartDisc_comp_leftDisc k Z hP
    b b' a a'

end Piece.IsUnion

end ShortProofs.TuraevViroExtended.Pieces

end
