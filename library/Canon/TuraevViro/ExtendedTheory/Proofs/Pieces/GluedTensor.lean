/-
Gluing takes unions of states to the unions of the glued states.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Interchange
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedUnionBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertionUnion

/-!
# Gluing and union of states

When a piece glued from two unions is the disjoint union of two glued pieces, gluing the unions
of two pairs of states gives the union of the two glued states, for the canonical insertions.

## Main results

* `Piece.IsPrismPiece.coe_glue_union`: **gluing commutes with unions.**

## Main definitions

* `pairUnion`: the pairings of the colours of a union.
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion IsPart)
open scoped TensorProduct Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

/-- The marked vertices of a part are those of the whole. -/
theorem marked_of_isPart {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
    {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {S : DiscClosure K P v}
    {S₁ : DiscClosure K₁ P₁ v₁} {i : Fin n₁ → Fin n} {j : ι₁ → ι} (h : IsPart S S₁ i j) (a : ι₁) :
    v (j a) = i (v₁ a) :=
  (S.vert_discBase (j a)).symm.trans
    ((congrArg Prod.fst (h.discBase a)).trans (congrArg i (S₁.vert_discBase a)))

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {L L' M M' N N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L}
  {A' : MarkedCurve L'} {B : MarkedCurve M} {B' : MarkedCurve M'} {E : MarkedCurve N}
  {E' : MarkedCurve N'} {f : BordismB L M} {f' : BordismB L' M'} {g : BordismB M N}
  {g' : BordismB M' N'} {h : BordismB L N} {h' : BordismB L' N'}
  {x : BordismB (L.sum L') (N.sum N')}

/-- Pairings of the colours of a union from those of the two. -/
def pairUnion {z' z : B.Letter → Center C} {w' w : B'.Letter → Center C}
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C)) :
    ∀ b, Sum.elim z' w' b ⊗ Sum.elim z w b ⟶ 𝟙_ (Center C)
  | Sum.inl b => π b
  | Sum.inr b => π' b

/-- The union of two vectors, in the state spaces. -/
theorem coe_unionEquiv_tmul {P : Piece A B f} {P' : Piece A' B' f'}
    {U : Piece (A.sum A') (B.sum B') (f.sum f')}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U P P' i₁ i₂) (Y : B.Letter → Center C) (Y' : B'.Letter → Center C)
    (X : A.Letter → Center C) (X' : A'.Letter → Center C) (a : P.space k r Y X)
    (a' : P'.space k r Y' X') :
    (hU.unionEquiv k r Y Y' X X' (a ⊗ₜ a')).1 =
      hU.isSumSurface.closure.spaceUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
        (spaceCast k P.surface.closure (Piece.colours_left Y Y' X X') a.1 ⊗ₜ
          spaceCast k P'.surface.closure (Piece.colours_right Y Y' X X') a'.1) := by
  rw [hU.unionEquiv_tmul]
  exact hU.isSumSurface.closure.coe_rangeUnion_tmul k _ r _ _

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The unions of four states in the two pairings, at equal colours. -/
theorem spaceUnion_interchange_cast {n n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : ℕ}
    {ι ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ι₈ : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
    {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
    {K₅ : PreAbstractSimplicialComplex (Fin n₅)} {P₅ : Set (Fin 3 → Fin n₅)} {v₅ : ι₅ → Fin n₅}
    {K₆ : PreAbstractSimplicialComplex (Fin n₆)} {P₆ : Set (Fin 3 → Fin n₆)} {v₆ : ι₆ → Fin n₆}
    {K₇ : PreAbstractSimplicialComplex (Fin n₇)} {P₇ : Set (Fin 3 → Fin n₇)} {v₇ : ι₇ → Fin n₇}
    {K₈ : PreAbstractSimplicialComplex (Fin n₈)} {P₈ : Set (Fin 3 → Fin n₈)} {v₈ : ι₈ → Fin n₈}
    {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
    {S₃ : DiscClosure K₃ P₃ v₃} {S₄ : DiscClosure K₄ P₄ v₄} {S₅ : DiscClosure K₅ P₅ v₅}
    {S₆ : DiscClosure K₆ P₆ v₆} {S₇ : DiscClosure K₇ P₇ v₇} {S₈ : DiscClosure K₈ P₈ v₈}
    {a₁ : Fin n₁ → Fin n₅} {a₂ : Fin n₂ → Fin n₅} {x₁ : ι₁ → ι₅} {x₂ : ι₂ → ι₅}
    (ha : IsDisjointUnion S₅ S₁ S₂ a₁ a₂ x₁ x₂)
    {b₃ : Fin n₃ → Fin n₆} {b₄ : Fin n₄ → Fin n₆} {y₃ : ι₃ → ι₆} {y₄ : ι₄ → ι₆}
    (hb : IsDisjointUnion S₆ S₃ S₄ b₃ b₄ y₃ y₄)
    {c₅ : Fin n₅ → Fin n} {c₆ : Fin n₆ → Fin n} {t₅ : ι₅ → ι} {t₆ : ι₆ → ι}
    (hc : IsDisjointUnion S S₅ S₆ c₅ c₆ t₅ t₆)
    {p₁ : Fin n₁ → Fin n₇} {p₃ : Fin n₃ → Fin n₇} {z₁ : ι₁ → ι₇} {z₃ : ι₃ → ι₇}
    (hp : IsDisjointUnion S₇ S₁ S₃ p₁ p₃ z₁ z₃)
    {q₂ : Fin n₂ → Fin n₈} {q₄ : Fin n₄ → Fin n₈} {w₂ : ι₂ → ι₈} {w₄ : ι₄ → ι₈}
    (hq : IsDisjointUnion S₈ S₂ S₄ q₂ q₄ w₂ w₄)
    {d₇ : Fin n₇ → Fin n} {d₈ : Fin n₈ → Fin n} {t₇ : ι₇ → ι} {t₈ : ι₈ → ι}
    (h₁ : d₇ ∘ p₁ = c₅ ∘ a₁) (h₃ : d₇ ∘ p₃ = c₆ ∘ b₃) (h₂ : d₈ ∘ q₂ = c₅ ∘ a₂)
    (h₄ : d₈ ∘ q₄ = c₆ ∘ b₄) (g₁ : t₇ ∘ z₁ = t₅ ∘ x₁) (g₃ : t₇ ∘ z₃ = t₆ ∘ y₃)
    (g₂ : t₈ ∘ w₂ = t₅ ∘ x₂) (g₄ : t₈ ∘ w₄ = t₆ ∘ y₄) (Z : ι → Center C)
    (hd : IsDisjointUnion S S₇ S₈ d₇ d₈ t₇ t₈) {Y₅ : ι₅ → Center C} {Y₆ : ι₆ → Center C}
    (e₅ : Y₅ = Z ∘ t₅) (e₆ : Y₆ = Z ∘ t₆) {Y₇ : ι₇ → Center C} {Y₈ : ι₈ → Center C}
    (e₇ : Y₇ = Z ∘ t₇) (e₈ : Y₈ = Z ∘ t₈) {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C}
    {Y₃ : ι₃ → Center C} {Y₄ : ι₄ → Center C} (u₁ : Y₁ = Y₅ ∘ x₁) (u₂ : Y₂ = Y₅ ∘ x₂)
    (u₃ : Y₃ = Y₆ ∘ y₃) (u₄ : Y₄ = Y₆ ∘ y₄) (f₁ : Y₁ = Y₇ ∘ z₁) (f₃ : Y₃ = Y₇ ∘ z₃)
    (f₂ : Y₂ = Y₈ ∘ w₂) (f₄ : Y₄ = Y₈ ∘ w₄) (x : S₁.space k Y₁) (y : S₂.space k Y₂)
    (p : S₃.space k Y₃) (q : S₄.space k Y₄) :
    hc.spaceUnion k Z
        (spaceCast k S₅ e₅ (ha.spaceUnion k Y₅ (spaceCast k S₁ u₁ x ⊗ₜ spaceCast k S₂ u₂ y)) ⊗ₜ
          spaceCast k S₆ e₆ (hb.spaceUnion k Y₆ (spaceCast k S₃ u₃ p ⊗ₜ spaceCast k S₄ u₄ q))) =
      hd.spaceUnion k Z
        (spaceCast k S₇ e₇ (hp.spaceUnion k Y₇ (spaceCast k S₁ f₁ x ⊗ₜ spaceCast k S₃ f₃ p)) ⊗ₜ
          spaceCast k S₈ e₈
            (hq.spaceUnion k Y₈ (spaceCast k S₂ f₂ y ⊗ₜ spaceCast k S₄ f₄ q))) := by
  subst e₅ e₆ e₇ e₈ u₁ u₂ u₃ u₄
  exact IsDisjointUnion.spaceUnion_interchange ha hb hc hp hq h₁ h₃ h₂ h₄ g₁ g₃ g₂ g₄ k Z hd x y p q

namespace Glued

/-- Gluing commutes with unions when the insertion of the glued union respects the union of the
parts. -/
theorem coe_glue_union_of_ins {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h}
    {P' : Piece A' B' f'} {Q' : Piece B' E' g'} {R' : Piece A' E' h'}
    {G : Piece (A.sum A') (E.sum E') x} {U : Piece (A.sum A') (B.sum B') (f.sum f')}
    {W : Piece (B.sum B') (E.sum E') (g.sum g')}
    (GG : Glued.{s} k r U W G) (G₁ : Glued.{s} k r P Q R) (G₂ : Glued.{s} k r P' Q' R')
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U P P' i₁ i₂) (hW : Piece.IsUnion W Q Q' l₁ l₂)
    {F : Fin R.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}
    {F' : Fin R'.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}
    (hS : IsDisjointUnion G.surface.closure R.surface.closure R'.surface.closure F F'
      leftLetter rightLetter)
    {d : Fin G₁.size → Fin GG.size} {d' : Fin G₂.size → Fin GG.size}
    {bL : JoinLetter A B E → JoinLetter (A.sum A') (B.sum B') (E.sum E')}
    {bR : JoinLetter A' B' E' → JoinLetter (A.sum A') (B.sum B') (E.sum E')}
    (hP : IsDisjointUnion GG.closure G₁.closure G₂.closure d d' bL bR)
    (h₁ : d ∘ G₁.left = GG.left ∘ l₁) (h₃ : d ∘ G₁.right = GG.right ∘ i₁)
    (h₂ : d' ∘ G₂.left = GG.left ∘ l₂) (h₄ : d' ∘ G₂.right = GG.right ∘ i₂)
    (g₁ : bL ∘ rightDisc (A := A) (B := B) (E := E) =
      rightDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ leftLetter)
    (g₃ : bL ∘ leftDisc (A := A) (B := B) (E := E) =
      leftDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ leftLetter)
    (g₂ : bR ∘ rightDisc (A := A') (B := B') (E := E') =
      rightDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ rightLetter)
    (g₄ : bR ∘ leftDisc (A := A') (B := B') (E := E') =
      leftDisc (A := A.sum A') (B := B.sum B') (E := E.sum E') ∘ rightLetter)
    (Y : E.Letter → Center C) (Y' : E'.Letter → Center C)
    (z' z : B.Letter → Center C) (w' w : B'.Letter → Center C) (X : A.Letter → Center C)
    (X' : A'.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hZ₁ : joinColours Y z' z X =
      joinColours (A := A.sum A') (B := B.sum B') (E := E.sum E') (Sum.elim Y Y')
        (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X') ∘ bL)
    (hZ₂ : joinColours Y' w' w X' =
      joinColours (A := A.sum A') (B := B.sum B') (E := E.sum E') (Sum.elim Y Y')
        (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X') ∘ bR)
    (hins : ∀ (p : G₁.closure.space k (joinColours Y z' z X))
      (q : G₂.closure.space k (joinColours Y' w' w X')),
      GG.ins (joinColours (A := A.sum A') (B := B.sum B') (E := E.sum E') (Sum.elim Y Y')
          (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X')) (pairUnion π π') (hP.spaceUnion k
          (joinColours (A := A.sum A') (B := B.sum B') (E := E.sum E') (Sum.elim Y Y')
            (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X'))
          (spaceCast k G₁.closure hZ₁ p ⊗ₜ spaceCast k G₂.closure hZ₂ q)) =
        hS.spaceUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
          (spaceCast k R.surface.closure (Piece.colours_left Y Y' X X')
              (G₁.ins (joinColours Y z' z X) π p) ⊗ₜ
            spaceCast k R'.surface.closure (Piece.colours_right Y Y' X X')
              (G₂.ins (joinColours Y' w' w X') π' q)))
    (a : P.space k r z X) (b : Q.space k r Y z')
    (a' : P'.space k r w X') (b' : Q'.space k r Y' w') :
    (GG.glue (Sum.elim Y Y') (Sum.elim z' w') (Sum.elim z w)
        (Sum.elim X X') (pairUnion π π') (hU.unionEquiv k r z w X X' (a ⊗ₜ a'))
        (hW.unionEquiv k r Y Y' z' w' (b ⊗ₜ b'))).1 =
      hS.spaceUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
        (spaceCast k R.surface.closure (Piece.colours_left Y Y' X X')
            (G₁.glue Y z' z X π a b).1 ⊗ₜ
          spaceCast k R'.surface.closure (Piece.colours_right Y Y' X X')
            (G₂.glue Y' w' w X' π' a' b').1) := by
  refine (GG.coe_glue _ _ _ _ _ _ _).trans ?_
  rw [coe_unionEquiv_tmul k r hW, coe_unionEquiv_tmul k r hU]
  refine Eq.trans (congrArg _ ?_) (hins _ _)
  apply spaceUnion_interchange_cast k hW.isSumSurface.closure hU.isSumSurface.closure GG.isUnion
    G₁.isUnion G₂.isUnion h₁ h₃ h₂ h₄ g₁ g₃ g₂ g₄

end Glued

namespace Piece.IsPrismPiece

variable {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {P' : Piece A' B' f'}
  {Q' : Piece B' E' g'} {R' : Piece A' E' h'} {G : Piece (A.sum A') (E.sum E') x}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {W : Piece (B.sum B') (E.sum E') (g.sum g')}
  {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 M.carrier → h.carrier} {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  (hR : IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB L M} {o₁ : f.carrier → y.carrier} {o₂ : (BordismB.cylinder M).carrier → y.carrier}
  {p₁ : y.carrier → h.carrier} (hG₁ : BordismB.IsGluing f (BordismB.cylinder M) y o₁ o₂)
  (hG₂ : BordismB.IsGluing y g h p₁ jQ) (hjP : jP = p₁ ∘ o₁)
  {jP' : f'.carrier → h'.carrier} {jQ' : g'.carrier → h'.carrier}
  {jT' : PrismSpace 1 M'.carrier → h'.carrier}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
  (hR' : IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR')
  {y' : BordismB L' M'} {o₁' : f'.carrier → y'.carrier}
  {o₂' : (BordismB.cylinder M').carrier → y'.carrier} {p₁' : y'.carrier → h'.carrier}
  (hG₁' : BordismB.IsGluing f' (BordismB.cylinder M') y' o₁' o₂')
  (hG₂' : BordismB.IsGluing y' g' h' p₁' jQ') (hjP' : jP' = p₁' ∘ o₁')
  {JP : (f.sum f').carrier → x.carrier} {JQ : (g.sum g').carrier → x.carrier}
  {JT : PrismSpace 1 (M.sum M').carrier → x.carrier}
  {GA : Fin U.T.numVertices → Fin G.T.numVertices} {GR : Fin W.T.numVertices → Fin G.T.numVertices}
  (hG : IsPrismPiece G U W JP JQ JT GA GR)
  {yG : BordismB (L.sum L') (M.sum M')} {oG₁ : (f.sum f').carrier → yG.carrier}
  {oG₂ : (BordismB.cylinder (M.sum M')).carrier → yG.carrier} {pG : yG.carrier → x.carrier}
  (hGG₁ : BordismB.IsGluing (f.sum f') (BordismB.cylinder (M.sum M')) yG oG₁ oG₂)
  (hGG₂ : BordismB.IsGluing yG (g.sum g') x pG JQ) (hJP : JP = pG ∘ oG₁)
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
  {F : Fin R.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}
  {F' : Fin R'.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}
  (hS : IsDisjointUnion G.surface.closure R.surface.closure R'.surface.closure F F'
    leftLetter rightLetter)
  (h₁ : ∀ z, F (P.surfaceMap R gA z) = U.surfaceMap G GA (i₁ z))
  (h₂ : ∀ z, F (Q.surfaceMap R gR z) = W.surfaceMap G GR (l₁ z))
  (h₃ : ∀ z, F' (P'.surfaceMap R' gA' z) = U.surfaceMap G GA (i₂ z))
  (h₄ : ∀ z, F' (Q'.surfaceMap R' gR' z) = W.surfaceMap G GR (l₂ z))
  (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)

open Classical in
include hU hW hS h₁ h₂ h₃ h₄ in
/-- **Gluing commutes with unions**: the glued union of two pairs of states is the union of the
two glued states. -/
theorem coe_glue_union (Y : E.Letter → Center C) (Y' : E'.Letter → Center C)
    (z' z : B.Letter → Center C) (w' w : B'.Letter → Center C) (X : A.Letter → Center C)
    (X' : A'.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C)) (a : P.space k r z X) (b : Q.space k r Y z')
    (a' : P'.space k r w X') (b' : Q'.space k r Y' w') :
    ((hG.glued.{s} hGG₁ hGG₂ hJP k r hdual).glue (Sum.elim Y Y') (Sum.elim z' w') (Sum.elim z w)
        (Sum.elim X X') (pairUnion π π') (hU.unionEquiv k r z w X X' (a ⊗ₜ a'))
        (hW.unionEquiv k r Y Y' z' w' (b ⊗ₜ b'))).1 =
      hS.spaceUnion k (Sum.elim (Sum.elim Y Y') (Sum.elim X X'))
        (spaceCast k R.surface.closure (colours_left Y Y' X X')
            ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).glue Y z' z X π a b).1 ⊗ₜ
          spaceCast k R'.surface.closure (colours_right Y Y' X X')
            ((hR'.glued.{s} hG₁' hG₂' hjP' k r hdual).glue Y' w' w X' π' a' b').1) := by
  have hu := hU.isBandedUnion hW h₁ h₂ h₃ h₄
  have hP : IsDisjointUnion (hG.partClosure hGG₁ hGG₂ hJP) (hR.partClosure hG₁ hG₂ hjP)
      (hR'.partClosure hG₁' hG₂' hjP') F F' (baseDisc leftLetter Sum.inl)
      (baseDisc rightLetter Sum.inr) :=
    hu.isDisjointUnion hS (marked_of_isPart hS.left) (marked_of_isPart hS.right) _ _ _
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  refine Glued.coe_glue_union_of_ins k r (hG.glued hGG₁ hGG₂ hJP k r hdual)
    (hR.glued hG₁ hG₂ hjP k r hdual) (hR'.glued hG₁' hG₂' hjP' k r hdual) hU hW hS hP
    (funext h₂) (funext h₁) (funext h₄) (funext h₃) ?_ ?_ ?_ ?_ Y Y' z' z w' w X X' π π' ?_ ?_ ?_
    a b a' b'
  · exact funext fun c => by rcases c with c | c <;> rfl
  · exact funext fun c => by rcases c with c | c <;> rfl
  · exact funext fun c => by rcases c with c | c <;> rfl
  · exact funext fun c => by rcases c with c | c <;> rfl
  · exact funext fun c => by rcases c with (c | c) | ⟨c, _ | _⟩ <;> rfl
  · exact funext fun c => by rcases c with (c | c) | ⟨c, _ | _⟩ <;> rfl
  intro p q
  apply hu.insertion_spaceUnion_of_eq k r hS (marked_of_isPart hS.left) (marked_of_isPart hS.right)
    (hG.banded_inSuccessor hGG₁ hGG₂ hJP) (B.sum B').letter_mark
    (hR.banded_inSuccessor hG₁ hG₂ hjP) B.letter_mark
    (hR'.banded_inSuccessor hG₁' hG₂' hjP') B'.letter_mark
  exacts [hdual, fun _ => HEq.rfl, fun _ => HEq.rfl]

end Piece.IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces

end
