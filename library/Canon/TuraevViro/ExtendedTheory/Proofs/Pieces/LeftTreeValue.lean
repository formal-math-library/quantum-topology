/-
The left seamed tree of pants read in the row of its discs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedTreeBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TreeRows
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueColours

/-!
# The left seamed tree of pants in the row of its discs

A piece of pants and a piece of an annulus side by side are glued to a second piece of pants along
prisms.  A map that reads the tree values of the result, along the spine joined from those of the
three pieces, in the row of the four discs reads a glued vector as the composite of the values of
the parts, with the inner pants on the left.

## Main results

* `Piece.leftTree_row`: **the left seamed tree in the row of its discs.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open Set Function BordismB DefectTQFT TuraevViro PreAbstractSimplicialComplex TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours castPairing)
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {M : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {f : BordismB (M.sum M) M}
  {c : BordismB M M} {g : BordismB ((M.sum M).sum M) M} {P₀ : Piece (A.sum A) A f}
  {P₂ : Piece A A c} {P : Piece ((A.sum A).sum A) (A.sum A) (f.sum c)}
  {L : Piece ((A.sum A).sum A) A g}
  {i₁ : Fin P₀.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {jP : (f.sum c).carrier → g.carrier} {jQ : f.carrier → g.carrier}
  {jT : PrismSpace 1 (M.sum M).carrier → g.carrier}
  {gA : Fin P.T.numVertices → Fin L.T.numVertices} {gR : Fin P₀.T.numVertices → Fin L.T.numVertices}
  {e : BordismB ((M.sum M).sum M) (M.sum M)} {k₁ : (f.sum c).carrier → e.carrier}
  {k₂ : (BordismB.cylinder (M.sum M)).carrier → e.carrier} {j₁ : e.carrier → g.carrier}
  {Γ₀ : Set P₀.complex.OrdEdge} {Γ₂ : Set P₂.complex.OrdEdge} {Γ : Set L.complex.OrdEdge}

open Classical in
/-- **The seamed tree with the inner pants on the left in the row of its discs.** -/
theorem Piece.leftTree_row (hL : Piece.IsPrismPiece L P P₀ jP jQ jT gA gR)
    (hU : Piece.IsUnion P P₀ P₂ i₁ i₂)
    (hG₁ : BordismB.IsGluing (f.sum c) (BordismB.cylinder (M.sum M)) e k₁ k₂)
    (hG₂ : BordismB.IsGluing e f g j₁ jQ) (hjP : jP = j₁ ∘ k₁) {a : A.Letter} (ha : ∀ b, b = a)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (H₀ : IsHangingSpine P₀.surface.closure Γ₀) (H₂ : IsHangingSpine P₂.surface.closure Γ₂)
    {Y Y₁ Y₂ X₂ : A.Letter → Center C} {z' z X₁ : (A.sum A).Letter → Center C}
    {X : ((A.sum A).sum A).Letter → Center C} (hz : Sum.elim Y₁ Y₂ = z) (hX : Sum.elim X₁ X₂ = X)
    {y x x₀ B B' : DrinfeldCenter C} {a₃ : (Y a : DrinfeldCenter C) ≅ y}
    {b₃ : (z' (Sum.inl a) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {c₃ : (z' (Sum.inr a) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {n : ℕ} (hn : n ≠ 0) {Q : Fin 5 → Fin (n + 1) → P₀.complex.Dart}
    {Φ₂ : P₀.space k r Y z' →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((xᘁ : DrinfeldCenter C) ⊗ (x₀ᘁ : DrinfeldCenter C)))}
    (hΦ₂ : IsPantsValue r w P₀.surface.closure (Sum.elim Y z') Γ₀ Q (Sum.inl a)
      (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr a)) a₃ b₃ c₃ Φ₂)
    {aa : (Y₂ a : DrinfeldCenter C) ≅ x₀}
    {qa : (X₂ a : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Q₂ : Fin 3 → List P₂.complex.Dart} {e₀ : P₂.space k r Y₂ X₂} {c₀ : k}
    (he₀ : IsAnnulusValue r w P₂.surface.closure (Sum.elim Y₂ X₂) Γ₂ (Sum.inl a) (Sum.inr a) aa qa
      Q₂ e₀ c₀)
    {ab : (Y₁ a : DrinfeldCenter C) ≅ x} {bb : (X₁ (Sum.inl a) : DrinfeldCenter C) ≅ B}
    {cb : (X₁ (Sum.inr a) : DrinfeldCenter C) ≅ B'} {n' : ℕ}
    {Q' : Fin 5 → Fin (n' + 1) → P₀.complex.Dart}
    {Φ₁ : P₀.space k r Y₁ X₁ →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (B ⊗ B'))}
    (hΦ₁ : IsPantsValue r w P₀.surface.closure (Sum.elim Y₁ X₁) Γ₀ Q' (Sum.inl a)
      (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr a)) ab bb cb Φ₁)
    {π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)}
    (hπA : castPairing (congrFun hz (Sum.inr a)) rfl (π (Sum.inr a)) =
      (show z' (Sum.inr a) ⊗ Y₂ a ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    (hπB : castPairing (congrFun hz (Sum.inl a)) rfl (π (Sum.inl a)) =
      (show z' (Sum.inl a) ⊗ Y₁ a ⟶ 𝟙_ (Center C) from
        (b₃.hom ⊗ₘ ab.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C)))
    -- the spine and a band along it
    (hΓ : IsTwiceJoined L.surface.closure Γ P₂.surface.closure Γ₂ (Sum.inl a)
      (P.surfaceMap L gA ∘ i₂) P₀.surface.closure Γ₀ (Sum.inl a) (P.surfaceMap L gA ∘ i₁)
      P₀.surface.closure Γ₀ (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl a)) (P₀.surfaceMap L gR))
    {Rm : Type} [Finite Rm] {S : BandShape C Rm (A.sum ((A.sum A).sum A).reverse).Letter}
    {j : Rm → L.complex.Dart}
    (h : IsBandIn S L.surface.closure.toMap L.surface.closure.orientation L.surface.closure.base
      (L.surface.closure.colours (Sum.elim Y X)) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C L.surface.closure.orientation L.surface.closure.base)
    {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape} {arcs segs : List (List Rm)}
    (hR : IsSubdividedRim S pair b₀ T arcs [Sum.inl a, Sum.inr (Sum.inl (Sum.inl a)),
      Sum.inr (Sum.inl (Sum.inr a)), Sum.inr (Sum.inr a)] segs)
    (hp : ∀ b, pair b ≠ b → L.surface.closure.toMap.flip (j b) = j (pair b))
    (hb₀ : (j b₀).1 = Prod.map (P₀.surfaceMap L gR) (P₀.surfaceMap L gR) (Q 4 0).1)
    (h₀ : S.colour (Sum.inl a) = Y a)
    (h₁ : S.colour (Sum.inr (Sum.inl (Sum.inl a))) = X₁ (Sum.inl a))
    (h₂ : S.colour (Sum.inr (Sum.inl (Sum.inr a))) = X₁ (Sum.inr a))
    (h₃ : S.colour (Sum.inr (Sum.inr a)) = X₂ a)
    (v : P₀.space k r Y₁ X₁) (u : P₀.space k r Y z') {V : L.space k r Y X}
    (hV : V = (hL.glued.{0} hG₁ hG₂ hjP k r hr).glue Y z' z X π (Piece.rangeCast k
      P.surface.closure r (congrArg₂ Sum.elim hz hX) (hU.unionEquiv k r Y₁ Y₂ X₁ X₂ (v ⊗ₜ e₀))) u) :
    let zS : (A.sum ((A.sum A).sum A).reverse).Letter → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let cs : List (A.sum ((A.sum A).sum A).reverse).Letter :=
      [Sum.inl a, Sum.inr (Sum.inl (Sum.inl a)), Sum.inr (Sum.inl (Sum.inr a)), Sum.inr (Sum.inr a)]
    ∀ (ψ : 𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs.map zS)),
      (∀ (T' : TreeShape) (s t : Rm → Rm) (d : Rm → (A.sum ((A.sum A).sum A).reverse).Letter)
          (q : List Rm),
        (∀ b ∈ q, pair (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q)
          b₀ T' s t d →
        ∀ (F : 𝟙_ C ⟶ (T'.block s (fun b => zS (d b)) b₀).1)
          (e : (T'.leaves s b₀).map (fun b => zS (d b)) = cs.map zS),
        IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q) T'
          (fun g θ => h.bandFunctional hs g θ r.1 w V.1)
          (T'.block s (fun b => zS (d b)) b₀) F →
        (DrinfeldCenter.forget C).map ψ =
          F ≫ ((TreeShape.flatIso s (fun b => zS (d b)) T' b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f) →
      ψ ≫ rowLegs (eqToHom h₀ ≫ a₃.hom) (eqToHom h₁ ≫ bb.hom) (eqToHom h₂ ≫ cb.hom)
          (eqToHom h₃ ≫ qa.hom) =
        ((w ^ (n + ((Q₂ 1).length - 1)) *
            PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
          (w ^ (n + n') * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
          (Φ₂ u ≫ y ◁ (Pieces.bendEquiv k x (B ⊗ B') (Φ₁ v) ▷ (x₀ᘁ : DrinfeldCenter C) ≫
            (α_ B B' (x₀ᘁ : DrinfeldCenter C)).hom)) := by
  subst hV hz hX
  intro zS cs ψ hψ
  have hv₁ : Glued.joinColours (A := (A.sum A).sum A) (B := A.sum A) Y z' (Sum.elim Y₁ Y₂)
      (Sum.elim X₁ X₂) ∘ leftDisc ∘ leftLetter = Sum.elim Y₁ X₁ :=
    funext fun c => by rcases c with c | c <;> rfl
  have hv₂ : Sum.elim Y₂ X₂ = Glued.joinColours (A := (A.sum A).sum A) (B := A.sum A) Y z'
      (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂) ∘ leftDisc ∘ rightLetter :=
    funext fun c => by rcases c with c | c <;> rfl
  obtain ⟨⟨fQ, fP₁, fP₂⟩, -⟩ := hL.exists_seamParts hG₁ hG₂ hjP hU
  have key := fun V hV hψ => ShortProofs.TuraevViroExtended.leftTree_row (r := r) (w := w)
    (hL.banded_inSuccessor hG₁ hG₂ hjP) (A.sum A).letter_mark L.surface.closure
    (hL.partClosure hG₁ hG₂ hjP) (fun j => bandShape P₀.inSuccessor ((A.sum A).mark j))
    (fun j => bandOrder P₀.inSuccessor ((A.sum A).mark j))
    (fun j => isShapeOf_bandShape P₀.inSuccessor ((A.sum A).mark j))
    hdim hr hw (hL.isUnion_partClosure hG₁ hG₂ hjP) hU.isSumSurface.closure.symm
    (jA := Sum.inr a) (jB := Sum.inl a) Sum.inr_ne_inl (fun c => by
      rcases c with c | c
      · exact Or.inr (congrArg Sum.inl (ha c))
      · exact Or.inl (congrArg Sum.inr (ha c)))
    (cU₃ := Sum.inl a) (cL₃ := Sum.inr (Sum.inl a)) (cR₃ := Sum.inr (Sum.inr a))
    (cUa := Sum.inl a) (cLa := Sum.inr a)
    (cUb := Sum.inl a) (cLb := Sum.inr (Sum.inl a)) (cRb := Sum.inr (Sum.inr a))
    (Y := Glued.joinColours (A := (A.sum A).sum A) (B := A.sum A) Y z' (Sum.elim Y₁ Y₂)
      (Sum.elim X₁ X₂)) (π := π)
    rfl rfl rfl rfl (fun u hu => ⟨by
      obtain ⟨q, hq⟩ := hU.outVertex_mem_right hu
      exact ⟨q, congrArg (P.surfaceMap L gA) hq⟩, ⟨P₀.inVertex u, rfl⟩⟩)
    (H₂.isHangingCircle _) (H₀.isHangingCircle _) (H₀.isHangingCircle _) (H₀.isHangingCircle _)
    H₂.isFullSpine H₀.isFullSpine H₀.isFullSpine H₂.isSphereSpine H₀.isSphereSpine H₀.isSphereSpine
    (uU := Sum.inl a) (uL := Sum.inr (Sum.inl (Sum.inl a)))
    (uR := Sum.inr (Sum.inl (Sum.inr a))) (uI := Sum.inr (Sum.inr a)) rfl rfl rfl rfl hn
    (hΦ₂.comp_rangeCast (Glued.joinColours_right Y z' _ _).symm (a' := a₃) (b' := b₃) (c' := c₃)
      HEq.rfl HEq.rfl HEq.rfl)
    (he₀.rangeCast hv₂ (a' := aa) (q' := qa) HEq.rfl HEq.rfl)
    (hΦ₁.comp_rangeCast hv₁ (a' := ab) (b' := bb) (c' := cb) HEq.rfl HEq.rfl HEq.rfl)
    hπA hπB fQ fP₂ fP₁ hΓ h hs hR hp hb₀ h₀ h₁ h₂ h₃
    (Piece.rangeCast k P₀.surface.closure r (Glued.joinColours_right Y z' _ _) u)
    (Piece.rangeCast k P₀.surface.closure r hv₁.symm v) (V := V) hV ψ hψ
  refine (key _ ?_ hψ).trans ?_
  · refine Piece.IsPrismPiece.coe_glued_glue_union.{0} hU hL hG₁ hG₂ hjP hr _ _ _ _ _ ?_ ?_ ?_ _
      _ _
  have hu := Piece.comp_rangeCast_apply (S := P₀.surface.closure) (Glued.joinColours_right
    (A := (A.sum A).sum A) Y z' (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂)).symm (Glued.joinColours_right
    (A := (A.sum A).sum A) Y z' (Sum.elim Y₁ Y₂) (Sum.elim X₁ X₂)) Φ₂ u
  have hv := Piece.comp_rangeCast_apply (S := P₀.surface.closure) hv₁ hv₁.symm Φ₁ v
  exact congrArg₂ (fun a b => _ • (a ≫ y ◁ (Pieces.bendEquiv k x (B ⊗ B') b ▷
    (x₀ᘁ : DrinfeldCenter C) ≫ (α_ B B' (x₀ᘁ : DrinfeldCenter C)).hom))) hu hv

end ShortProofs.TuraevViroExtended.Pieces
