/-
Values of isomorphisms on glued vectors of moved pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedDirections
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedEnds
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved

/-!
# Values on glued moved vectors

Two glued bordisms and two further bordisms correspond along diffeomorphisms over the same
diffeomorphisms of the ends, and isomorphisms to the latter commute with them.  Then the value
on the glued vector of moved vectors is the moved value on the glued vector.

## Main results

* `Piece.IsPrismPiece.value_glue_moved`: **values on glued moved vectors are moved values.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

open TwoBordism (Class)
open BordismB.ClosedOrientedManifold (OrientedDiffeo)

variable {M N L M₁ N₁ L₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {E : MarkedCurve L} {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁}
  {E₁ : MarkedCurve L₁} {f : BordismB M N} {g : BordismB N L} {h h' : BordismB M L}
  {f₁ : BordismB M₁ N₁} {g₁ : BordismB N₁ L₁} {h₁ h₁' : BordismB M₁ L₁}
  {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {T : Piece A E h'}
  {P₁ : Piece A₁ B₁ f₁} {Q₁ : Piece B₁ E₁ g₁} {R₁ : Piece A₁ E₁ h₁} {T₁ : Piece A₁ E₁ h₁'}
  {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {jP₁ : f₁.carrier → h₁.carrier} {jQ₁ : g₁.carrier → h₁.carrier}
  {jT₁ : PrismSpace 1 N₁.carrier → h₁.carrier}
  {gA₁ : Fin P₁.T.numVertices → Fin R₁.T.numVertices}
  {gR₁ : Fin Q₁.T.numVertices → Fin R₁.T.numVertices}
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  {y₁ : BordismB M₁ N₁} {k₁ : f₁.carrier → y₁.carrier}
  {k₂ : (BordismB.cylinder N₁).carrier → y₁.carrier} {l₁ : y₁.carrier → h₁.carrier}
  {σP : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {σQ : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {σT : Fin T.surface.triangulation.numVertices ≃ Fin T₁.surface.triangulation.numVertices}
  {φA : OrientedDiffeo M M₁} {φE : OrientedDiffeo L L₁} {φB : N.carrier → N₁.carrier}
  {φP : f.carrier → f₁.carrier} {φQ : g.carrier → g₁.carrier}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

set_option maxRecDepth 4000 in
/-- **Values on glued moved vectors are moved values.**  The parts move over `φP`, `φQ` and one
order-keeping correspondence of the middle curves, the glued bordisms by `Φ` and the targets by
`p`, both over `φA` and `φE`, and the isomorphisms `q`, `q₁` to the targets commute with them. -/
theorem value_glue_moved (hD₀ : D.1 ≠ 0) (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hR₁ : IsPrismPiece R₁ P₁ Q₁ jP₁ jQ₁ jT₁ gA₁ gR₁)
    (hK₁ : BordismB.IsGluing f₁ (BordismB.cylinder N₁) y₁ k₁ k₂)
    (hK₂ : BordismB.IsGluing y₁ g₁ h₁ l₁ jQ₁) (hjP₁ : jP₁ = l₁ ∘ k₁)
    (cA : MarkedCurve.Correspondence A A₁ φA.1) (hA : cA.KeepsOrder)
    (cB : MarkedCurve.Correspondence B B₁ φB) (hB : cB.KeepsOrder)
    (cE : MarkedCurve.Correspondence E E₁ φE.1) (hE : cE.KeepsOrder)
    (RP : IsRelabelling P.surface.closure P₁.surface.closure σP
      (cB.letters.sumCongr cA.letters))
    (hPfaces : ∀ s, s.image σP ∈ P₁.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hPpt : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σP u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph x' = φP (P.surface.triangulation.toHomeomorph x))
    (hPout : ∀ b, φP (f.outEnd b) = f₁.outEnd (φB b))
    (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ
      (cE.letters.sumCongr cB.letters))
    (hQfaces : ∀ s, s.image σQ ∈ Q₁.surface.triangulation.faces ↔
      s ∈ Q.surface.triangulation.faces)
    (hQpt : ∀ (x : Q.surface.triangulation.complex.stdRealization)
      (x' : Q₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Q₁.surface.triangulation.numVertices → ℝ) (σQ u) =
        (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
      Q₁.surface.triangulation.toHomeomorph x' = φQ (Q.surface.triangulation.toHomeomorph x))
    (hQin : ∀ b, φQ (g.inEnd b) = g₁.inEnd (φB b))
    (RT : IsRelabelling T.surface.closure T₁.surface.closure σT
      (cE.letters.sumCongr cA.letters))
    (hTfaces : ∀ s, s.image σT ∈ T₁.surface.triangulation.faces ↔
      s ∈ T.surface.triangulation.faces)
    (p : h'.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ h₁'.carrier) (hp : BordismB.IsOver φA.1 φE.1 p)
    (hTpt : ∀ (x : T.surface.triangulation.complex.stdRealization)
      (x' : T₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin T₁.surface.triangulation.numVertices → ℝ) (σT u) =
        (x : Fin T.surface.triangulation.numVertices → ℝ) u) →
      T₁.surface.triangulation.toHomeomorph x' = p (T.surface.triangulation.toHomeomorph x))
    (Φ : h.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ h₁.carrier) (hΦ : BordismB.IsOver φA.1 φE.1 Φ)
    (hΦP : ∀ a, Φ (jP a) = jP₁ (φP a)) (hΦQ : ∀ a, Φ (jQ a) = jQ₁ (φQ a))
    (hΦT : ∀ t b, Φ (jT (toPrismSpace 1 N.carrier (t, b))) =
      jT₁ (toPrismSpace 1 N₁.carrier (t, φB b)))
    (q : CollarDiffeo h h') (q₁ : CollarDiffeo h₁ h₁') (hq : ∀ x, q₁ (Φ x) = p (q x))
    {Y : E.Letter → Center C} {z' z : B.Letter → Center C} {X : A.Letter → Center C}
    {Y₁ : E₁.Letter → Center C} {w' w : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
    (hY : Y = Y₁ ∘ cE.letters) (hz' : z' = w' ∘ cB.letters) (hz : z = w ∘ cB.letters)
    (hX : X = X₁ ∘ cA.letters) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (cB.letters b)))
    (a : P.space k ⟨r.1, r.2.1⟩ z X) (b : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R₁.value k r D T₁ Y₁ X₁ (Class.ofDiffeo q₁)
        ((hR₁.glued.{s} hK₁ hK₂ hjP₁ k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y₁ w' w X₁ π₁
          (moveVector k ⟨r.1, r.2.1⟩ RP hz hX a) (moveVector k ⟨r.1, r.2.1⟩ RQ hY hz' b)) =
      moveVector k ⟨r.1, r.2.1⟩ RT hY hX
        (R.value k r D T Y X (Class.ofDiffeo q)
          ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b)) := by
  obtain ⟨ρ, S, hfaces, hpt, -, -, hmove⟩ := hR.exists_moved.{s} k ⟨r.1, r.2.1⟩ r.2.2.1
    hG₁ hG₂ hjP hR₁ hK₁ hK₂ hjP₁ cB hB RP hPfaces hPpt RQ hQfaces hQpt
    (moved_outVertex hPpt cB hPout) (moved_inVertex hQpt cB hQin) Φ hΦ.1 hΦP hΦQ hΦT
  rw [← hmove hY hz' hz hX π π₁ hπ a b]
  exact value_moveVector k r D hΦ hp S hfaces hpt RT hTfaces hTpt
    (lt_iff_of_monotone hpt cA cE hΦ.map_inEnd hΦ.map_outEnd hA hE) hD₀ q q₁ hq hY hX _

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

end
