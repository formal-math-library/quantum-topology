/-
Glued states follow the replacement of the first piece.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionReplacement
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Glue

/-!
# Replacing the first of two glued pieces

Two glued pieces differ by a replacement of their first pieces and keep the second one.  When the
bands carry the map of the replacement of the unions of the pieces to that of the glued surfaces,
a glued state is carried to the image of the first state glued with the same state of the second
piece.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Glued.partialMap_glue`: **this rule.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Glued

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {L M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L} {B : MarkedCurve M}
  {E : MarkedCurve N} {f f' : BordismB L M} {g : BordismB M N} {h h' : BordismB L N}
  {P : Piece A B f} {P' : Piece A B f'} {Q : Piece B E g} {R : Piece A E h} {R' : Piece A E h'}
  {mW mM mM₀ : ℕ} {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {K : RelativeComplex P.surface.closure P'.surface.closure LW QW}
  {e : Fin P.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices}
  {e' : Fin P'.surface.triangulation.numVertices → Fin R'.surface.triangulation.numVertices}
  {q : Fin R.surface.triangulation.numVertices → Fin mM}
  {q' : Fin R'.surface.triangulation.numVertices → Fin mM} {g₁ : Fin mW → Fin mM}
  {M₁ : PreAbstractSimplicialComplex (Fin mM)}
  (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R) (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P' Q R')
  {q₀ : Fin G.size → Fin mM₀} {q₀' : Fin G'.size → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)}

/-- **A glued state follows the replacement** of its first piece, the state of the second piece
staying. -/
theorem partialMap_glue
    (hrep : IsReplacement K R.surface.closure R'.surface.closure M₁ e e' q q' g₁)
    (h₀ : IsReplacement K G.closure G'.closure M₀ G.right G'.right q₀ q₀' g₀)
    (hsq : ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ G.ins Z π =
      G'.ins Z π ∘ₗ h₀.partialMap k Z r D)
    (hkept : ∀ x, q₀ (G.left x) = q₀' (G'.left x)) (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) {x : P.space k ⟨r.1, r.2.1⟩ z X}
    {x' : P'.space k ⟨r.1, r.2.1⟩ z X} (hx : K.map k (Sum.elim z X) r D x.1 = x'.1)
    (y : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    hrep.partialMap k (Sum.elim Y X) r D (G.glue Y z' z X π x y).1 =
      (G'.glue Y z' z X π x' y).1 := by
  rw [coe_glue, coe_glue]
  refine (LinearMap.congr_fun (hsq (joinColours Y z' z X) π) _).trans
    (congrArg (G'.ins (joinColours Y z' z X) π) ?_)
  refine (congrArg (h₀.partialMap k _ r D) (G.isUnion.spaceUnion_symm k _ _ _).symm).trans ?_
  refine (LinearMap.congr_fun (h₀.partialMap_comp_spaceUnion k G.isUnion.symm G'.isUnion.symm
    hkept _ r D) _).trans ?_
  refine (congrArg (G'.isUnion.symm.spaceUnion k _) (TensorProduct.map_tmul _ _ _ _)).trans ?_
  refine Eq.trans ?_ (G'.isUnion.spaceUnion_symm k _ _ _)
  exact congrArg (fun t => G'.isUnion.symm.spaceUnion k _ (t ⊗ₜ[k] _))
    ((map_spaceCast k r D K _ _).trans (congrArg (spaceCast k P'.surface.closure _) hx))

end ShortProofs.TuraevViroExtended.Pieces.Glued

end
