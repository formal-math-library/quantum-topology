/-
The value of a whiskered class on glued states.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedReplace
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.WhiskeredPiece

/-!
# The value of a whiskered class on glued states

Two pieces are glued along a prism from different first pieces and one second piece.  When the
bands follow the replacements under which the banded surfaces agree, and the operator of the
cylinder absorbs the identity class, the value of a whiskered class carries a glued state to the
value of the class on the first state, glued with the same second state.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Glued.FollowsReplacements`: the bands follow them.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece.rangeValue_whiskered_glue`: **the
  value.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory BordismB DefectTQFT TensorCat TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces
open ShortProofs.TuraevViro (rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f f' : BordismB M N} {g : BordismB N L} {h h' : BordismB M L}
  {P : Piece A B f} {P' : Piece A B f'} {Q : Piece B E g} {R : Piece A E h} {R' : Piece A E h'}

open Classical in
/-- The bands of two glued pieces intertwine the replacements of their first pieces, at `e` and
`e'`, under which the banded surfaces agree and the second piece, at `i` and `i'`, stays. -/
def Glued.FollowsReplacements (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R)
    (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P' Q R')
    (e : Fin P.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices)
    (e' : Fin P'.surface.triangulation.numVertices → Fin R'.surface.triangulation.numVertices)
    (i : Fin Q.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices)
    (i' : Fin Q.surface.triangulation.numVertices → Fin R'.surface.triangulation.numVertices) :
    Prop :=
  ∀ {mW mM : ℕ} {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
    {K : RelativeComplex P.surface.closure P'.surface.closure LW QW}
    {q : Fin R.surface.triangulation.numVertices → Fin mM}
    {q' : Fin R'.surface.triangulation.numVertices → Fin mM} {g₁ : Fin mW → Fin mM}
    {M₁ : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement K R.surface.closure R'.surface.closure M₁ e e' q q' g₁),
    IsBandedReplacement P.complex P'.complex e e' q q'
      R.complex R.orderings (imageUnion P.complex Q.complex e i)
      (e ∘ P.outVertex) (i ∘ Q.inVertex)
      R'.complex R'.orderings (imageUnion P'.complex Q.complex e' i')
      (e' ∘ P'.outVertex) (i' ∘ Q.inVertex) →
    (∀ y, q (i y) = q' (i' y)) →
    ∃ (mM₀ : ℕ) (M₀ : PreAbstractSimplicialComplex (Fin mM₀)) (q₀ : Fin G.size → Fin mM₀)
      (q₀' : Fin G'.size → Fin mM₀) (g₀ : Fin mW → Fin mM₀)
      (h₀ : IsReplacement K G.closure G'.closure M₀ G.right G'.right q₀ q₀' g₀),
      (∀ x, q₀ (G.left x) = q₀' (G'.left x)) ∧
        ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ G.ins Z π =
          G'.ins Z π ∘ₗ h₀.partialMap k Z r D

variable {jP : f.carrier → h.carrier} {jP' : f'.carrier → h'.carrier}
  {jQ : g.carrier → h.carrier} {jQ' : g.carrier → h'.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {jT' : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
  {l : BordismB (N.sum M.reverse) (L.sum M.reverse)}
  {a₂ : l.carrier → h.bendIn.carrier} {b₂ : l.carrier → h'.bendIn.carrier}
  {zR : g.carrier → l.carrier} {zT : PrismSpace 1 N.carrier → l.carrier}

open Classical in
/-- **The value of a whiskered class on glued states** is the value of the class on the first
state, glued with the second. -/
theorem Piece.IsPrismPiece.rangeValue_whiskered_glue (hD₀ : D.1 ≠ 0)
    (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
    (hR' : Piece.IsPrismPiece R' P' Q jP' jQ' jT' gA' gR')
    (hA : BordismB.IsGluing f.bendIn l h.bendIn jP a₂)
    (hA' : BordismB.IsGluing f'.bendIn l h'.bendIn jP' b₂) (hQ : jQ = a₂ ∘ zR)
    (hQ' : jQ' = b₂ ∘ zR) (hT : jT = a₂ ∘ zT) (hT' : jT' = b₂ ∘ zT)
    (hcover : ∀ w, w ∈ range zR ∨ w ∈ range zT)
    (hid : ∀ {X₀ : TwoBordism h.bendIn h.bendIn}, Class.mk X₀ = Class.id h.bendIn →
      ∀ (Z : CobordismTriangulation X₀ R.surface R.surface)
        (Y : (E.sum A.reverse).Letter → Center C),
        R.surface.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ Z.relative.map k Y r D =
          R.surface.closure.projector k Y ⟨r.1, r.2.1⟩)
    (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R) (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P' Q R')
    (hG : G.FollowsReplacements r D G' (P.surfaceMap R gA) (P'.surfaceMap R' gA')
      (Q.surfaceMap R gR) (Q.surfaceMap R' gR'))
    {η : Class f.bendIn f'.bendIn} {W : TwoBordism f.bendIn f'.bendIn} (hW : Class.mk W = η)
    (K : CobordismTriangulation W P.surface P'.surface) {X : TwoBordism h.bendIn h'.bendIn}
    (hX : Class.mk X = Class.hcomp hA hA' η (Class.id l))
    (K' : CobordismTriangulation X R.surface R'.surface) (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (Xc : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k ⟨r.1, r.2.1⟩ z Xc)
    (y : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    rangeValue k r D K' (Sum.elim Y Xc) (G.glue Y z' z Xc π x y) =
      G'.glue Y z' z Xc π (rangeValue k r D K (Sum.elim z Xc) x) y := by
  obtain ⟨X₀, Z, X₁, K₁, h₀, h₁, mM, Mc, q, q', g₁, hrep, hmap, hkept, hband⟩ :=
    hR.exists_whiskered (k := k) r D hR' hA hA' hQ hQ' hT hT' hcover hW K
  obtain ⟨mM₀, M₀, q₀, q₀', g₀, hrep₀, hkept₀, hsq⟩ := hG hrep hband hkept
  refine (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀
    (hX.trans h₁.symm) K' K₁) _).trans ?_
  have hdim := categoryDim_ne_zero k D.2 hD₀
  refine Subtype.ext ?_
  -- the cylinder keeps the glued state
  have hZ : Z.relative.map k (Sum.elim Y Xc) r D (G.glue Y z' z Xc π x y).1 =
      (G.glue Y z' z Xc π x y).1 := by
    have hv := (mem_range_projector_iff k R.surface.closure _ hdim _ _).1
      (G.glue Y z' z Xc π x y).2
    refine Eq.trans ?_ hv
    refine Eq.trans ?_ (LinearMap.congr_fun (hid h₀ Z (Sum.elim Y Xc)) _)
    refine Eq.trans ?_
      (LinearMap.congr_fun (projector_comp_map k Z.relative (Sum.elim Y Xc) r D hD₀) _).symm
    exact congrArg _ hv.symm
  -- the value of the class is its map
  have hx : K.relative.map k (Sum.elim z Xc) r D x.1 =
      (rangeValue k r D K (Sum.elim z Xc) x).1 := by
    refine Eq.symm ?_
    show P'.surface.closure.projector k _ ⟨r.1, r.2.1⟩ (K.relative.map k _ r D x.1) = _
    refine (LinearMap.congr_fun (projector_comp_map k K.relative _ r D hD₀) _).trans ?_
    exact congrArg _ ((mem_range_projector_iff k P.surface.closure _ hdim _ _).1 x.2)
  show R'.surface.closure.projector k _ ⟨r.1, r.2.1⟩ (K₁.relative.map k _ r D _) = _
  refine (congrArg _ ((LinearMap.congr_fun (hmap (Sum.elim Y Xc)) _).trans
    ((congrArg (hrep.partialMap k (Sum.elim Y Xc) r D) hZ).trans
      (G.partialMap_glue r D G' hrep hrep₀ hsq hkept₀ Y z' z Xc π hx y)))).trans ?_
  exact (mem_range_projector_iff k R'.surface.closure _ hdim _ _).1
    (G'.glue Y z' z Xc π (rangeValue k r D K (Sum.elim z Xc) x) y).2

end ShortProofs.TuraevViroExtended.Pieces

end
