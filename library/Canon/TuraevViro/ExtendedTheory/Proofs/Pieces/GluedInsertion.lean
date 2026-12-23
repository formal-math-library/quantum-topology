/-
The glued piece of two pieces along a prism, with its canonical insertion.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandShape
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertionSquare

/-!
# Glued pieces from prism pieces

A piece glued from two along the prism over their common curve is a glued piece: its part is the
disjoint union of the two surfaces closed by discs, and the bands of all middle letters, by the
plans of their shapes, give the insertion.  Two of them with one second piece intertwine the maps
of the replacements of the first piece under which the banded surfaces agree.

## Main definitions

* `Piece.inSuccessor`: the successor along the incoming curve.
* `Piece.IsPrismPiece.glued`: **the glued piece.**

## Main results

* `Piece.IsPrismPiece.exists_glued_square`: **the square of a replacement.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L}

/-- **The successor along the incoming curve**: the free sides that start on it follow it. -/
def inSuccessor (Q : Piece B E g) : Equiv.Perm (Fin B.triangulation.numVertices) :=
  (Q.isRim_inVertex.exists_successor Q.isCoherent_surface).choose

/-- The free sides follow the successor. -/
theorem free_inSuccessor (Q : Piece B E g) (u : Fin B.triangulation.numVertices) :
    ∃ d : Q.complex.Dart, IsFree Q.orderings d ∧
      d.1 = (Q.inVertex u, Q.inVertex (Q.inSuccessor u)) :=
  (Q.isRim_inVertex.exists_successor Q.isCoherent_surface).choose_spec.1 u

namespace IsPrismPiece

variable {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {jP : f.carrier → h.carrier}
  {jQ : g.carrier → h.carrier} {jT : PrismSpace 1 N.carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)

open Classical in
include hR hG₁ hG₂ hjP in
/-- The glued surface is banded along the middle curve by the successor of the second piece. -/
theorem banded_inSuccessor :
    IsBanded R.complex R.orderings
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (partOrientation R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR)))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter Q.inSuccessor :=
  hR.banded hG₁ hG₂ hjP Q.free_inSuccessor

open Classical in
/-- The part of the glued surface, closed by discs. -/
def partClosure :=
  (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
    (hR.orderings_of_isGluing hG₁ hG₂ hjP).2 (hR.banded_inSuccessor hG₁ hG₂ hjP)).choose

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)

open Classical in
/-- **The glued piece**: the union of the two surfaces with their discs and the bands of all
middle letters by the plans of their shapes. -/
def glued : Glued.{s} k r P Q R where
  size := _
  complex := _
  orient := _
  marked := _
  closure := hR.partClosure hG₁ hG₂ hjP
  left := Q.surfaceMap R gR
  right := P.surfaceMap R gA
  isUnion := (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
    (hR.orderings_of_isGluing hG₁ hG₂ hjP).2 (hR.banded_inSuccessor hG₁ hG₂ hjP)).choose_spec
  ins := (hR.banded_inSuccessor hG₁ hG₂ hjP).insertion k r B.letter_mark R.surface.closure
    (hR.partClosure hG₁ hG₂ hjP) (fun j => bandShape Q.inSuccessor (B.mark j))
    (fun j => bandOrder Q.inSuccessor (B.mark j))
    (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j))
  isInsertion := (hR.banded_inSuccessor hG₁ hG₂ hjP).isInsertion_insertion k r B.letter_mark
    R.surface.closure (hR.partClosure hG₁ hG₂ hjP) _ _ _ hdual

end IsPrismPiece

namespace IsPrismPiece

variable {f' : BordismB M N} {h' : BordismB M L} {P : Piece A B f} {P' : Piece A B f'}
  {Q : Piece B E g} {R : Piece A E h} {R' : Piece A E h'} {jP : f.carrier → h.carrier}
  {jP' : f'.carrier → h'.carrier} {jQ : g.carrier → h.carrier} {jQ' : g.carrier → h'.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {jT' : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
  (hR : IsPrismPiece R P Q jP jQ jT gA gR) (hR' : IsPrismPiece R' P' Q jP' jQ' jT' gA' gR')
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
  {y' : BordismB M N} {i₁' : f'.carrier → y'.carrier}
  {i₂' : (BordismB.cylinder N).carrier → y'.carrier} {j₁' : y'.carrier → h'.carrier}
  (hG₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
  (hG₂' : BordismB.IsGluing y' g h' j₁' jQ') (hjP' : jP' = j₁' ∘ i₁')
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The square of a replacement** of the first piece of two glued pieces with one second piece. -/
theorem exists_glued_square {mW mM : ℕ}
    {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
    {W : RelativeComplex P.surface.closure P'.surface.closure LW QW}
    {q : Fin R.surface.triangulation.numVertices → Fin mM}
    {q' : Fin R'.surface.triangulation.numVertices → Fin mM} {g₀ : Fin mW → Fin mM}
    {Mc : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement W R.surface.closure R'.surface.closure Mc (P.surfaceMap R gA)
      (P'.surfaceMap R' gA') q q' g₀)
    (hb : IsBandedReplacement P.complex P'.complex (P.surfaceMap R gA) (P'.surfaceMap R' gA') q q'
      R.complex R.orderings
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex)
      R'.complex R'.orderings
      (imageUnion P'.complex Q.complex (P'.surfaceMap R' gA') (Q.surfaceMap R' gR'))
      (P'.surfaceMap R' gA' ∘ P'.outVertex) (Q.surfaceMap R' gR' ∘ Q.inVertex)) :
    let G := hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1
    let G' := hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
      (h₀ : IsReplacement W G.closure G'.closure M₀ G.right G'.right q q' g₀),
      ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ G.ins Z π =
        G'.ins Z π ∘ₗ h₀.partialMap k Z r D :=
  hb.exists_insertion_square k r D (hR.banded_inSuccessor hG₁ hG₂ hjP)
    (hR'.banded_inSuccessor hG₁' hG₂' hjP') B.letter_mark R.surface.closure R'.surface.closure
    (hR.partClosure hG₁ hG₂ hjP) (hR'.partClosure hG₁' hG₂' hjP') _ _ _ hrep

end IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces.Piece
