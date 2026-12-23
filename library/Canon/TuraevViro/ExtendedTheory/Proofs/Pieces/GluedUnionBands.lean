/-
The bands of a piece glued from two unions.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedFamilyUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.PartFree

/-!
# The bands of glued unions

When a piece glued from two unions is the union of two glued pieces, its rims, marks, letters
and successor along the common curve are those of the two.

## Main results

* `Piece.IsUnion.inSuccessor_left`, `inSuccessor_right`: the successor of a union.
* `Piece.IsUnion.isBandedUnion`: **the bands of a glued union.**
-/

open Set Function BordismB DefectTQFT TuraevViro PreAbstractSimplicialComplex
open TuraevViro.Surfaces TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

variable {L L' M M' N N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L}
  {A' : MarkedCurve L'} {B : MarkedCurve M} {B' : MarkedCurve M'} {E : MarkedCurve N}
  {E' : MarkedCurve N'} {f : BordismB L M} {f' : BordismB L' M'} {g : BordismB M N}
  {g' : BordismB M' N'} {h : BordismB L N} {h' : BordismB L' N'}
  {x : BordismB (L.sum L') (N.sum N')}
  {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {P' : Piece A' B' f'}
  {Q' : Piece B' E' g'} {R' : Piece A' E' h'} {G : Piece (A.sum A') (E.sum E') x}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {W : Piece (B.sum B') (E.sum E') (g.sum g')}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices} {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
  {GA : Fin U.T.numVertices → Fin G.T.numVertices} {GR : Fin W.T.numVertices → Fin G.T.numVertices}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}

/-- The successor along the incoming curve of a union, on the first curve. -/
theorem inSuccessor_left (hW : IsUnion W Q Q' l₁ l₂) (u : Fin B.triangulation.numVertices) :
    inlV (Q.inSuccessor u) = W.inSuccessor (inlV u) := by
  obtain ⟨d, hd, he⟩ := Q.free_inSuccessor u
  obtain ⟨e, hef, hee⟩ :=
    exists_free_left hW.isSumSurface.closure W.isCoherent_surface Q.isCoherent_surface hd
  obtain ⟨d', hd', he'⟩ := W.free_inSuccessor (inlV u)
  rw [he, ← hW.inVertex_left, ← hW.inVertex_left] at hee
  obtain rfl := W.isCoherent_surface.freeUnique e d' hef hd' (by rw [hee, he'])
  exact W.isRim_inVertex.strictMono.injective (congrArg Prod.snd (hee.symm.trans he'))

/-- The successor along the incoming curve of a union, on the second curve. -/
theorem inSuccessor_right (hW : IsUnion W Q Q' l₁ l₂) (u : Fin B'.triangulation.numVertices) :
    inrV (Q'.inSuccessor u) = W.inSuccessor (inrV u) := by
  obtain ⟨d, hd, he⟩ := Q'.free_inSuccessor u
  obtain ⟨e, hef, hee⟩ :=
    exists_free_right hW.isSumSurface.closure W.isCoherent_surface Q'.isCoherent_surface hd
  obtain ⟨d', hd', he'⟩ := W.free_inSuccessor (inrV u)
  rw [he, ← hW.inVertex_right, ← hW.inVertex_right] at hee
  obtain rfl := W.isCoherent_surface.freeUnique e d' hef hd' (by rw [hee, he'])
  exact W.isRim_inVertex.strictMono.injective (congrArg Prod.snd (hee.symm.trans he'))

variable {F : Fin R.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}
  {F' : Fin R'.surface.triangulation.numVertices → Fin G.surface.triangulation.numVertices}

open Classical in
/-- **The bands of a glued union** are those of the two glued pieces. -/
theorem isBandedUnion (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
    (h₁ : ∀ x, F (P.surfaceMap R gA x) = U.surfaceMap G GA (i₁ x))
    (h₂ : ∀ y, F (Q.surfaceMap R gR y) = W.surfaceMap G GR (l₁ y))
    (h₃ : ∀ x, F' (P'.surfaceMap R' gA' x) = U.surfaceMap G GA (i₂ x))
    (h₄ : ∀ y, F' (Q'.surfaceMap R' gR' y) = W.surfaceMap G GR (l₂ y)) :
    IsBandedUnion (imageUnion U.complex W.complex (U.surfaceMap G GA) (W.surfaceMap G GR))
      (U.surfaceMap G GA ∘ U.outVertex) (W.surfaceMap G GR ∘ W.inVertex) (B.sum B').letter
      (B.sum B').mark W.inSuccessor
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter B.mark
      Q.inSuccessor
      (imageUnion P'.complex Q'.complex (P'.surfaceMap R' gA') (Q'.surfaceMap R' gR'))
      (P'.surfaceMap R' gA' ∘ P'.outVertex) (Q'.surfaceMap R' gR' ∘ Q'.inVertex) B'.letter B'.mark
      Q'.inSuccessor F F' inlV inrV Sum.inl Sum.inr where
  part s := by
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases (hU.isSumSurface.triangulation.faces_iff t).1 ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inl ⟨a.image _, Or.inl ⟨a, ha, rfl⟩, by
            rw [Finset.image_image, Finset.image_image]
            exact Finset.image_congr fun x _ => h₁ x⟩
        · exact Or.inr ⟨a.image _, Or.inl ⟨a, ha, rfl⟩, by
            rw [Finset.image_image, Finset.image_image]
            exact Finset.image_congr fun x _ => h₃ x⟩
      · rcases (hW.isSumSurface.triangulation.faces_iff t).1 ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inl ⟨a.image _, Or.inr ⟨a, ha, rfl⟩, by
            rw [Finset.image_image, Finset.image_image]
            exact Finset.image_congr fun x _ => h₂ x⟩
        · exact Or.inr ⟨a.image _, Or.inr ⟨a, ha, rfl⟩, by
            rw [Finset.image_image, Finset.image_image]
            exact Finset.image_congr fun x _ => h₄ x⟩
    · rintro (⟨t, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩ | ⟨t, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩)
      · exact Or.inl ⟨_, (hU.isSumSurface.triangulation.faces_iff _).2 (Or.inl ⟨a, ha, rfl⟩), by
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (h₁ x).symm⟩
      · exact Or.inr ⟨_, (hW.isSumSurface.triangulation.faces_iff _).2 (Or.inl ⟨a, ha, rfl⟩), by
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (h₂ x).symm⟩
      · exact Or.inl ⟨_, (hU.isSumSurface.triangulation.faces_iff _).2 (Or.inr ⟨a, ha, rfl⟩), by
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (h₃ x).symm⟩
      · exact Or.inr ⟨_, (hW.isSumSurface.triangulation.faces_iff _).2 (Or.inr ⟨a, ha, rfl⟩), by
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => (h₄ x).symm⟩
  cover := exists_inlV_or_inrV
  strictMono_left := strictMono_inlV
  strictMono_right := strictMono_inrV
  gA_left u := (congrArg _ (hU.outVertex_left u)).trans (h₁ _).symm
  gR_left u := (congrArg _ (hW.inVertex_left u)).trans (h₂ _).symm
  gA_right u := (congrArg _ (hU.outVertex_right u)).trans (h₃ _).symm
  gR_right u := (congrArg _ (hW.inVertex_right u)).trans (h₄ _).symm
  col_left u := sumCasesV_inlV (fun v => Sum.inl (B.letter v)) (fun v => Sum.inr (B'.letter v)) u
  col_right u :=
    sumCasesV_inrV (fun v => Sum.inl (B.letter v)) (fun v => Sum.inr (B'.letter v)) u
  nxt_left := hW.inSuccessor_left
  nxt_right := hW.inSuccessor_right
  mk_left _ := rfl
  mk_right _ := rfl
  circles := ⟨fun a b e => by rcases a with a | a <;> rcases b with b | b <;> exact e,
    fun c => ⟨c, by rcases c with c | c <;> rfl⟩⟩

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

end
