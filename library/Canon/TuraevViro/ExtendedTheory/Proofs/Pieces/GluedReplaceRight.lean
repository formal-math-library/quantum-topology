/-
Glued states follow the replacement of the second piece.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedReplace

/-!
# Replacing the second of two glued pieces

Two prism pieces with one first piece have their second pieces' successors equal, as both are
read backwards on the outgoing curve of the first.  So their canonical glued pieces follow the
replacements of the second piece under which the banded surfaces agree, and a glued state is
carried to the first state glued with the image of the second.

## Main results

* `Piece.IsPrismPiece.full_right`: the second piece is a full subcomplex.
* `Piece.IsPrismPiece.inSuccessor_eq`: one successor.
* `Piece.IsPrismPiece.exists_glued_square_right`: **the square of a replacement.**
* `Glued.partialMap_glue_right`: **the rule on glued states.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open AbstractSimplicialComplex TriangulationB
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open ShortProofs.TuraevViro (bandVertex)
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g g' : BordismB N L} {h h' : BordismB M L}
  {P : Piece A B f} {Q : Piece B E g} {Q' : Piece B E g'} {R : Piece A E h} {R' : Piece A E h'}
  {jP : f.carrier → h.carrier} {jP' : f.carrier → h'.carrier} {jQ : g.carrier → h.carrier}
  {jQ' : g'.carrier → h'.carrier} {jT : PrismSpace 1 N.carrier → h.carrier}
  {jT' : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}

namespace Piece.IsPrismPiece

variable (hR : IsPrismPiece R P Q jP jQ jT gA gR) (hR' : IsPrismPiece R' P Q' jP' jQ' jT' gA' gR')
  {y y' : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
  {i₁' : f.carrier → y'.carrier} {i₂' : (BordismB.cylinder N).carrier → y'.carrier}
  {j₁' : y'.carrier → h'.carrier}
  (hG₁' : BordismB.IsGluing f (BordismB.cylinder N) y' i₁' i₂')
  (hG₂' : BordismB.IsGluing y' g' h' j₁' jQ') (hjP' : jP' = j₁' ∘ i₁')

open Classical in
include hR in
/-- A simplex on the vertices of the second piece is one of that piece. -/
theorem full_right (u : Finset (Fin Q.surface.triangulation.numVertices))
    (hu : u.image (Q.surfaceMap R gR) ∈ R.surface.triangulation.faces) :
    u ∈ Q.surface.triangulation.faces := by
  have hp := hR.isPrismGlued
  have hne : ∀ x y, Q.surfaceMap R gR y ≠ P.surfaceMap R gA x := fun x y => (hp.lt x y).ne
  rcases (hp.faces_iff _).1 hu with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · obtain ⟨x, hx⟩ := P.surface.triangulation.nonempty_of_mem t ht
    obtain ⟨y, -, hy⟩ :=
      Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem (P.surfaceMap R gA) hx))
    exact absurd hy (hne x y)
  · exact Finset.image_injective hp.strictMono_right.injective he ▸ ht
  · have hhigh : ∀ x ∈ t,
        bandVertex (P.surfaceMap R gA) (Q.surfaceMap R gR) P.outVertex Q.inVertex x =
          Q.surfaceMap R gR (Q.inVertex (prismProj _ x)) := fun x hx => by
      induction x using Fin.addCases with
      | left z =>
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem _ hx))
        rw [bandVertex, Fin.addCases_left] at hy
        exact absurd hy (hne (P.outVertex z) y)
      | right z => rw [bandVertex, Fin.addCases_right, prismProj_natAdd]; rfl
    have hu' : u = (t.image (prismProj _)).image Q.inVertex :=
      Finset.image_injective hp.strictMono_right.injective (he.symm.trans (by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x hx => hhigh x hx))
    exact hu' ▸ (Q.isRim_inVertex.mem_iff _).2 ht.1

open Classical in
include hR hG₁ hG₂ hjP in
/-- The free sides of the first piece on the middle curve go backwards. -/
theorem free_outVertex (u : Fin B.triangulation.numVertices) :
    ∃ d : P.complex.Dart, IsFree P.orderings d ∧
      d.1 = (P.outVertex u, P.outVertex (Q.inSuccessor.symm u)) := by
  have hb := hR.banded_inSuccessor hG₁ hG₂ hjP
  obtain ⟨d, hd, hd₁⟩ := hb.free_prev (Q.inSuccessor.symm u)
  rw [Equiv.apply_symm_apply] at hd₁
  have hp := hR.isPrismGlued
  rcases d.2.2 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · have hmem : ({P.outVertex u, P.outVertex (Q.inSuccessor.symm u)} : Finset _) ∈
        P.complex.faces := by
      have ht' : t = {P.outVertex u, P.outVertex (Q.inSuccessor.symm u)} :=
        Finset.image_injective hp.strictMono_left.injective (by
          rw [he, hd₁, Finset.image_insert, Finset.image_singleton]; rfl)
      exact ht' ▸ ht
    refine ⟨⟨_, fun e => d.2.1 ?_, hmem⟩, fun c hc => hd (P.surfaceMap R gA c) ?_, rfl⟩
    · rw [hd₁]
      exact congrArg (P.surfaceMap R gA) e
    · rw [hd₁]
      refine ⟨(hR.orderings_of_isGluing hG₁ hG₂ hjP).1 _ _ _ hc,
        Or.inl ⟨_, (P.isCoherent_surface.triangle _ _ _ hc).2.2.2, ?_⟩⟩
      simp
  · obtain ⟨x, hx⟩ := Q.surface.triangulation.nonempty_of_mem t ht
    have hm := he.subset (Finset.mem_image_of_mem (Q.surfaceMap R gR) hx)
    rw [hd₁] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply] at hm
    rcases hm with hm | hm <;> exact absurd hm (hp.lt _ x).ne

open Classical in
include hR hR' hG₁ hG₂ hjP hG₁' hG₂' hjP' in
/-- **One successor**: two second pieces glued onto one first piece follow it alike. -/
theorem inSuccessor_eq : Q'.inSuccessor = Q.inSuccessor :=
  Equiv.symm_bijective.injective (P.isRim_outVertex.successor_unique P.isCoherent_surface
    (hR'.free_outVertex hG₁' hG₂' hjP') (hR.free_outVertex hG₁ hG₂ hjP))

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The square of a replacement** of the second piece of two glued pieces with one first
piece. -/
theorem exists_glued_square_right {mW mM : ℕ}
    {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
    {W : RelativeComplex Q.surface.closure Q'.surface.closure LW QW}
    {q : Fin R.surface.triangulation.numVertices → Fin mM}
    {q' : Fin R'.surface.triangulation.numVertices → Fin mM} {g₀ : Fin mW → Fin mM}
    {Mc : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement W R.surface.closure R'.surface.closure Mc (Q.surfaceMap R gR)
      (Q'.surfaceMap R' gR') q q' g₀)
    (hb : IsBandedReplacement Q.complex Q'.complex (Q.surfaceMap R gR) (Q'.surfaceMap R' gR') q q'
      R.complex R.orderings
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex)
      R'.complex R'.orderings
      (imageUnion P.complex Q'.complex (P.surfaceMap R' gA') (Q'.surfaceMap R' gR'))
      (P.surfaceMap R' gA' ∘ P.outVertex) (Q'.surfaceMap R' gR' ∘ Q'.inVertex)) :
    let G := hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1
    let G' := hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
      (h₀ : IsReplacement W G.closure G'.closure M₀ G.left G'.left q q' g₀),
      ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ G.ins Z π =
        G'.ins Z π ∘ₗ h₀.partialMap k Z r D := by
  -- the second glued piece read with the successor of the first second piece
  have key : ∀ (nxt : Equiv.Perm (Fin B.triangulation.numVertices)), nxt = Q.inSuccessor →
      ∀ hb' : IsBanded R'.complex R'.orderings
          (imageUnion P.complex Q'.complex (P.surfaceMap R' gA') (Q'.surfaceMap R' gR'))
          (partOrientation R'.orderings
            (imageUnion P.complex Q'.complex (P.surfaceMap R' gA') (Q'.surfaceMap R' gR')))
          (P.surfaceMap R' gA' ∘ P.outVertex) (Q'.surfaceMap R' gR' ∘ Q'.inVertex) B.letter nxt,
      ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
        (h₀ : IsReplacement W (hR.partClosure hG₁ hG₂ hjP) (hR'.partClosure hG₁' hG₂' hjP') M₀
          (Q.surfaceMap R gR) (Q'.surfaceMap R' gR') q q' g₀),
        ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ
            (hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).ins Z π =
          hb'.insertion k ⟨r.1, r.2.1⟩ B.letter_mark R'.surface.closure
            (hR'.partClosure hG₁' hG₂' hjP') (fun j => bandShape nxt (B.mark j))
            (fun j => bandOrder nxt (B.mark j))
            (fun j => isShapeOf_bandShape nxt (B.mark j)) Z π ∘ₗ h₀.partialMap k Z r D := by
    rintro nxt rfl hb'
    exact hb.exists_insertion_square k r D (hR.banded_inSuccessor hG₁ hG₂ hjP) hb' B.letter_mark
      R.surface.closure R'.surface.closure (hR.partClosure hG₁ hG₂ hjP)
      (hR'.partClosure hG₁' hG₂' hjP') _ _ _ hrep
  have h₁ := key Q'.inSuccessor (hR.inSuccessor_eq hR' hG₁ hG₂ hjP hG₁' hG₂' hjP')
    (hR'.banded_inSuccessor hG₁' hG₂' hjP')
  obtain ⟨M₀, h₀, hsq⟩ := h₁
  refine ⟨M₀, h₀, fun Z π => ?_⟩
  dsimp only [glued]
  exact hsq Z π

end Piece.IsPrismPiece

namespace Glued

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {mW mM mM₀ : ℕ} {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {K : RelativeComplex Q.surface.closure Q'.surface.closure LW QW}
  {e : Fin Q.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices}
  {e' : Fin Q'.surface.triangulation.numVertices → Fin R'.surface.triangulation.numVertices}
  {q : Fin R.surface.triangulation.numVertices → Fin mM}
  {q' : Fin R'.surface.triangulation.numVertices → Fin mM} {g₁ : Fin mW → Fin mM}
  {M₁ : PreAbstractSimplicialComplex (Fin mM)}
  (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R) (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P Q' R')
  {q₀ : Fin G.size → Fin mM₀} {q₀' : Fin G'.size → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)}

/-- **A glued state follows the replacement** of its second piece, the state of the first piece
staying. -/
theorem partialMap_glue_right
    (hrep : IsReplacement K R.surface.closure R'.surface.closure M₁ e e' q q' g₁)
    (h₀ : IsReplacement K G.closure G'.closure M₀ G.left G'.left q₀ q₀' g₀)
    (hsq : ∀ Z π, hrep.partialMap k (Z ∘ outerDisc A B E) r D ∘ₗ G.ins Z π =
      G'.ins Z π ∘ₗ h₀.partialMap k Z r D)
    (hkept : ∀ x, q₀ (G.right x) = q₀' (G'.right x)) (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k ⟨r.1, r.2.1⟩ z X)
    {w : Q.space k ⟨r.1, r.2.1⟩ Y z'} {w' : Q'.space k ⟨r.1, r.2.1⟩ Y z'}
    (hw : K.map k (Sum.elim Y z') r D w.1 = w'.1) :
    hrep.partialMap k (Sum.elim Y X) r D (G.glue Y z' z X π x w).1 =
      (G'.glue Y z' z X π x w').1 := by
  rw [coe_glue, coe_glue]
  refine (LinearMap.congr_fun (hsq (joinColours Y z' z X) π) _).trans
    (congrArg (G'.ins (joinColours Y z' z X) π) ?_)
  refine (LinearMap.congr_fun (h₀.partialMap_comp_spaceUnion k G.isUnion G'.isUnion
    hkept _ r D) _).trans ?_
  refine (congrArg (G'.isUnion.spaceUnion k _) (TensorProduct.map_tmul _ _ _ _)).trans ?_
  exact congrArg (fun t => G'.isUnion.spaceUnion k _ (t ⊗ₜ[k] _))
    ((map_spaceCast k r D K _ _).trans (congrArg (spaceCast k Q'.surface.closure _) hw))

end Glued

end ShortProofs.TuraevViroExtended.Pieces
