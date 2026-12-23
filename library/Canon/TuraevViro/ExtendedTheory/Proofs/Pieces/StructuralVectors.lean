/-
The vectors of moved units on the sentences of structure symbols.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel

/-!
# Moved units

A unit vector on a cylinder of each word moves to the cylinder of every diffeomorphism with a
correspondence, and from there to the piece of each sentence of structure symbols.  A structure
symbol of 2-cells between such sentences carries one moved unit to the other.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.UnitVectors`: a cylinder piece and a vector for each
  word and colouring.
* `UnitVectors.moved`, `PieceChoice.structuralVec`: the moved units.

## Main results

* `PieceChoice.act_structuralVec`: **word symbols carry moved units to moved units.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}

/-- A piece of the cylinder of each word with a vector at each colouring. -/
structure UnitVectors (A₀ : MarkedCurve circle)
    (r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
    (κ : CircleColours k C) where
  /-- The pieces. -/
  piece : ∀ w : FreeMonoidalCategory PUnit.{1},
    Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w))
  /-- The vectors. -/
  vec : ∀ (w : FreeMonoidalCategory PUnit.{1}) (X : WordColour κ.Colour w),
    colourSpace r κ (piece w) X X

variable {A₀ : MarkedCurve circle} {κ : CircleColours k C} (U : UnitVectors A₀ r κ)
  {a b : FreeMonoidalCategory PUnit.{1}}

namespace UnitVectors

variable (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
  (hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))

/-- The cylinder piece moved along a diffeomorphism. -/
def movedPiece : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.ofDiffeo φ.1 φ.2) :=
  (Piece.exists_companion φ hc.some (U.piece a)).choose

/-- The renaming of its vertices. -/
def movedVertices : Fin (U.piece a).surface.triangulation.numVertices ≃
    Fin (U.movedPiece φ hc).surface.triangulation.numVertices :=
  (Piece.exists_companion φ hc.some (U.piece a)).choose_spec.choose

theorem isRelabelling_movedPiece :
    IsRelabelling (U.piece a).surface.closure (U.movedPiece φ hc).surface.closure
      (U.movedVertices φ hc) (hc.some.letters.sumCongr (Equiv.refl _)) :=
  (Piece.exists_companion φ hc.some (U.piece a)).choose_spec.choose_spec.1

/-- The renaming keeps the simplices. -/
theorem mem_faces_movedPiece (s : Finset (Fin (U.piece a).surface.triangulation.numVertices)) :
    s.image (U.movedVertices φ hc) ∈ (U.movedPiece φ hc).surface.triangulation.faces ↔
      s ∈ (U.piece a).surface.triangulation.faces :=
  (Piece.exists_companion φ hc.some (U.piece a)).choose_spec.choose_spec.2.1 s

/-- The renaming keeps the points. -/
theorem point_movedPiece (x : (U.piece a).surface.triangulation.complex.stdRealization)
    (x' : (U.movedPiece φ hc).surface.triangulation.complex.stdRealization)
    (h : ∀ u, (x' : Fin (U.movedPiece φ hc).surface.triangulation.numVertices → ℝ)
        (U.movedVertices φ hc u) =
      (x : Fin (U.piece a).surface.triangulation.numVertices → ℝ) u) :
    (U.movedPiece φ hc).surface.triangulation.toHomeomorph x' =
      (U.piece a).surface.triangulation.toHomeomorph x :=
  (Piece.exists_companion φ hc.some (U.piece a)).choose_spec.choose_spec.2.2 x x' h

/-- **The moved unit**, at colours which the letters carry to each other. -/
def moved {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b}
    (hY : letterColour b Y ∘ hc.some.letters = letterColour (A₀ := A₀) a X) :
    colourSpace r κ (U.movedPiece φ hc) X Y :=
  Piece.moveVector k ⟨r.1, r.2.1⟩ (U.isRelabelling_movedPiece φ hc)
    (congrArg (κ.obj ∘ ·) hY).symm rfl (U.vec a X)

end UnitVectors

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}

namespace PieceChoice

variable (P : PieceChoice A₀ m r κ) (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The letters of the chosen correspondence of a sentence of structure symbols move as the
colours do. -/
theorem letterColour_some (s : BinarySentence G₁ a b) (h : IsStructural s)
    (X : WordColour κ.Colour a) :
    letterColour b (structuralPerm s h X) ∘
        (Nonempty.intro (structuralCorrespondence (A₀ := A₀) s h)).some.letters =
      letterColour a X := by
  rw [MarkedCurve.Correspondence.letters_eq _ (structuralCorrespondence s h) rfl
    (MarkedCurve.injective_point _)]
  exact letterColour_structuralPerm s h X

/-- **The vector of a sentence of structure symbols**: the moved unit, brought to its piece along
the mark of the sentence. -/
def structuralVec (s : BinarySentence G₁ a b) (h : IsStructural s) (X : WordColour κ.Colour a) :
    colourSpace r κ (P.piece s) X (structuralPerm s h X) :=
  (U.movedPiece (structuralTight _ s h) ⟨structuralCorrespondence s h⟩).value k r D (P.piece s)
    _ _ (Class.ofDiffeo (structuralDiffeo _ m s h).symm)
    (U.moved _ _ (letterColour_some s h X))

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  (hD₀ : D.1 ≠ 0) [Unique A₀.Letter]

omit [Unique A₀.Letter] in
include hD₀ in
/-- Moved units along equal diffeomorphisms correspond under the comparison of two marks. -/
theorem value_moved {f g : BordismB (circles a) (circles b)}
    {φ ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
    (h : φ = ψ) (p : CollarDiffeo f (BordismB.ofDiffeo φ.1 φ.2))
    (q : CollarDiffeo g (BordismB.ofDiffeo ψ.1 ψ.2))
    (Pf : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (Pg : Piece (wordCurve A₀ a) (wordCurve A₀ b) g)
    (hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1))
    (hψ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) ψ.1))
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b}
    (hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X)
    (hY' : letterColour b Y ∘ hψ.some.letters = letterColour (A₀ := A₀) a X) :
    Pf.value k r D Pg (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo (p.trans ((companionCast h).trans q.symm)))
        ((U.movedPiece φ hφ).value k r D Pf _ _ (Class.ofDiffeo p.symm) (U.moved φ hφ hY)) =
      (U.movedPiece ψ hψ).value k r D Pg _ _ (Class.ofDiffeo q.symm) (U.moved ψ hψ hY') := by
  subst h
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
  refine LinearMap.congr_fun (congrArg ((U.movedPiece φ hψ).value k r D Pg _ _) ?_) _
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => congrArg q.symm (p.apply_symm_apply x))

include hD₀ in
/-- **A word symbol carries the moved unit of its source to that of its target.** -/
theorem act_structuralVec {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g)
    (hx : IsWordSymbol x) (hf : IsStructural f) (hg : IsStructural g)
    (X : WordColour κ.Colour a) :
    (⟨structuralPerm f hf X,
        (P.system D hD₀ t₂).act (.ofSym x) X _ (P.structuralVec U D f hf X)⟩ :
        Σ Y, (P.system D hD₀ t₂).space g X Y) =
      ⟨structuralPerm g hg X, P.structuralVec U D g hg X⟩ := by
  obtain ⟨h, e⟩ :=
    exists_evalSymbol₂_eq_ofDiffeo (fun _ : PUnit.{1} => circle) m x hx hf hg
  have hlet := MarkedCurve.Correspondence.letters_eq (structuralCorrespondence (A₀ := A₀) f hf)
    (structuralCorrespondence (A₀ := A₀) g hg)
    (by rw [h]) (MarkedCurve.injective_point _)
  have hperm : structuralPerm f hf X = structuralPerm g hg X := by
    refine (letterColourEquiv (A₀ := A₀) κ.Colour b).injective
      ((structuralCorrespondence (A₀ := A₀) f hf).letters.surjective.injective_comp_right ?_)
    refine (letterColour_structuralPerm f hf X).trans ?_
    rw [hlet]
    exact (letterColour_structuralPerm g hg X).symm
  have hY' := letterColour_some (A₀ := A₀) (κ := κ) g hg X
  rw [← hperm] at hY'
  have key := value_moved U D hD₀ h (structuralDiffeo (fun _ : PUnit.{1} => circle) m f hf)
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m g hg) (P.piece f) (P.piece g)
    ⟨structuralCorrespondence f hf⟩ ⟨structuralCorrespondence g hg⟩
    (letterColour_some f hf X) hY'
  have htarget : ∀ (Y : WordColour κ.Colour b) (hY : letterColour b Y ∘
        (Nonempty.intro (structuralCorrespondence (A₀ := A₀) g hg)).some.letters =
          letterColour a X), structuralPerm g hg X = Y →
      (⟨Y, (U.movedPiece (structuralTight _ g hg) ⟨structuralCorrespondence g hg⟩).value k r D
          (P.piece g) _ _ (Class.ofDiffeo (structuralDiffeo _ m g hg).symm) (U.moved _ _ hY)⟩ :
        Σ Y, (P.system D hD₀ t₂).space g X Y) =
        ⟨structuralPerm g hg X, P.structuralVec U D g hg X⟩ := by
    intro Y hY hYg
    subst hYg
    rfl
  refine Eq.trans (congrArg (Sigma.mk (β := fun Y => (P.system D hD₀ t₂).space g X Y)
    (structuralPerm f hf X)) ?_) (htarget _ hY' hperm.symm)
  refine Eq.trans ?_ key
  exact LinearMap.congr_fun (congrArg ((P.piece f).value k r D (P.piece g) _ _) e) _

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
