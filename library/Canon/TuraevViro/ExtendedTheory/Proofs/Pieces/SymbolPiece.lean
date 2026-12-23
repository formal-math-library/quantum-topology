/-
Pieces of the structure symbols of binary words, moved from the pieces of cylinders.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# Pieces of structure symbols

The value of a structure symbol is a cylinder read through a bijection of circles, which is a
correspondence of the marked curves of the two words.  So a piece of the cylinder of a word gives
a piece of the symbol and of its inverse, with the relabelled surface and the letters permuted as
the colours are.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.symbolEquiv`, `symbolCorrespondence`: the bijections.
* `ShortProofs.TuraevViroExtended.Pieces.letterColour`: the colour of each letter.

## Main results

* `letterColour_symbolPerm`: the letters move as the colours do.
* `Piece.exists_symbol`, `Piece.exists_symbolInv`: the pieces of the symbols.
-/

open CategoryTheory CategoryTheory.Bicategory
open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open BordismPresentation.Surfaces (circles)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A correspondence along a bijection turns round. -/
def endIsoSymm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
    {U : TriangulationB Y} {φ : X ≃ Y} (a : EndIso T U φ) : EndIso U T φ.symm where
  e := a.e.symm
  mem_iff s := by
    rw [← a.mem_iff, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  apply y y' h := by
    rw [a.apply y' y fun v => by simpa using (h (a.e v)).symm]
    exact (φ.symm_apply_apply _).symm

variable {A₀ : MarkedCurve circle}

/-- A correspondence of marked curves along a bijection turns round. -/
def MarkedCurve.Correspondence.symm {M M' : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {A' : MarkedCurve M'} {φ : M'.carrier ≃ M.carrier}
    (a : MarkedCurve.Correspondence A' A φ) : MarkedCurve.Correspondence A A' φ.symm where
  ends := endIsoSymm a.ends
  letters := a.letters.symm
  letter_eq v := by
    refine a.letters.injective ((a.letter_eq _).symm.trans ?_)
    rw [Equiv.apply_symm_apply]
    exact congrArg A.letter (a.ends.e.apply_symm_apply v)
  mark_eq j := by
    refine a.ends.e.injective ((a.mark_eq _).symm.trans ?_)
    rw [Equiv.apply_symm_apply]
    exact (a.ends.e.apply_symm_apply _).symm

/-- The bijection of the circles of the two words of a structure symbol. -/
def symbolEquiv : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinaryWord₁.Symbol PUnit.{1} a b →
    (circles a).carrier ≃ (circles b).carrier
  | _, _, .id _ => Equiv.refl _
  | _, _, .assoc a b c => Equiv.sumAssoc (circles a).carrier (circles b).carrier (circles c).carrier
  | _, _, .leftUnitor a =>
      Equiv.emptySum (BordismB.ClosedOrientedManifold.empty 1).carrier (circles a).carrier
  | _, _, .rightUnitor a =>
      (Equiv.sumEmpty (circles a).carrier (BordismB.ClosedOrientedManifold.empty 1).carrier).symm
  | _, _, .braid a b => Equiv.sumComm (circles a).carrier (circles b).carrier

/-- The marked curves of the two words of a structure symbol correspond. -/
def symbolCorrespondence : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
    (x : BinaryWord₁.Symbol PUnit.{1} a b),
    MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) (symbolEquiv x)
  | _, _, .id a => MarkedCurve.Correspondence.refl (wordCurve A₀ a)
  | _, _, .assoc _ _ _ => MarkedCurve.Correspondence.sumAssoc _ _ _
  | _, _, .leftUnitor _ => MarkedCurve.Correspondence.emptySum _
  | _, _, .rightUnitor _ => (MarkedCurve.Correspondence.sumEmpty _).symm
  | _, _, .braid _ _ => MarkedCurve.Correspondence.sumSwap _ _

/-- The colour of each letter of a coloured word. -/
def letterColour {I : Type} :
    ∀ (w : FreeMonoidalCategory PUnit.{1}), WordColour I w → (wordCurve A₀ w).Letter → I
  | .of _, X => fun _ => X
  | .unit, _ => fun j => PEmpty.elim j
  | .tensor a b, X => Sum.elim (letterColour a X.1) (letterColour b X.2)

/-- The letters move along a structure symbol as the colours do. -/
theorem letterColour_symbolPerm {I : Type} {a b : FreeMonoidalCategory PUnit.{1}}
    (x : BinaryWord₁.Symbol PUnit.{1} a b) (X : WordColour I a) :
    letterColour (A₀ := A₀) b (symbolPerm x X) ∘ (symbolCorrespondence x).letters =
      letterColour a X := by
  cases x
  · rfl
  · funext j
    rcases j with (j | j) | j <;> rfl
  · funext j
    rcases j with j | j
    · exact PEmpty.elim j
    · rfl
  · funext j
    rfl
  · funext j
    rcases j with j | j <;> rfl

namespace Piece

variable {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)

/-- **A piece of a structure symbol** from a piece of the cylinder of its source. -/
theorem exists_symbol (P : Piece (wordCurve A₀ a) (wordCurve A₀ a) (BordismB.cylinder (circles a))) :
    ∃ (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b)
        ((BordismBicat 1).evalSymbolHom (fun _ : PUnit.{1} => circle) x))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure P'.surface.closure τ
        ((symbolCorrespondence x).letters.sumCongr (Equiv.refl _)) := by
  have key : ∀ (f' : BordismB (circles a) (circles b))
      (h : (BordismB.cylinder (circles a)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f'.carrier)
      (_ : (BordismB.cylinder (circles a)).orientation.Preserves f'.orientation h)
      (_ : ∀ z, h ((BordismB.cylinder (circles a)).inEnd z) = f'.inEnd z)
      (_ : ∀ z, h ((BordismB.cylinder (circles a)).outEnd ((symbolEquiv x).symm z)) = f'.outEnd z),
      ∃ (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b) f')
        (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
        IsRelabelling P.surface.closure P'.surface.closure τ
          ((symbolCorrespondence x).letters.sumCongr (Equiv.refl _)) := by
    intro f' h ho hin hout
    obtain ⟨P', τ, hτ, -⟩ := P.exists_transport h ho (MarkedCurve.Correspondence.refl _)
      (symbolCorrespondence x).symm hin hout
    exact ⟨P', τ, hτ⟩
  cases x with
  | id =>
    exact key _ (Diffeomorph.refl _ _ _) (CollarDiffeo.refl _).preserves
      (fun _ => rfl) (fun _ => rfl)
  | assoc =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | leftUnitor =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | rightUnitor =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | braid =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)

/-- **A piece of the inverse of a structure symbol** from a piece of the cylinder of its
target. -/
theorem exists_symbolInv (P : Piece (wordCurve A₀ b) (wordCurve A₀ b) (BordismB.cylinder (circles b))) :
    ∃ (P' : Piece (wordCurve A₀ b) (wordCurve A₀ a)
        ((BordismBicat 1).evalSymbolInv (fun _ : PUnit.{1} => circle) (fun _ => 𝟙 _) x))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure P'.surface.closure τ
        ((symbolCorrespondence x).letters.symm.sumCongr (Equiv.refl _)) := by
  have key : ∀ (f' : BordismB (circles b) (circles a))
      (h : (BordismB.cylinder (circles b)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f'.carrier)
      (_ : (BordismB.cylinder (circles b)).orientation.Preserves f'.orientation h)
      (_ : ∀ z, h ((BordismB.cylinder (circles b)).inEnd z) = f'.inEnd z)
      (_ : ∀ z, h ((BordismB.cylinder (circles b)).outEnd (symbolEquiv x z)) = f'.outEnd z),
      ∃ (P' : Piece (wordCurve A₀ b) (wordCurve A₀ a) f')
        (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
        IsRelabelling P.surface.closure P'.surface.closure τ
          ((symbolCorrespondence x).letters.symm.sumCongr (Equiv.refl _)) := by
    intro f' h ho hin hout
    obtain ⟨P', τ, hτ, -⟩ := P.exists_transport h ho (MarkedCurve.Correspondence.refl _)
      (symbolCorrespondence x) hin hout
    exact ⟨P', τ, hτ⟩
  cases x with
  | id =>
    exact key _ (Diffeomorph.refl _ _ _) (CollarDiffeo.refl _).preserves
      (fun _ => rfl) (fun _ => rfl)
  | assoc =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | leftUnitor =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | rightUnitor =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)
  | braid =>
    exact key _ (Diffeomorph.refl _ _ _)
      (CollarDiffeo.refl (BordismB.cylinder _)).preserves (fun _ => rfl) (fun _ => rfl)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
