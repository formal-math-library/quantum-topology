/-
Pieces of sentences of structure symbols, moved from cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumOfTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.StructuralMarks
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.LetterColours

/-!
# Moved cylinders

The diffeomorphism of a sentence of structure symbols is a correspondence of the marked curves of
its two words, under which the letters move as the colours do.  The correspondence of the letters
is that of the diffeomorphism alone.  So a piece of the cylinder of a word moves along every
diffeomorphism with a correspondence, to a piece of the cylinder of that diffeomorphism.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.structuralCorrespondence`: the correspondence.

## Main results

* `MarkedCurve.Correspondence.letters_eq`: the letters are determined by the bijection.
* `letterColour_structuralPerm`: the letters move as the colours do.
* `Piece.exists_companion`: the moved piece.
-/

open CategoryTheory CategoryTheory.Bicategory
open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {A₀ : MarkedCurve circle}

/-- The letters of a correspondence are determined by its bijection. -/
theorem MarkedCurve.Correspondence.letters_eq {M M' : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {A' : MarkedCurve M'} {φ φ' : M'.carrier → M.carrier}
    (c : MarkedCurve.Correspondence A' A φ) (c' : MarkedCurve.Correspondence A' A φ')
    (h : φ = φ') (hinj : Injective A.point) : c.letters = c'.letters := by
  refine Equiv.ext fun j => hinj ?_
  have key : ∀ {ψ : M'.carrier → M.carrier} (d : MarkedCurve.Correspondence A' A ψ),
      ψ (A'.point j) = A.point (d.letters j) := fun d =>
    eq_of_endIso d.ends (A'.simplex_mark j)
      ((congrArg (fun v => A.triangulation.simplex {v}) (d.mark_eq j)).symm.trans
        (A.simplex_mark _))
  rw [← key c, ← key c', h]

/-- The marked points of different letters differ. -/
theorem MarkedCurve.injective_point {M : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve M) :
    Injective A.point := by
  intro i j h
  have hm : A.mark i = A.mark j := ShortProofs.TuraevViro.vertex_eq_of_simplex_singleton
    ((A.simplex_mark i).trans (congrArg (fun z : M.carrier => ({z} : Set M.carrier)) h))
    (A.simplex_mark j)
  rw [← A.letter_mark i, hm, A.letter_mark]

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}

/-- **The correspondence of the marked curves of a sentence of structure symbols.** -/
def structuralCorrespondence : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
    (h : IsStructural s), MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b)
      (structuralTight (fun _ : PUnit.{1} => circle) s h).1
  | _, _, .word (.gen _), h => False.elim h
  | _, _, .word (.sym (.id _)), _ => symbolCorrespondence (.id _)
  | _, _, .word (.sym (.assoc _ _ _)), _ => symbolCorrespondence (.assoc _ _ _)
  | _, _, .word (.sym (.leftUnitor _)), _ => symbolCorrespondence (.leftUnitor _)
  | _, _, .word (.sym (.rightUnitor _)), _ => symbolCorrespondence (.rightUnitor _)
  | _, _, .word (.sym (.braid _ _)), _ => symbolCorrespondence (.braid _ _)
  | _, _, .word (.symInv (.id _)), _ => (symbolCorrespondence (.id _)).symm
  | _, _, .word (.symInv (.assoc _ _ _)), _ => (symbolCorrespondence (.assoc _ _ _)).symm
  | _, _, .word (.symInv (.leftUnitor _)), _ => (symbolCorrespondence (.leftUnitor _)).symm
  | _, _, .word (.symInv (.rightUnitor _)), _ => (symbolCorrespondence (.rightUnitor _)).symm
  | _, _, .word (.symInv (.braid _ _)), _ => (symbolCorrespondence (.braid _ _)).symm
  | _, _, .comp f g, h =>
    (structuralCorrespondence g h.2).trans (structuralCorrespondence f h.1)
  | _, _, .tensor f g, h =>
    (structuralCorrespondence f h.1).sum (structuralCorrespondence g h.2)

/-- **The letters move as the colours do.** -/
theorem letterColour_structuralPerm {I : Type} : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
    (s : BinarySentence G₁ a b) (h : IsStructural s) (X : WordColour I a),
    letterColour (A₀ := A₀) b (structuralPerm s h X) ∘
        (structuralCorrespondence (A₀ := A₀) s h).letters = letterColour a X
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym x), _, X => by
    cases x <;> exact letterColour_symbolPerm _ X
  | _, _, .word (.symInv x), _, Y => by
    have key : ∀ {a b} (y : BinaryWord₁.Symbol PUnit.{1} a b) (Y : WordColour I b),
        letterColour (A₀ := A₀) a ((symbolPerm y).symm Y) ∘
          (symbolCorrespondence (A₀ := A₀) y).letters.symm = letterColour b Y := fun y Y => by
      have e := letterColour_symbolPerm (A₀ := A₀) y ((symbolPerm y).symm Y)
      rw [Equiv.apply_symm_apply] at e
      rw [← e, comp_assoc, Equiv.self_comp_symm, comp_id]
    cases x <;> exact key _ Y
  | _, _, .comp f g, h, X => by
    show letterColour _ (structuralPerm f h.1 (structuralPerm g h.2 X)) ∘
      ((structuralCorrespondence (A₀ := A₀) g h.2).letters.trans
        (structuralCorrespondence (A₀ := A₀) f h.1).letters) = _
    rw [Equiv.coe_trans, ← comp_assoc, letterColour_structuralPerm f,
      letterColour_structuralPerm g]
  | _, _, .tensor f g, h, X => by
    funext j
    rcases j with j | j
    · exact congrFun (letterColour_structuralPerm f h.1 X.1) j
    · exact congrFun (letterColour_structuralPerm g h.2 X.2) j

variable {a b : FreeMonoidalCategory PUnit.{1}}

/-- **A cylinder moved along a diffeomorphism with a correspondence.** -/
theorem Piece.exists_companion
    (φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
    (c : MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1)
    (P : Piece (wordCurve A₀ a) (wordCurve A₀ a) (BordismB.cylinder (circles a))) :
    ∃ (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.ofDiffeo φ.1 φ.2))
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure P'.surface.closure τ
        (c.letters.sumCongr (Equiv.refl _)) ∧
      (∀ s, s.image τ ∈ P'.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      ∀ (x : P.surface.triangulation.complex.stdRealization)
        (x' : P'.surface.triangulation.complex.stdRealization),
        (∀ u, (x' : Fin P'.surface.triangulation.numVertices → ℝ) (τ u) =
          (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
        P'.surface.triangulation.toHomeomorph x' = P.surface.triangulation.toHomeomorph x := by
  obtain ⟨P', τ, hτ, hfaces, hpt⟩ := P.exists_transport
    (f' := BordismB.ofDiffeo φ.1 φ.2) (Diffeomorph.refl _ _ _)
    (CollarDiffeo.refl (BordismB.cylinder (circles a))).preserves
    (MarkedCurve.Correspondence.refl _) (c.symm (φ := φ.1.toEquiv)) (fun _ => rfl) (fun _ => rfl)
  exact ⟨P', τ, hτ, hfaces, hpt⟩

end ShortProofs.TuraevViroExtended.Pieces

end
