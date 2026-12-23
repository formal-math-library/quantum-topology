import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringTransfer

/-!
# Strings over no point

A Segal space with contractible objects and edges has contractible levels. So in a fibrant diagram
receiving a levelwise weak equivalence from the spaces of strings every space over no point is
contractible.
-/

universe w

open CategoryTheory Simplicial Opposite Limits
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A Segal space with contractible objects and edges has contractible levels. -/
theorem SimplicialSpace.IsSegalSpace.isWeakEquivalence_terminal {Z : SimplicialSpace.{w}}
    (hZ : Z.IsSegalSpace) (h₀ : IsWeakEquivalence (terminal.from (Z.obj (op ⦋0⦌))))
    (h₁ : IsWeakEquivalence (terminal.from (Z.obj (op ⦋1⦌)))) (b : ℕ) :
    IsWeakEquivalence (terminal.from (Z.obj (op ⦋b⦌))) := by
  induction b with
  | zero => exact h₀
  | succ b ih =>
    have := hZ.isKan (op ⦋0⦌)
    have := hZ.isKan (op ⦋1⦌)
    have := hZ.isKan (op ⦋b⦌)
    let T : SSet.{w} := ⊤_ SSet.{w}
    have : IsIso (terminal.from T) := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    have : SSet.KanComplex T := inferInstance
    have hl : IsWeakEquivalence (homotopyFiberProduct.lift (𝟙 T) (𝟙 T) rfl) :=
      isHomotopyPullback_id T rfl
    have hT : IsWeakEquivalence (terminal.from (hofib (𝟙 T) (𝟙 T))) :=
      (IsWeakEquivalence.comp_iff_right hl).1 (by
        rw [Subsingleton.elim (homotopyFiberProduct.lift (𝟙 T) (𝟙 T) rfl ≫ terminal.from _) (𝟙 T)]
        exact IsWeakEquivalence.of_isIso _)
    have hm := isWeakEquivalence_hofibMap
      (f := Z.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)).op)
      (g := Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (f' := 𝟙 T) (g' := 𝟙 T)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) ih h₁ h₀
    have hb : IsWeakEquivalence
        (homotopyFiberProduct.lift (Z.map (SimplicialSpace.frontIncl b 1).op)
          (Z.map (SimplicialSpace.backIncl b 1).op) (Z.map_frontIncl_last b 1)) :=
      hZ.segal b 1
    have := (hb.comp hm).comp hT
    rwa [Subsingleton.elim (_ ≫ terminal.from _) (terminal.from (Z.obj (op ⦋b + 1⦌)))] at this

namespace TensorMoritaDiagram

open MultiSimplicialSpace

variable {P : TensorMoritaDiagram.{w}} {X : GammaSpace.{w} 3} {η : P.stringSpace ⟶ X}

/-- Over no point every space of a fibrant diagram receiving a levelwise weak equivalence from the
spaces of strings is contractible. -/
theorem isWeakEquivalence_terminal_levelZero (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) (k : MultiSimplex 3) :
    IsWeakEquivalence (terminal.from (X.obj (SegalGamma.mk 0, op k))) := by
  let c := k 2
  let w := cellIndex 0 (k 0).len c
  let F : (P.stringSpace.level 0).direction 1 w.2.unop ⟶ (X.directionFamily 1).obj w :=
    { app := fun b ↦
        η.app (SegalGamma.mk 0, op ((directionFunctor 1 w.2.unop).obj b.unop))
      naturality := fun x y u ↦ η.naturality
        (X := (SegalGamma.mk 0, op ((directionFunctor 1 w.2.unop).obj x.unop)))
        (Y := (SegalGamma.mk 0, op ((directionFunctor 1 w.2.unop).obj y.unop)))
        (𝟙 _, ((directionFunctor 1 w.2.unop).map u.unop).op) }
  have hZ : SimplicialSpace.IsSegalSpace ((X.directionFamily 1).obj w) :=
    (h.isSegalSpace_direction 0 w.2.unop).of_levelwise (F := F) (fun _ ↦ hη _)
      fun b ↦ hX.kanComplex_obj (SegalGamma.mk 0, op ((directionFunctor 1 w.2.unop).obj b.unop))
  have hb : ∀ b : ℕ, IsWeakEquivalence (terminal.from (coreNerve.{w}.obj (P.cat 0
      (k 0).len b, op c))) →
      IsWeakEquivalence (terminal.from (((X.directionFamily 1).obj w).obj (op ⦋b⦌))) := fun b hb ↦
    (IsWeakEquivalence.comp_iff_right (hη _ : IsWeakEquivalence (P.columnUnit c η 0 (k 0).len b))).1
      ((Subsingleton.elim (P.columnUnit c η 0 (k 0).len b ≫ terminal.from _)
        (terminal.from (coreNerve.{w}.obj (P.cat 0 (k 0).len b, op c)))) ▸ hb)
  have e : k = (directionFunctor 1 w.2.unop).obj ⦋(k 1).len⦌ := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact SimplicialSpace.IsSegalSpace.isWeakEquivalence_terminal hZ
    (hb 0 (hs.isWeakEquivalence_terminal_zero h _))
    (hb 1 (hs.isWeakEquivalence_terminal_zero_one _)) _

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
