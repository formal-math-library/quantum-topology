import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge

/-!
# Which collages are diagrams of the presentable Morita 3-category

Composition with a category on the diagonal is an action, hence a balanced Deligne–Kelly product,
so only compositions over three distinct points remain to be checked. The collages of a coded tensor
category and of a coded bimodule category are diagrams.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

universe u

namespace Collage

variable {k : Type u} [Field k] {P : Type} [Preorder P] (B : Collage k P)

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

/-- Composition with a diagonal category on the left is universal. -/
theorem isBalancedDeligneKellyProduct_balanced_left {i j : P} (h : i ≤ j) :
    (B.balanced (le_refl i) h).IsBalancedDeligneKellyProduct :=
  letI := B.monoidalPreadditive i
  letI := B.monoidalLinear i
  BalancedFunctor.isBalancedDeligneKellyProduct_ofLeftAction
    (fun c ↦ B.cocontinuous_left le_rfl h c) fun n ↦ B.cocontinuous_right le_rfl h n

/-- Composition with a diagonal category on the right is universal. -/
theorem isBalancedDeligneKellyProduct_balanced_right {i j : P} (h : i ≤ j) :
    (B.balanced h (le_refl j)).IsBalancedDeligneKellyProduct :=
  letI := B.monoidalPreadditive i
  letI := B.monoidalLinear i
  letI := B.monoidalPreadditive j
  letI := B.monoidalLinear j
  isBalancedDeligneKellyProduct_rightAction (k := k) (C := B.Cell i i le_rfl)
    (D := B.Cell j j le_rfl) (M := B.Cell i j h)
    ⟨fun X ↦ B.cocontinuous_left h le_rfl X, fun Y ↦ B.cocontinuous_right h le_rfl Y⟩

/-- A collage is a diagram of the Morita 3-category as soon as composition over distinct points is
universal. -/
theorem isMoritaDiagram_of_ne
    (hu : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), i ≠ j → j ≠ l →
      (B.balanced h h').IsBalancedDeligneKellyProduct) :
    B.IsMoritaDiagram where
  universal {i j l} h h' := by
    rcases eq_or_ne i j with rfl | hij
    · exact B.isBalancedDeligneKellyProduct_balanced_left h'
    · rcases eq_or_ne j l with rfl | hjl
      · exact B.isBalancedDeligneKellyProduct_balanced_right h
      · exact hu h h' hij hjl

end Collage

namespace Collage

variable {k : Type u} [Field k] (A B : PrCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The collage of a coded tensor category is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_point : (point A).IsMoritaDiagram :=
  Collage.isMoritaDiagram_of_ne _ fun {i j _} _ _ hij _ ↦
    absurd (Subsingleton.elim (α := Fin 1) i j) hij

variable (M : PrCode k) [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]

/-- The collage of a coded bimodule category is a diagram of
the Morita 3-category. -/
theorem isMoritaDiagram_edge : (edge A B M).IsMoritaDiagram := by
  refine Collage.isMoritaDiagram_of_ne _ fun {i j l} h h' hij hjl ↦ ?_
  exfalso
  have hij' : i.val < j.val := lt_of_le_of_ne h fun e ↦ hij (Fin.ext e)
  have hjl' : j.val < l.val := lt_of_le_of_ne h' fun e ↦ hjl (Fin.ext e)
  have := l.isLt
  simp only [SimplexCategory.len_mk] at this
  omega

end Collage

end BraidedDualizability.TensModel

end
