import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.CobordismProgram.InvertibleTheories

/-!
# Functors of targets which small pieces decide

A retracting subdiagram of a symmetric monoidal complete target is a target again, a *piece* of the
large one.  A functor from targets to spaces has *piece support* when inclusions of pieces go to
injections and every simplex of a value comes from all the pieces above some small subdiagram.

## Main definitions

* `StandardForms.AnySize.piece C Y hY`, `StandardForms.AnySize.pieceIncl C Y hY`: the pieces of a
  target, with their inclusions.
* `StandardForms.AnySize.HasPieceSupport F`.
-/

universe w

open CategoryTheory HigherCat CobordismProgram CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

variable {n : ℕ}

/-- A retracting subdiagram of a target, as a target. -/
def piece (C : Target.{w} n) (Y : SubDiagram (Functor.uncurry.obj C.obj))
    (hY : RetractsCountable Y) : Target.{w} n :=
  ⟨Y.curried, hY.isSymmetricMonoidalComplete_curried C.property⟩

/-- The inclusion of a piece into the target. -/
def pieceIncl (C : Target.{w} n) (Y : SubDiagram (Functor.uncurry.obj C.obj))
    (hY : RetractsCountable Y) : piece C Y hY ⟶ C :=
  ObjectProperty.homMk Y.curriedIncl

/-- **Piece support**: a functor from targets to spaces which takes the inclusions of pieces to
injections and each simplex of whose values comes from all the pieces above some small
subdiagram. -/
structure HasPieceSupport (F : Target.{w} n ⥤ SSet.{w}) : Prop where
  /-- Inclusions of pieces go to injections. -/
  injective : ∀ (C : Target.{w} n) (Y) (hY : RetractsCountable Y) (l : SimplexCategoryᵒᵖ),
    Function.Injective ((F.map (pieceIncl C Y hY)).app l)
  /-- Every simplex comes from all the pieces above some small subdiagram. -/
  exists_support : ∀ (C : Target.{w} n) (l : SimplexCategoryᵒᵖ) (x : (F.obj C).obj l),
    ∃ T : SubDiagram (Functor.uncurry.obj C.obj), T.IsSmall ∧ ∀ Y (hY : RetractsCountable Y),
      T ≤ Y → x ∈ Set.range ((F.map (pieceIncl C Y hY)).app l)

end StandardForms.AnySize
