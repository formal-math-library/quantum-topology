/-
Duals of the modules of a Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.BimonadDuals

/-!
# Duals of the modules of a Hopf monad

* `Published.HopfMonad.dualModule`: for a bimonad `T` with a left antipode `S`, the left dual
  `(∨M, S_M T(∨r))` of a module `(M, r)`.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsBimonad]

/-- The *left dual* of a module `(M, r)` of a bimonad `T` with a left antipode `S`: the left dual
`∨M` with the action `S_M T(∨r)`.

See more: bruguieres-virelizier-quantum-double-hopf p.13
Convention: the source's left dual `∨M`, with evaluation `∨M ⊗ M ⟶ 𝟙`, is Mathlib's right dual `Mᘁ`. -/
def dualModule (S : T.LeftAntipode) (M : T.Algebra) : T.Algebra where
  A := (M.Aᘁ : C)
  a := T.map (rightAdjointMate M.a) ≫ S.app M.A
  unit := S.dualAction_unit M
  assoc := S.dualAction_assoc M

end Published.HopfMonad
