import Canon.RepresentationTheory.Hecke.Cells.Twisted
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.GroupTheory.Perm.Fin

noncomputable section

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.Hecke.Cells.Twisted

/-- The diagram automorphism of `W(A₂) = S₃`: conjugation by `w₀ = (0 2)`. -/
def diagramAut : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) :=
  (MulAut.conj (Equiv.swap (0 : Fin 3) 2)).toMonoidHom

lemma diagramAut_comp_self : diagramAut.comp diagramAut = MonoidHom.id _ := by
  ext w i
  simp [diagramAut, MulAut.conj_apply, mul_assoc]

/-- `σ` is not the identity: it moves `s₁ = (0 1)` to `s₂ = (1 2)`, so `♯` is a genuine twist. -/
theorem diagramAut_ne_id : diagramAut ≠ MonoidHom.id _ := by
  intro h
  have := congrArg (fun f : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) ↦
    f (Equiv.swap 0 1) 0) h
  revert this
  decide

/-- The twist `E ↦ E^♯ = E ∘ σ` of `ℚ`-linear representations of `S₃` by `σ = diagramAut`. -/
abbrev twist : Action (ModuleCat.{0} ℚ) (Equiv.Perm (Fin 3)) ⥤
    Action (ModuleCat.{0} ℚ) (Equiv.Perm (Fin 3)) :=
  Action.res (ModuleCat.{0} ℚ) diagramAut

/-- Twisting `ℚ`-representations of `W(A₂) = S₃` by the diagram automorphism
(conjugation by `w₀`) is a `2`-periodic functor, `ε : ♯² ≅ 𝟭` from `σ² = 1`
(Lusztig, *Hecke algebras with unequal parameters*, §16.1, p. 65; §20.16). -/
def diagramTwist :
    PeriodicFunctor (Action (ModuleCat.{0} ℚ) (Equiv.Perm (Fin 3))) 2 where
  functor := twist
  pos := two_pos
  period := Functor.isoWhiskerRight (Functor.leftUnitor twist) twist ≪≫
    Action.resComp _ diagramAut diagramAut ≪≫ Action.resCongr _ diagramAut_comp_self ≪≫
    Action.resId _

end RT.Witnesses.RepresentationTheory.Hecke.Cells.Twisted
