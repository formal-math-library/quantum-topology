import Canon.TensorCat.ModuleClassification.Statements
import Canon.Lemmas.Ostrik.SeparableAlgebra

/-!
# Proof of Ostrik's theorem on semisimple module categories

The algebra is that of the internal endomorphisms of a simple object of the module category, and
the equivalence sends an object to its internal Hom out of that simple object.
-/

universe w v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Ostrik's theorem for semisimple module categories.**

Route: Ostrik's proof, as recalled by Douglas, Schommer-Pries and Snyder after their Theorem
2.2.12. A simple object `m` exists by `exists_simple_of_isIndecomposableModuleCategory`
and generates by `isGeneratedBy_of_isIndecomposableModuleCategory`; internal Homs out of `m`
exist by `nonempty_internalHom`; rigidity makes `n ↦ Hom(m, n)` commute with the action
(`Ostrik.isIso_tau`), and it is an equivalence onto the right modules of `A = Hom(m, m)` by
`Ostrik.toRightModule_isEquivalence`. Departures: separability of `A` is not taken from the
semisimplicity of the dual category but proved directly: the evaluations have natural sections
by semisimplicity of `M` (`Ostrik.exists_natural_section_ev`), and averaging, available in
characteristic `0` by `exists_averagingDatum_of_charZero`, makes them compatible with the action
(`Ostrik.isSeparableAlgebra_endMon_of_natural_section`); that every module is a retract of a free
one comes from separability instead of cokernels. -/
theorem exists_isSeparableAlgebra_isModuleEquivalent_rightMod_proved {k : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableModuleCategory C M) :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsModuleEquivalent k C M (RightMod A.X) := by
  obtain ⟨A, hA, F, hF, hadd, hlin, heq⟩ :=
    Ostrik.exists_isSeparableAlgebra_rightMod_equivalence k hM
  exact ⟨A, hA, F, hF, hadd, hlin, heq⟩

end TensorCat
