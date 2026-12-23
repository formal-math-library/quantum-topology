/-
Module categories over Vec_G^ω from twisted group algebras of subgroups: the proof.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraModuleCategory
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.TensorCat.GroupTheoretical.Statements

/-!
# The module categories `M(H, ψ)` are semisimple and indecomposable
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology VecG

universe w

/-- For a finite group `G`, a normalized 3-cocycle `ω`, a subgroup `H` and a 2-cochain `ψ` with
`dψ = ω|_H`, the left `A(H, ψ)`-modules form a semisimple indecomposable right module category
over `Vec_G^ω`.

Route: Example 9.7.2 of the book gives no proof; for `ω = 1` it recalls Example 7.4.10, which is
not used here. Every module is free on the span of its vectors of coset-representative degree
(`VecG.isIso_coreMap`), which gives semisimplicity from the Schur class of the free modules on
lines (`SemisimpleAbelian.isSemisimple_of_family`); indecomposability follows since the `δ_g`
permute these transitively (`isIndecomposableModuleCategory_of_transitive`). Neither the
normalization of `ω` nor the hypotheses on the field beyond being a field are used. -/
theorem isIndecomposable_twistedModuleCat_proved {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (_hω : IsNormalizedMulCocycle₃ ω.1) (H : Subgroup G) (ψ : H → H → kˣ)
    (hψ : IsTwistedCochain ω H ψ) :
    IsRightModuleCategory k (VecG k ω) (TwistedModuleCat ω H ψ hψ) ∧
      IsSemisimple (TwistedModuleCat ω H ψ hψ) ∧
      IsIndecomposableRightModuleCategory (VecG k ω) (TwistedModuleCat ω H ψ hψ) :=
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω H ψ hψ
  have hlin := RightAction.isLinearRightAction (k := k) (twistedGroupAlgebra ω H ψ hψ).X
  ⟨{ toIsLocallyFinite := hA.isLocallyFinite
     toIsLinearRightAction := hlin
     preservesFiniteLimits_actionLeft := hA.preservesFiniteLimits_actionLeft
     preservesFiniteColimits_actionLeft := hA.preservesFiniteColimits_actionLeft },
    hA.isSemisimple, hA.isIndecomposable⟩

end TensorCat
