import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.QuantumInvariant.UnrolledLinkInvariant
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Renormalised values of graphs with combinations as colours

The renormalised invariant of weight modules of unrolled quantum `sl₂` is defined for graphs with
an edge of projective colour, through the modified trace on projective modules, and is extended
linearly to graphs some of whose components are coloured by formal combinations of modules.

## Main definitions

* `Canon.UnrolledWeightModule.IsProjectiveRenormalizedValue`
* `Canon.UnrolledWeightModule.IsExtendedRenormalizedValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

variable (r : ℕ) [r.AtLeastTwo]

/-- `x` is a value of the renormalised invariant `F'` of a closed graph with an edge of projective
colour: for a modified trace on the projective modules whose value on the identity of each typical
`V_α` is `d(α)`, it is the trace of the evaluation of the graph cut at such an edge.


-/
def IsProjectiveRenormalizedValue (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)) (x : ℂ) :
    Prop :=
  ∃ t : ∀ P : UnrolledWeightModule r, Projective P → ((P ⟶ P) →ₗ[ℂ] ℂ),
    IsModifiedTrace ℂ (fun P => Projective P) t ∧
    (∀ α ∈ typicalParameters r, ∀ h : Projective (highestWeightModule r α),
      t (highestWeightModule r α) h (𝟙 _) = modifiedDim r α) ∧
    IsRenormalizedValue ℂ (fun P => Projective P) t L x

variable {r}

/-- `x` is the value of `F'`, extended linearly, of a closed graph `G` with `m` components whose
colours are left open and are then given as formal combinations `Ω i` of modules: a colour that
is a combination is expanded, so `x` is the sum over all choices `c i` of colours occurring in
`Ω i` of the product of their coefficients times the value of `G c`. The graph is given as a
function of the colours of those components, so that any combinations and any number of components
are allowed; for `m = 0` it is a value of the graph itself. -/
def IsExtendedRenormalizedValue {m : ℕ}
    (G : (Fin m → UnrolledWeightModule r) → ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (x : ℂ) : Prop :=
  open scoped Classical in
  ∃ value : (Fin m → UnrolledWeightModule r) → ℂ,
    (∀ c ∈ Fintype.piFinset fun i => (Ω i).support,
      IsProjectiveRenormalizedValue r (G c) (value c)) ∧
    x = ∑ c ∈ Fintype.piFinset fun i => (Ω i).support, (∏ i, Ω i (c i)) * value c

end Canon.UnrolledWeightModule

end
