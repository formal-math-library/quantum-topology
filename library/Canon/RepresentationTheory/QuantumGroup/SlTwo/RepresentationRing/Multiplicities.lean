import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Mathlib.Data.Finsupp.Defs

/-!
# Direct sums of representations of `U_h(sl₂)`

Direct sums of finite-dimensional representations of `U_h(sl₂)`, with multiplicities, and the
isomorphisms between such representations.

## Main definitions

* `ComparisonTheorems.RepresentationRing.IsIsomorphic`: isomorphic representations.
* `ComparisonTheorems.RepresentationRing.directSum`: the representation `⨁_k V_k^{c_k}`.
-/

noncomputable section

open QuantumSl2

universe u v

namespace ComparisonTheorems.RepresentationRing

/-- Two finite-dimensional representations of `U_h(sl₂)` are isomorphic if there is an isomorphism
of `U_h(sl₂)`-modules between them.

See more: habiro-unified-wrt p.20 -/
def IsIsomorphic (V : FinRep.{u}) (W : FinRep.{v}) : Prop :=
  Nonempty (V ≃ₗ[Uh] W)

/-- The direct sum `⨁_k V_k^{c_k}` of finite-dimensional representations `V_k` of `U_h(sl₂)`, with
multiplicities `c_k` of which finitely many are not zero.

See more: habiro-unified-wrt p.20 -/
def directSum {ι : Type v} (V : ι → FinRep.{u}) (c : ι →₀ ℕ) : FinRep.{max u v} :=
  ⟨(k : c.support) → Fin (c k) → V k⟩

end ComparisonTheorems.RepresentationRing

end
