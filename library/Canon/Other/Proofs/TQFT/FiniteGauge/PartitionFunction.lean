import Canon.Other.Proofs.Lemmas.FiniteGauge.Bundle
import Canon.Other.Proofs.TQFT.FiniteGauge.Bundle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Rat.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The untwisted finite gauge theory on a closed manifold

Each bundle is counted with mass the inverse order of its gauge group, and the partition function is
the total mass of all isomorphism classes: the cardinality of the groupoid of bundles.
-/

universe u v

namespace Canon.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- The mass of a class of bundles: one over the order of the gauge group of any member.


-/
noncomputable def IsoClasses.mass (c : IsoClasses G X) : ℚ :=
  Quot.lift (fun P : PrincipalBundle G X ↦ ((Nat.card P.Aut : ℚ))⁻¹)
    (fun P Q (h : Nonempty (P.Iso Q)) ↦ h.elim fun φ ↦ by
      rw [PrincipalBundle.card_aut_congr φ]) c

/-- The partition function of untwisted finite gauge theory with gauge group `G` on `X`: the sum
over isomorphism classes of principal bundles of the inverse orders of their gauge groups.


-/
noncomputable def partitionFunction (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] : ℚ :=
  ∑ᶠ c : IsoClasses G X, c.mass

end Canon.FiniteGauge
