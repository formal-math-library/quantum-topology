import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Hopf algebras of prime dimension

Zhu's theorem and two of its consequences, for Mathlib's `HopfAlgebra k H` over an algebraically
closed field of characteristic zero. An isomorphism of Hopf algebras is a `BialgEquiv`, and
`MonoidAlgebra k (Multiplicative (ZMod p))` is the group algebra of the cyclic group of order `p`,
in which `MonoidAlgebra.single g 1` is grouplike with antipode `MonoidAlgebra.single g⁻¹ 1`.

* `HopfAlgebra.nonempty_bialgEquiv_monoidAlgebra_of_prime_finrank`: Zhu's theorem.
* `HopfAlgebra.finrank_monoidAlgebra_and_exists_bialgEquiv_of_prime_finrank`: the group algebra has dimension `p`, and
  any two such Hopf algebras are isomorphic, compatibly with the antipodes.
* `HopfAlgebra.isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank`: such a Hopf algebra
  is commutative and cocommutative, and its grouplike elements form a cyclic group of order `p`.
-/

open Coalgebra TensorProduct

universe u v w

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {p : ℕ} (hp : p.Prime)

namespace HopfAlgebra

include hp

/-- Zhu's theorem: a Hopf algebra of prime dimension `p` is isomorphic, as a Hopf algebra, to
the group algebra of the cyclic group of order `p`. Since `p` is not zero, `finrank k H = p`
already makes `H` finite-dimensional.

Catalogue: qt-thm-w-zhu-s-theorem-hopf-algebras-of-prime-dimension-a

First proved or stated (we believe): Kac (1972), Certain arithmetic properties of ring groups; Zhu (1994), Hopf algebras of prime dimension.
See more: egno-tensor-categories p.331 -/
theorem nonempty_bialgEquiv_monoidAlgebra_of_prime_finrank (H : Type v) [Ring H]
    [HopfAlgebra k H] (hH : Module.finrank k H = p) :
    Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod p))) :=
  sorry

/-- There is, up to isomorphism, exactly one Hopf algebra of prime dimension `p`: the group
algebra of the cyclic group of order `p` has this dimension, and for any two of them some
bialgebra isomorphism exists, which then commutes with the antipodes.

Catalogue: qt-thm-w-uniqueness-of-the-hopf-algebra-of-prime-dimensio

First proved or stated (we believe): Kac (1972), Certain arithmetic properties of ring groups; Zhu (1994), Hopf algebras of prime dimension.
See more: egno-tensor-categories p.331 -/
theorem finrank_monoidAlgebra_and_exists_bialgEquiv_of_prime_finrank :
    Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod p))) = p ∧
      (∀ g : Multiplicative (ZMod p),
        IsGroupLikeElem k (MonoidAlgebra.single g (1 : k)) ∧
          antipode k (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.single g⁻¹ 1) ∧
      ∀ (H : Type v) (H' : Type w) [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H'],
        Module.finrank k H = p → Module.finrank k H' = p →
          ∃ e : H ≃ₐc[k] H', ∀ x : H, e (antipode k x) = antipode k (e x) :=
  sorry

/-- A Hopf algebra of prime dimension `p` is commutative and cocommutative; its grouplike
elements, which are the non-zero `g` with `comul g = g ⊗ₜ g` and have counit `1`, form a cyclic
group of order `p`.

Catalogue: qt-thm-w-hopf-algebras-of-prime-dimension-are-commutative

First proved or stated (we believe): Kac (1972), Certain arithmetic properties of ring groups; Zhu (1994), Hopf algebras of prime dimension.
See more: egno-tensor-categories p.331 -/
theorem isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank (H : Type v) [Ring H]
    [HopfAlgebra k H] (hH : Module.finrank k H = p) :
    (∀ a b : H, a * b = b * a) ∧
      (∀ a : H, TensorProduct.comm k H H (comul a) = comul a) ∧
      (∀ g : H, g ≠ 0 ∧ comul g = g ⊗ₜ[k] g ↔ IsGroupLikeElem k g) ∧
      IsCyclic (GroupLike k H) ∧ Nat.card (GroupLike k H) = p :=
  sorry

end HopfAlgebra
