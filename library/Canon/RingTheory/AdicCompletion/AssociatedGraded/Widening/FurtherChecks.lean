import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Ring.Subring.Basic

namespace Canon.RingTheory.AdicCompletion.AssociatedGraded.FurtherChecks

/-- Agreement of `Algebra.FiniteType` with the passage. For a ring `R` and a subring `C` of `R`
contained in the center `Subring.center R`, give `C` the commutative ring structure that the
inclusion in the center forces and make `R` a `C`-algebra by the inclusion
(`RingHom.toAlgebra'` on `C.subtype`, central by `hC`). Then `R` is of finite type over `C`
exactly when `R` is generated as a ring by `C` together with finitely many elements.

Widths and choices. The base library's `Algebra.FiniteType C R` is wider than the passage: it
takes any commutative semiring `C` with any `[Algebra C R]`, whose structure map is central by
`Algebra.commutes` but need not be injective. Here the passage's case is taken: `C` is a
subring of `R`, the structure map is the inclusion, and the clause `C ≤ Z(R)` is the hypothesis
`hC`, which is what makes that inclusion an algebra structure at all. The passage's finite
generation condition is rendered as ring generation by `C` and a finite set.
Catalogue: qt-def-affine-algebra-over-a-subring. -/
theorem finiteType_iff_closure {R : Type*} [Ring R] (C : Subring R)
    (hC : C ≤ Subring.center R) :
    letI : CommRing C :=
      { (inferInstance : Ring C) with
        mul_comm := fun a b => Subtype.ext (Subring.mem_center_iff.mp (hC b.2) a) }
    letI : Algebra C R :=
      RingHom.toAlgebra' C.subtype fun c x => (Subring.mem_center_iff.mp (hC c.2) x).symm
    Algebra.FiniteType C R ↔ ∃ s : Finset R, Subring.closure ((C : Set R) ∪ s) = ⊤ := by
  let : CommRing C :=
    { (inferInstance : Ring C) with
      mul_comm := fun a b => Subtype.ext (Subring.mem_center_iff.mp (hC b.2) a) }
  let : Algebra C R :=
    RingHom.toAlgebra' C.subtype fun c x => (Subring.mem_center_iff.mp (hC c.2) x).symm
  have key : ∀ s : Set R,
      (Algebra.adjoin C s).toSubring = Subring.closure ((C : Set R) ∪ s) := by
    intro s
    rw [Algebra.adjoin_eq_ring_closure]
    congr 2
    exact Subtype.range_coe
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [← key, hs, Algebra.top_toSubring]⟩
  · rintro ⟨s, hs⟩
    refine ⟨⟨s, Subalgebra.toSubring_injective ?_⟩⟩
    rw [key, hs, Algebra.top_toSubring]

end Canon.RingTheory.AdicCompletion.AssociatedGraded.FurtherChecks
