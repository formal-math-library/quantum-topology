import Canon.Other.Proofs.Lemmas.Algebra.TwistedLattice.Simple
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple modules of balanced Chekhov–Fock algebras at roots of unity

At a root of unity all simple modules of a balanced Chekhov–Fock algebra have one dimension, the
square root of the index of the balanced exponents with central monomials.
-/

open BigOperators Matrix

namespace Canon.TriangleGluing

variable {E F : Type*}

/-- The subgroup of balanced exponents. -/
def balancedSubgroup (G : TriangleGluing E F) : AddSubgroup (E → ℤ) where
  carrier := {k | G.IsBalanced k}
  zero_mem' := IsBalanced.zero G
  add_mem' := IsBalanced.add
  neg_mem' {k} hk f := by simpa [neg_add_rev, add_comm, add_left_comm] using (hk f).neg

variable [Fintype E] {k : Type*} [Field k] (G : TriangleGluing E F) (ω : kˣ)

/-- The balanced monomial with exponent `a`, in the balanced algebra. -/
noncomputable def monomialOfBalanced (a : G.balancedSubgroup) : G.balancedAlgebra ω :=
  ⟨BasedQuantumTorus.monomial ω _ (a : E → ℤ), Submodule.subset_span ⟨a, a.2, rfl⟩⟩

/-- The scalar by which two balanced monomials fail to commute. -/
noncomputable def balancedPairing (a b : G.balancedSubgroup) : k :=
  ((ω ^ ((a : E → ℤ) ⬝ᵥ G.skewAdjacency.mulVec b - (b : E → ℤ) ⬝ᵥ G.skewAdjacency.mulVec a) :
    kˣ) : k)

/-- At a parameter of finite order the balanced algebra is a twisted lattice algebra. -/
theorem isTwistedLattice_balanced (hω : IsOfFinOrder ω) :
    IsTwistedLattice k (G.monomialOfBalanced ω) (G.balancedPairing ω) (orderOf ω) where
  span_eq_top := by
    refine Submodule.map_injective_of_injective
      (f := (G.balancedAlgebra ω).val.toLinearMap) Subtype.val_injective ?_
    rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine Submodule.span_mono ?_ (hx : x ∈ Submodule.span k
        (BasedQuantumTorus.monomial ω _ '' {k | G.IsBalanced k}))
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  apply_zero := Subtype.ext (BasedQuantumTorus.monomial_zero _ _)
  exists_mul_eq a b := ⟨_, Units.ne_zero _, Subtype.ext
    (BasedQuantumTorus.monomial_mul_monomial ω G.skewAdjacency (a : E → ℤ) b)⟩
  comm a b := Subtype.ext (by
    change BasedQuantumTorus.monomial ω _ (a : E → ℤ) * BasedQuantumTorus.monomial ω _ (b : E → ℤ) =
      G.balancedPairing ω a b • (BasedQuantumTorus.monomial ω _ (b : E → ℤ) *
        BasedQuantumTorus.monomial ω _ (a : E → ℤ))
    rw [BasedQuantumTorus.monomial_mul_monomial, BasedQuantumTorus.monomial_mul_monomial, smul_smul,
      balancedPairing, ← Units.val_mul, ← zpow_add, sub_add_cancel, add_comm (a : E → ℤ)])
  pairing_zero l := by simp [balancedPairing]
  pairing_add a b l := by
    rw [balancedPairing, balancedPairing, balancedPairing, ← Units.val_mul, ← zpow_add]
    congr 2
    simp only [AddSubgroup.coe_add, mulVec_add, add_dotProduct, dotProduct_add]
    ring
  pairing_pow a b := by
    rw [balancedPairing, ← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
      pow_orderOf_eq_one, one_zpow, Units.val_one]
  pos := hω.orderOf_pos

variable [IsAlgClosed k]

end Canon.TriangleGluing
