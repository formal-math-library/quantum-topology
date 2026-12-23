import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic

universe u v

open Coalgebra TensorProduct

namespace WeakHopfAlgebra

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]

/-- The heart: in a bialgebra the target counital map is `ε_t(h) = ε(h) 1`, since `Δ 1 = 1 ⊗ 1`.
Ours; no printed statement (ENO §4.1 remarks that a Hopf algebra is a weak Hopf algebra). -/
theorem targetCounitalMap_eq_counit_smul_one (h : H) :
    targetCounitalMap R H h = counit (R := R) h • (1 : H) := by
  simp only [targetCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.mulLeft_apply, Bialgebra.comul_one,
    one_mul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- LEFT = LEFT. For an ordinary bialgebra (so for every Hopf algebra) `H`, ENO's weak-Hopf left
integral `h ℓ = ε_t(h) ℓ` is EGNO's left integral `h ℓ = ε(h) ℓ` for the character
`ε = Bialgebra.counitAlgHom R H`.
Ours: an agreement of variants; no printed statement. The three nodes:
qt-def-integral-in-a-hopf-algebra (egno-tensor-categories, Definition 6.5.1; the counted
`AlgHom.leftIntegrals`), qt-def-integral-in-a-weak-hopf-algebra (eno-fusion-categories,
Definition 4.7; `WeakHopfAlgebra.IsLeftIntegral`), qt-con-integral-of-a-hopf-algebra
(lyubashenko-invariants-mcg, Proposition 4.5.1;
No weak Hopf structure on `H` is built or used: the predicate asks only the algebra and
coalgebra structure maps. -/
theorem isLeftIntegral_iff_mem_leftIntegrals (l : H) :
    IsLeftIntegral R l ↔ l ∈ (Bialgebra.counitAlgHom R H).leftIntegrals := by
  simp only [IsLeftIntegral, AlgHom.mem_leftIntegrals, Bialgebra.counitAlgHom_apply,
    targetCounitalMap_eq_counit_smul_one, smul_one_mul]

/-- The form of the order, for a Hopf algebra. -/
example {H : Type v} [Ring H] [HopfAlgebra R H] (l : H) :
    IsLeftIntegral R l ↔ l ∈ (Bialgebra.counitAlgHom R H).leftIntegrals :=
  isLeftIntegral_iff_mem_leftIntegrals l

end WeakHopfAlgebra

namespace WeakHopfAlgebra.Sanity

open MonoidAlgebra

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]

/-- Sanity: in the group algebra `R[G]` of a finite group, `∑ g, g` is a left integral, in the
counted sense and hence, by the agreement, in the weak-Hopf sense. -/
theorem isLeftIntegral_sum_of :
    IsLeftIntegral R (∑ g : G, MonoidAlgebra.of R G g) := by
  rw [isLeftIntegral_iff_mem_leftIntegrals, AlgHom.mem_leftIntegrals]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [Bialgebra.counitAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.counit_single,
      Bialgebra.counit_one, one_smul, Finset.mul_sum]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | smul r x hx => rw [smul_mul_assoc, hx, map_smul, smul_smul, smul_eq_mul]

end WeakHopfAlgebra.Sanity

#print axioms WeakHopfAlgebra.targetCounitalMap_eq_counit_smul_one
#print axioms WeakHopfAlgebra.isLeftIntegral_iff_mem_leftIntegrals
#print axioms WeakHopfAlgebra.Sanity.isLeftIntegral_sum_of
