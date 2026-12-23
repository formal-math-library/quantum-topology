/-
The Lie cobracket of the cotangent space of an affine group.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The Lie cobracket of an affine group

To second order at the unit, the comultiplication of the coordinate ring of an affine group gives a
cobracket of the cotangent space there, the transpose of the Lie bracket of tangent vectors.

## Main definitions

* `Published3.UnitCotangent k H`: the cotangent space at the unit.
* `Published3.unitDifferential k H`: the differential of a function at the unit.
* `Published3.cotangentCobracket k H`: the cobracket.
-/

noncomputable section

open TensorProduct

namespace Published3

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The cotangent space `𝔪/𝔪²` at the unit, where `𝔪` is the kernel of the counit. -/
abbrev UnitCotangent : Type _ := (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent

/-- The differential of a function `f` at the unit: the class of `f - ε(f)` in `𝔪/𝔪²`. -/
def unitDifferential : H →ₗ[k] UnitCotangent k H :=
  (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent.restrictScalars k ∘ₗ
    LinearMap.codRestrict ((RingHom.ker (Bialgebra.counitAlgHom k H)).restrictScalars k)
      (LinearMap.id - Algebra.linearMap k H ∘ₗ Coalgebra.counit) fun f => by simp [RingHom.mem_ker]

/-- The product rule. -/
theorem unitDifferential_mul (f g : H) :
    unitDifferential k H (f * g) = Bialgebra.counitAlgHom k H f • unitDifferential k H g +
      Bialgebra.counitAlgHom k H g • unitDifferential k H f := by
  have h : ∀ f : H, f - algebraMap k H (Coalgebra.counit f) ∈
      RingHom.ker (Bialgebra.counitAlgHom k H) := fun f => by simp [RingHom.mem_ker]
  rw [← map_smul, ← map_smul, ← map_add]
  refine (Ideal.toCotangent_eq _).2 ?_
  rw [pow_two]
  convert Ideal.mul_mem_mul (h f) (h g) using 1
  change f * g - algebraMap k H (Coalgebra.counit (f * g)) -
    (Coalgebra.counit (R := k) f • g + Coalgebra.counit (R := k) g • f -
      algebraMap k H (Coalgebra.counit
        (Coalgebra.counit (R := k) f • g + Coalgebra.counit (R := k) g • f))) = _
  simp [Algebra.smul_def]
  ring

/-- The second order part of `Δ (f g)` is symmetric for functions `f` and `g` that vanish at the
unit: it is `df ⊗ dg + dg ⊗ df`. -/
theorem comm_map_unitDifferential_comul_mul (f g : RingHom.ker (Bialgebra.counitAlgHom k H)) :
    TensorProduct.comm k _ _
        (map (unitDifferential k H) (unitDifferential k H) (Coalgebra.comul (f * g : H))) =
      map (unitDifferential k H) (unitDifferential k H) (Coalgebra.comul (f * g : H)) := by
  set d := unitDifferential k H
  set ε := Coalgebra.counit (R := k) (A := H)
  have h : ∀ f g, d (f * g) = ε f • d g + ε g • d f := unitDifferential_mul k H
  have hmul : ∀ X Y : H ⊗[k] H, map d d (X * Y) =
      TensorProduct.lid k k (map ε ε X) • map d d Y +
        TensorProduct.lid k k (map ε ε Y) • map d d X +
        (TensorProduct.rid k _ (map d ε X) ⊗ₜ TensorProduct.lid k _ (map ε d Y) +
          TensorProduct.rid k _ (map d ε Y) ⊗ₜ TensorProduct.lid k _ (map ε d X)) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' =>
      simp only [add_mul, map_add, hX, hX', add_smul, smul_add, add_tmul, tmul_add]
      abel
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' hY hY' =>
        simp only [mul_add, map_add, hY, hY', add_smul, smul_add, add_tmul, tmul_add]
        abel
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, map_tmul, h, lid_tmul, rid_tmul, add_tmul,
          tmul_add, ← smul_tmul', tmul_smul, smul_eq_mul]
        module
  have hL : ∀ f, TensorProduct.lid k _ (map ε d (Coalgebra.comul f)) = d f := fun f => by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have hR : ∀ f, TensorProduct.rid k _ (map d ε (Coalgebra.comul f)) = d f := fun f => by
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  have hE : ∀ f, TensorProduct.lid k k (map ε ε (Coalgebra.comul f)) = ε f := fun f => by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have h0 : ∀ f : RingHom.ker (Bialgebra.counitAlgHom k H), ε f = 0 := fun f => f.2
  rw [Bialgebra.comul_mul, hmul, hE, hE, hL, hL, hR, hR, h0, h0, zero_smul, zero_smul, zero_add,
    zero_add, map_add, comm_tmul, comm_tmul, add_comm]

/-- The **Lie cobracket** of the affine group with the coordinate ring `H` over the field `k`: the
map of the cotangent space at the unit to its tensor square that sends the differential `df` of a
function with `Δ f = ∑ f₍₁₎ ⊗ f₍₂₎` to `∑ (df₍₁₎ ⊗ df₍₂₎ - df₍₂₎ ⊗ df₍₁₎)`, the skew part of the
second order part of `Δ f`.  It is the transpose of the bracket of the Lie algebra of the group.

See more: standard notion (the Lie coalgebra of an affine group, dual to its Lie algebra; Michaelis, Lie coalgebras) -/
def cotangentCobracket : UnitCotangent k H →ₗ[k] UnitCotangent k H ⊗[k] UnitCotangent k H :=
  Ideal.Cotangent.lift
    ((LinearMap.id - (TensorProduct.comm k _ _).toLinearMap) ∘ₗ
      map (unitDifferential k H) (unitDifferential k H) ∘ₗ Coalgebra.comul ∘ₗ
        ((RingHom.ker (Bialgebra.counitAlgHom k H)).restrictScalars k).subtype)
    fun f g => sub_eq_zero.2 (comm_map_unitDifferential_comul_mul k H f g).symm

end Published3
