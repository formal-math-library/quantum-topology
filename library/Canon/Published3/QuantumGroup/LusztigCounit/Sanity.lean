/-
Tests of the counit of Lusztig's algebra `f`.
-/
import Canon.Published3.QuantumGroup.LusztigCounit
import Canon.Lemmas.QuantumGroup.LusztigOperators
import Canon.Lemmas.QuantumGroup.LusztigPositive
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The counit of `f`, tested

It is the only homomorphism to the ground field that kills the generators, the functional `(1, ·)`
of Lusztig's form, a counit for the comultiplication `r`, and the restriction of the counit of the
quantum group to its positive part.
-/

namespace Published3.LusztigCounitSanity

open _root_.QuantumGroup
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- The counit kills the generators. -/
theorem lusztigCounit_theta (i : I) : lusztigCounit C (LusztigAlgebraB.theta C i) = 0 :=
  LusztigAlgebraB.counit_theta C i

/-- A homomorphism of algebras to the ground field that kills the generators is the counit. -/
theorem eq_lusztigCounit (ε : LusztigAlgebraB C →ₐ[RatFunc ℚ] RatFunc ℚ)
    (hε : ∀ i, ε (LusztigAlgebraB.theta C i) = 0) : ε = lusztigCounit C :=
  LusztigAlgebraB.algHom_ext C fun i => (hε i).trans (lusztigCounit_theta C i).symm

/-- The counit is the product with `1` for Lusztig's bilinear form. -/
theorem lusztigCounit_apply (x : LusztigAlgebraB C) :
    lusztigCounit C x = LusztigAlgebraB.form C 1 x :=
  LusztigAlgebraB.counit_apply C x

/-- The counit vanishes on the weight spaces `f_ν` with `ν ≠ 0`. -/
theorem lusztigCounit_of_mem_weightSpace {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : lusztigCounit C x = 0 :=
  LusztigAlgebraB.counit_eq_zero_of_mem_weightSpace C hν hx

/-- The counit laws for Lusztig's comultiplication `r`: `(ε ⊗ 1) r (x) = 1 ⊗ x` and
`(1 ⊗ ε) r (x) = x ⊗ 1`. -/
theorem counit_laws (x : LusztigAlgebraB C) :
    (lusztigCounit C).toLinearMap.rTensor (LusztigAlgebraB C) (LusztigAlgebraB.comul C x) =
        1 ⊗ₜ[RatFunc ℚ] x ∧
      (lusztigCounit C).toLinearMap.lTensor (LusztigAlgebraB C) (LusztigAlgebraB.comul C x) =
        x ⊗ₜ[RatFunc ℚ] 1 :=
  ⟨LinearMap.congr_fun (LusztigAlgebraB.counit_rTensor_comul C) x,
    LinearMap.congr_fun (LusztigAlgebraB.counit_lTensor_comul C) x⟩

/-- The counit of the quantum group restricts to the counit of `f` along the map `θ_i ↦ E_i`. -/
theorem counit_comp_toUqPos :
    (Uq.counit (RatFunc ℚ) _ (RootDatum.rootLattice C)).comp (LusztigAlgebraB.toUqPos C) =
      lusztigCounit C :=
  eq_lusztigCounit C _ fun i =>
    (congrArg (Uq.counit (RatFunc ℚ) _ _) (FreeAlgebra.lift_ι_apply _ i)).trans (Uq.counit_E i)

end Published3.LusztigCounitSanity
