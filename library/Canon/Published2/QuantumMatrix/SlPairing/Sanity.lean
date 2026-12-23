/-
Tests for the pairing of O_q(SL_n) with U_q(sl_n).
-/
import Canon.Lemmas.Links2.QuantumMatrix.Quotient
import Canon.Published2.QuantumMatrix.SlPairing
import Canon.Published2.QuantumMatrix.VectorCoefficient.Sanity
import Canon.RingTheory.HopfAlgebra.DualityPairing

/-!
# Tests for the pairing of `O_q(SL_n)` with `U_q(sl_n)`

It is a Hopf pairing, it is the restriction of the pairing of `O_q(M_n)` with `U_q(gl_n)`, and for
`n = 2` it has the values of the source.
-/

namespace Published2.QuantumMatrix.SlPairingSanity

open QuantumGroup
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- Value. The value at `u` and the generator in row `i` and column `j` is the `i`-th coordinate of
`u • v_j` in the vector representation. -/
theorem slPairing_x (i j : Fin n) (u : Uq k q (RootDatum.rootLattice (glCartan n))) :
    slPairing q n hq (OqSL.x i j) u =
      glVectorRep q n hq (Uq.ofRootLattice q (glLattice n) u) (Pi.single j 1) i := by
  rw [slPairing, OqSL.lift_x]
  rfl

/-- Property. The pairing is the one of `O_q(M_n)` with `U_q(gl_n)`, read on `U_q(sl_n)` and on the
quotient `O_q(SL_n)` of `O_q(M_n)`. -/
theorem slPairing_toOqSL (a : OqM k q n) (u : Uq k q (RootDatum.rootLattice (glCartan n))) :
    slPairing q n hq (toOqSL k q n a) u =
      glPairing q n hq a (Uq.ofRootLattice q (glLattice n) u) := by
  suffices h : (slPairing q n hq).comp (toOqSL k q n) =
      (restrictSl k q n).comp (glPairing q n hq) from
    congrArg (fun f => f u) (DFunLike.congr_fun h a)
  refine FRTBialgebra.hom_ext fun i j => WithConv.ofConv_injective (LinearMap.ext fun u => ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toOqSL_gen, glPairing_gen]
  exact slPairing_x hq i j u

/-- Property. The pairing is a Hopf pairing: it exchanges products with comultiplications and units
with counits, and it is compatible with the antipodes. -/
theorem isHopfPairing_slPairing :
    HopfAlgebra.IsHopfPairing (LinearMap.flip
      ((WithConv.linearEquiv k (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k] k)).toLinearMap ∘ₗ
        (slPairing q n hq).toLinearMap)) := by
  have hP : Bialgebra.FRT.IsDualPairing (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp
      ((glVectorRep q n hq).comp (Uq.ofRootLattice q (glLattice n)))) (Matrix.of OqSL.x)
      (LinearMap.flip ((WithConv.linearEquiv k (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k]
        k)).toLinearMap ∘ₗ (slPairing q n hq).toLinearMap)) :=
    ⟨fun u i j => slPairing_x hq i j u,
      fun u => LinearMap.congr_fun (congrArg WithConv.ofConv (map_one (slPairing q n hq))) u,
      fun u a b => LinearMap.congr_fun (congrArg WithConv.ofConv (map_mul (slPairing q n hq) a b)) u⟩
  have hT : Bialgebra.IsComatrix (k := k) (Matrix.of fun i j => (OqSL.x i j : (OqSL k q n).1)) :=
    ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩
  exact ⟨hP.map_comul hT OqSL.adjoin_range_x, hP.apply_mul, hP.map_one hT OqSL.adjoin_range_x,
    hP.apply_one, hP.antipode hT OqSL.adjoin_range_x⟩

/-- Value. For `n = 2` the matrices of the values at `K`, `E` and `F`. -/
theorem slPairing_two (i j : Fin 2) :
    slPairing q 2 hq (OqSL.x i j) (Uq.K k q _ (Finsupp.single 0 1)) =
        !![(q : k), 0; 0, ↑q⁻¹] i j ∧
      slPairing q 2 hq (OqSL.x i j) (Uq.E k q _ 0) = !![(0 : k), 1; 0, 0] i j ∧
      slPairing q 2 hq (OqSL.x i j) (Uq.F k q _ 0) = !![(0 : k), 0; 1, 0] i j := by
  simp only [slPairing_x, Uq.ofRootLattice_K, Uq.ofRootLattice_E, Uq.ofRootLattice_F]
  refine ⟨(VectorCoefficientSanity.vectorCoefficient_K_eq hq _ i j).trans ?_,
    (VectorCoefficientSanity.vectorCoefficient_E hq 0 i j).trans ?_,
    (VectorCoefficientSanity.vectorCoefficient_F hq 0 i j).trans ?_⟩
  · rw [rootSum_single]
    fin_cases i <;> fin_cases j <;> simp [glLattice]
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp

end Published2.QuantumMatrix.SlPairingSanity
