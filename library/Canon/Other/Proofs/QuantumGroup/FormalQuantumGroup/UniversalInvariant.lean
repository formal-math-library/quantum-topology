import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RootExtension
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData
import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The universal invariant of bottom tangles in the quantum group over formal series

The bead calculus of bottom tangles run in `U_ℏ`, with its R-matrix `R = D Θ⁻¹`, its antipode and
the balanced element `g = K_{-2ρ}`. The coefficient of `ℏ^N` of the result only involves the
beads up to degree `N`, so the calculus is run on these truncations, which are polynomials over
the free algebra.

## Main definitions

* `Canon.FormalQuantumGroup.antipode`: the antipode on the symbols.
* `Canon.FormalQuantumGroup.universalInvariantSeries`: the universal invariant as a series.
* `Canon.FormalQuantumGroup.universalInvariant`: the universal invariant in the powers of `U_ℏ`.
* `Canon.FormalQuantumGroup.rootUniversalInvariant`: its class in the powers of `U_√ℏ`.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- A series with all coefficients read in the opposite algebra. -/
def opSeries (u : PowerSeries (Free I k)) : PowerSeries (Free I k)ᵐᵒᵖ :=
  PowerSeries.mk fun N ↦ MulOpposite.op (PowerSeries.coeff N u)

/-- The antipode on the symbols, an algebra map to series over the opposite algebra: `H i ↦ -H i`,
`E i ↦ -K_i⁻¹ E i`, `F i ↦ -F i K_i`.


-/
def antipode (d : I → kˣ) : Free I k →ₐ[k] PowerSeries (Free I k)ᵐᵒᵖ :=
  FreeAlgebra.lift k (Sum.elim (fun i ↦ opSeries (-PowerSeries.C (freeH i)))
    (Sum.elim (fun i ↦ opSeries (-(kSeries d i (-freeH i) * PowerSeries.C (freeE i))))
      (fun i ↦ opSeries (-(PowerSeries.C (freeF i) * kSeries d i (freeH i))))))

/-- The inclusion of the polynomials over an algebra into the series over it. -/
def polySeries (A : Type*) [Ring A] [Algebra k A] : Polynomial A →ₐ[k] PowerSeries A where
  toRingHom := Polynomial.coeToPowerSeries.ringHom
  commutes' r := by
    simp [Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply]

/-- The antipode on polynomials over the symbols, without the terms from degree `N` on. -/
def antipodeTrunc (d : I → kˣ) (N : ℕ) : Polynomial (Free I k) →ₗ[k] Polynomial (Free I k) :=
  ∑ m ∈ Finset.range N, ((Polynomial.monomial m).restrictScalars k) ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (PowerSeries.coeff (R := (Free I k)ᵐᵒᵖ) m).restrictScalars k ∘ₗ
    ((HAdic.extend (antipode d)).comp (polySeries (Free I k))).toLinearMap

/-- The two factors of a tensor square of the free algebra. -/
def pairFactors : (⨂[k] _ : Fin 2, Free I k) →ₗ[k] Free I k ⊗[k] Free I k :=
  (TensorProduct.map (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap) ∘ₗ
    (PiTensorProduct.tmulEquiv k (Free I k)).symm.toLinearMap ∘ₗ
    (PiTensorProduct.reindex k (fun _ : Fin 2 ↦ Free I k)
      (finSumFinEquiv (m := 1) (n := 1)).symm).toLinearMap

/-- A series over the tensor square as a tensor of polynomials, without the terms from degree `N`
on: the power of `ℏ` is kept with the first factor. -/
def pairTrunc (N : ℕ) (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    Polynomial (Free I k) ⊗[k] Polynomial (Free I k) :=
  ∑ m ∈ Finset.range N,
    TensorProduct.map ((Polynomial.monomial m).restrictScalars k)
      ((Polynomial.monomial 0).restrictScalars k) (pairFactors (PowerSeries.coeff m u))

/-- The substitution `ℏ ↦ (√ℏ) ^ 2` from the completed tensor power of `U_ℏ` to that of
`U_√ℏ`. -/
def toRootPower (a : I → I → ℤ) (d : I → kˣ) (n : ℕ) :
    (relationIdeal d a n).ringCon.Quotient →+* RootPower a d n :=
  (relationIdeal d a n).ringCon.lift
    ((rootMk a d n).comp (HAdic.squareParameter (k := k))).toRingHom fun x y h ↦ by
      refine Quotient.sound' ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
      rw [← map_sub]
      refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
      refine (TwoSidedIdeal.mem_comap (HAdic.squareParameter (k := k))
        (I := TwoSidedIdeal.span _)).1
        (TwoSidedIdeal.span_le.2 ?_ ((TwoSidedIdeal.mem_iInf _).1
          ((TwoSidedIdeal.rel_iff _ _ _).1 h) N))
      rintro z (hz | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      · exact TwoSidedIdeal.subset_span (Or.inl ⟨z, hz, rfl⟩)
      · rw [HAdic.squareParameter_X_pow, two_mul, pow_add]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))

section Data

variable [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- The universal R-matrix `R = D Θ⁻¹` of `U_ℏ` for standard data, as a series over the symbols.


-/
@[nolint unusedArguments]
def rMatrixSeries {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] [Fintype I] [DecidableEq I]
    (D : CartanDatum I) (d : I → kˣ) (w : List I) (_h : IsStandardData D d w) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  cartanFactor (gramMatrix D.a d)⁻¹ * PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1

/-- The inverse `R⁻¹ = Θ D⁻¹` of the universal R-matrix for standard data, as a series over the
symbols.


-/
@[nolint unusedArguments]
def rMatrixInvSeries {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] [Fintype I] [DecidableEq I]
    (D : CartanDatum I) (d : I → kˣ) (w : List I) (_h : IsStandardData D d w) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  quasiRMatrix D.a d w * cartanFactor (-(gramMatrix D.a d)⁻¹)

/-- The series of `g ^ e` for the balanced element `g = K_{-2ρ}`, with `2ρ` the sum of the roots
of the word, which are the positive roots for a reduced word of the longest element. -/
def balancedSeries {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] [Fintype I]
    (D : CartanDatum I) (d : I → kˣ) (w : List I) (e : ℤ) : PowerSeries (Free I k) :=
  expSeries (k := k)
    (∑ i, (((-e * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i) • freeH i)

/-- The bead of a leg on a strand, without the terms from degree `N` on: the antipode acts on
upward strands. -/
def legTrunc (N : ℕ) (upward : Bool) :
    Polynomial (Free I k) →ₗ[k] TensorAlgebra k (Polynomial (Free I k)) :=
  TensorAlgebra.ι k ∘ₗ if upward then antipodeTrunc d N else LinearMap.id

/-- The element at a crossing, without the terms from degree `N` on: `R` if the strand from the
lower left is on top, its inverse if it is underneath. -/
def crossingTrunc (h : IsStandardData D d w) (N : ℕ) (leftOver : Bool) :
    Polynomial (Free I k) ⊗[k] Polynomial (Free I k) :=
  pairTrunc N (if leftOver then rMatrixSeries D d w h else rMatrixInvSeries D d w h)

/-- The bead on a minimum, without the terms from degree `N` on. -/
def cupTrunc (N : ℕ) (a : TangleEnd Unit) : TensorAlgebra k (Polynomial (Free I k)) :=
  if a.2 then 1 else TensorAlgebra.ι k (PowerSeries.trunc N (balancedSeries D d w 1))

/-- The bead on a maximum, without the terms from degree `N` on. -/
def capTrunc (N : ℕ) (a : TangleEnd Unit) : TensorAlgebra k (Polynomial (Free I k)) :=
  if a.2 then TensorAlgebra.ι k (PowerSeries.trunc N (balancedSeries D d w (-1))) else 1

/-- The series over the `n`-th tensor power of the free algebra whose class is the universal
invariant: the bead calculus with `R = D Θ⁻¹`, its inverse `Θ D⁻¹`, the antipode and `g^{±1}` for
`g = K_{-2ρ}`, the coefficient of `ℏ^N` being computed from the beads up to degree `N`. -/
def universalInvariantSeries (h : IsStandardData D d w) {n : ℕ} (T : BottomTangleDiagram n) :
    PowerSeries (⨂[k] _ : Fin n, Free I k) :=
  PowerSeries.mk fun N ↦ PowerSeries.coeff N (powerMap (polySeries (Free I k)) n
    ((PiTensorProduct.reindex k
        (fun _ : Fin T.diagram.strandTrace.numPieces ↦ Polynomial (Free I k))
        (Equiv.ofBijective _ T.bijective_component).symm).toLinearMap
      (PiTensorProduct.map (fun _ ↦ BeadCalculus.readFrom 0)
        (BeadCalculus.decorate (legTrunc d (N + 1)) (crossingTrunc D d w h (N + 1))
          (cupTrunc D d w (N + 1)) (capTrunc D d w (N + 1)) T.diagram))))

/-- The universal invariant `J_T` of a bottom tangle diagram in the completed tensor power
`U_ℏ^{⊗n}`: the class modulo the relations of the bead calculus with `R = D Θ⁻¹`, its inverse
`Θ D⁻¹`, the antipode and `g^{±1}` for `g = K_{-2ρ}`.


-/
def universalInvariant {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] [Fintype I]
    [DecidableEq I] (D : CartanDatum I) (d : I → kˣ) (w : List I) (h : IsStandardData D d w) {n : ℕ}
    (T : BottomTangleDiagram n) : (relationIdeal d D.a n).ringCon.Quotient :=
  (relationIdeal d D.a n).ringCon.mk' (universalInvariantSeries D d w h T)

/-- The universal invariant `J_T` of a bottom tangle diagram in the completed tensor power of
`U_√ℏ`: that of `U_ℏ`, with `ℏ` the square of the parameter.


-/
def rootUniversalInvariant (h : IsStandardData D d w) {n : ℕ} (T : BottomTangleDiagram n) :
    RootPower D.a d n :=
  toRootPower D.a d n (universalInvariant D d w h T)

end Data

end Canon.FormalQuantumGroup

end
