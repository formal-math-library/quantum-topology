import Canon.Topology.Knot.Polynomial.Bracket
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.ColoredJones.Quantum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous


open LaurentPolynomial
open scoped TensorProduct

noncomputable section

abbrev KnotInvariantAlgebra (R : Type*) [CommRing R] : Type _ := KnotType → R

namespace KnotAlgebra

variable (F : Type*) [CommRing F]

def comul : MonoidAlgebra F KnotMonoid →ₗ[F]
    MonoidAlgebra F KnotMonoid ⊗[F] MonoidAlgebra F KnotMonoid :=
  Coalgebra.comul

def mulDualMap : Module.Dual F (MonoidAlgebra F KnotMonoid) →ₗ[F]
    Module.Dual F (MonoidAlgebra F KnotMonoid ⊗[F] MonoidAlgebra F KnotMonoid) :=
  (LinearMap.mul' F (MonoidAlgebra F KnotMonoid)).dualMap

end KnotAlgebra

namespace VolumeConjecture

def expansionParam (a : ℂ) : ℂ := Real.pi * (a - 1)

end VolumeConjecture

namespace LaurentPolynomial

def expSubstitution (A R : Type*) [CommRing A] [CommRing R] [Algebra ℚ R] [Algebra A R] (c : ℚ) :
    A[T;T⁻¹] →ₐ[A] PowerSeries R :=
  AddMonoidAlgebra.lift A (PowerSeries R) ℤ
    { toFun := fun m => PowerSeries.rescale (algebraMap ℚ R (c * m.toAdd)) (PowerSeries.exp R)
      map_one' := by
        simp only [toAdd_one, Int.cast_zero, mul_zero, map_zero, PowerSeries.rescale_zero_apply,
          PowerSeries.constantCoeff_exp, map_one]
      map_mul' := fun a b => by
        simp only [toAdd_mul, Int.cast_add, mul_add, map_add,
          PowerSeries.exp_mul_exp_eq_exp_add] }

end LaurentPolynomial

def Khovanov.PlaneDiagram.jonesHCoeff (D : Khovanov.PlaneDiagram) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (LaurentPolynomial.expSubstitution ℤ ℚ (1 / 2) D.jonesPolynomial)

namespace QuantumInvariant

def hCoeff {X A : Type*} (R : Type*) [CommRing A] [CommRing R] [Algebra ℚ R] [Algebra A R]
    (θ : X → A[T;T⁻¹]) (n : ℕ) (K : X) : R :=
  PowerSeries.coeff n (LaurentPolynomial.expSubstitution A R 1 (θ K))

open Classical in
def barNatanGaroufalidis {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (θ : (ι → ℕ) → PowerSeries 𝕜) (dim : (ι → ℕ) → ℕ) : PowerSeries (MvPolynomial ι 𝕜) :=
  PowerSeries.mk fun n =>
    if h : ∃ P : MvPolynomial ι 𝕜, ∀ l : ι → ℕ,
        MvPolynomial.eval (fun i => (l i : 𝕜)) P = PowerSeries.coeff n (θ l) / dim l then
      MvPolynomial.homogeneousComponent n h.choose
    else 0

open Classical in
def bngFunction {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (θ : (ι → ℕ) → PowerSeries 𝕜) :
    PowerSeries (MvPolynomial ι 𝕜) :=
  PowerSeries.mk fun n =>
    if h : ∃ P : MvPolynomial ι 𝕜, ∀ l : ι → ℕ,
        MvPolynomial.eval (fun i => (l i : 𝕜)) P =
          PowerSeries.coeff n (θ l) / PowerSeries.coeff 0 (θ l) then
      MvPolynomial.homogeneousComponent n h.choose
    else 0

end QuantumInvariant
