import Canon.Topology.ThreeManifold.Surgery.Invariant
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic

open scoped TensorProduct

noncomputable section

namespace BottomTangleDiagram

open FundamentalTangle

def positiveCurl : BottomTangleDiagram 1 where
  rows := [[localMax], [negative]]
  widths := by decide
  ends := by decide
  covers := by decide

def negativeCurl : BottomTangleDiagram 1 where
  rows := [[localMax], [positive]]
  widths := by decide
  ends := by decide
  covers := by decide

end BottomTangleDiagram

namespace HopfAlgebra

open Coalgebra

structure HenningsDatum (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] where
  finiteDimensional : FiniteDimensional k H
  R : H ⊗[k] H
  v : H
  isRibbon : IsRibbon R v
  antipode_bijective : Function.Bijective (antipode k : H →ₗ[k] H)
  balancing : Hˣ
  balancing_mul : (balancing : H) * v = drinfeldElement R
  integral : Module.Dual k H
  integral_ne_zero : integral ≠ 0
  integral_left (x : H) :
    TensorProduct.rid k H (integral.lTensor H (comul x)) = integral x • (1 : H)
  integral_mul (x y : H) : integral (x * y) = integral (y * antipode k (antipode k x))
  normaliser : kˣ
  hkrValue_positiveCurl (m : ℕ) (r' r'' : Fin m → H) (hR : ∑ a, r' a ⊗ₜ[k] r'' a = R) :
    hkrValue antipode_bijective balancing integral r' r'' R hR
      BottomTangleDiagram.positiveCurl = normaliser
  hkrValue_negativeCurl (m : ℕ) (r' r'' : Fin m → H) (hR : ∑ a, r' a ⊗ₜ[k] r'' a = R) :
    hkrValue antipode_bijective balancing integral r' r'' R hR
      BottomTangleDiagram.negativeCurl = ((normaliser⁻¹ : kˣ) : k)

namespace HenningsDatum

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

def henningsValue (d : HenningsDatum k H) {m : ℕ} (r' r'' : Fin m → H)
    (hR : ∑ a, r' a ⊗ₜ[k] r'' a = d.R) {n : ℕ} (D : BottomTangleDiagram n) : k :=
  hkrValue d.antipode_bijective d.balancing d.integral r' r'' d.R hR D *
    ((d.normaliser ^ (-D.linkingMatrix.signature) : kˣ) : k)

end HenningsDatum

end HopfAlgebra
