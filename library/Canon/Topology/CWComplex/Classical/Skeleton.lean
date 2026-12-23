import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup


universe u v

open Metric Set Topology

namespace EuclideanSpace

def closedUnitDisk (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1

def openUnitDisk (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1

end EuclideanSpace

namespace Topology

def IsOpenCell (n : ℕ) (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty (Y ≃ₜ EuclideanSpace.openUnitDisk n)

noncomputable def RelCWComplex.dimension {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) {D : Set X} [RelCWComplex C D] : ℕ∞ :=
  sInf {n : ℕ∞ | (skeleton C n : Set X) = C}

end Topology

namespace ContinuousMap

def IsCWApproximation {X : Type u} {Y : Type v} [TopologicalSpace X] [CWSpace X]
    [TopologicalSpace Y] (f : ContinuousMap X Y) : Prop :=
  Function.Bijective (ZerothHomotopy.lift (fun x : X => ZerothHomotopy.mk (f x))
    (fun _ _ γ => ZerothHomotopy.sound <| γ.map f.continuous)) ∧
  ∀ (n : ℕ) (z : X), Function.Bijective (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) (f z))
    (fun p => (⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩ : GenLoop (Fin n) Y (f z)))
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap f⟩) :
    HomotopyGroup (Fin n) X z → HomotopyGroup (Fin n) Y (f z))

end ContinuousMap

namespace LensSpace

noncomputable def diagRotation (p : ℕ+) (q k : ℤ) (w : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ k * w 0,
    Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (q * k) * w 1]

end LensSpace

def LensSpace (p : ℕ+) (q : ℤ) (_h : IsCoprime (p : ℤ) q) : Type :=
  Quot fun x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    ∃ k : ℤ, (y : EuclideanSpace ℂ (Fin 2)) = LensSpace.diagRotation p q k x

namespace LensSpace

instance (p : ℕ+) (q : ℤ) (h : IsCoprime (p : ℤ) q) : TopologicalSpace (LensSpace p q h) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def mk (p : ℕ+) (q : ℤ) (h : IsCoprime (p : ℤ) q) :
    C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace p q h) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

noncomputable def baseCell (p : ℕ+) : ℕ → Set (EuclideanSpace ℂ (Fin 2))
  | 0 => {!₂[0, 1]}
  | 1 => {x | x 0 = 0 ∧
      ∃ θ ∈ Icc 0 (2 * Real.pi / (p : ℕ)), x 1 = Complex.exp ((θ : ℂ) * Complex.I)}
  | 2 => {x | ‖x‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x 0 = r}
  | 3 => {x | ‖x‖ = 1 ∧ ∃ θ ∈ Icc 0 (2 * Real.pi / (p : ℕ)), ∃ r : ℝ, 0 ≤ r ∧
      x 0 = r * Complex.exp ((θ : ℂ) * Complex.I)}
  | _ + 4 => ∅

structure EquivariantCWStructure (p : ℕ+) (q : ℤ) where
  [cwComplex : CWComplex (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)]
  cellEquiv (n : ℕ) :
    n ≤ 3 → RelCWComplex.cell (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) n ≃ ZMod p
  isEmpty_cell (n : ℕ) :
    3 < n → IsEmpty (RelCWComplex.cell (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) n)
  closedCell_eq (n : ℕ) (hn : n ≤ 3) (k : ZMod p) :
    RelCWComplex.closedCell n ((cellEquiv n hn).symm k) =
      diagRotation p q (k.val : ℤ) '' baseCell p n

end LensSpace
