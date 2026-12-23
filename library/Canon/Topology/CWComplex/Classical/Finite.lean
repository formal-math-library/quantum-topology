import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Canon.Topology.CWComplex.Classical.Basic


open Set Metric ComplexConjugate

universe u

noncomputable section

namespace Topology

/-- A *finite CW space*: a CW space with only finitely many cells, in the sense of Mathlib's
`Topology.RelCWComplex.Finite`.

See more: standard textbooks
Convention: this is the complex `K` of a finite CW pair `(K, L)`; the closed `n`-disc of a characteristic map is the closed unit ball of the sup norm on `Fin n → ℝ`, the closed cube with both ends `-1` and `1`, which is homeomorphic to `Dⁿ`. -/
class FiniteCWSpace (X : Type*) [TopologicalSpace X] extends CWSpace X where
  [finite : RelCWComplex.Finite (univ : Set X)]

attribute [instance] FiniteCWSpace.finite

def AttachCell {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y)) : Type _ :=
  Quot fun a b : Y ⊕ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      a = .inr ⟨x, sphere_subset_closedBall x.2⟩ ∧ b = .inl (φ x)

namespace AttachCell

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}
  (φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Y))

instance : TopologicalSpace (AttachCell φ) := inferInstanceAs (TopologicalSpace (Quot _))

def mk : Y ⊕ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → AttachCell φ := Quot.mk _

end AttachCell

structure FiniteCellComplex (X : Type u) [TopologicalSpace X] where
  length : ℕ
  dim : Fin length → ℕ
  stage : Fin (length + 1) → Set X
  stage_last : stage (Fin.last length) = univ
  finite_stage_zero : (stage 0).Finite
  discreteTopology_stage_zero : DiscreteTopology (stage 0)
  attach (i : Fin length) : C(sphere (0 : EuclideanSpace ℝ (Fin (dim i))) 1, stage i.castSucc)
  homeomorph (i : Fin length) : AttachCell (attach i) ≃ₜ stage i.succ
  homeomorph_inl (i : Fin length) (y : stage i.castSucc) :
    (homeomorph i (AttachCell.mk _ (.inl y)) : X) = y

def OrientableSurface.edgePoint (g j : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * (j + t) / (4 * g)) * Complex.I)

def OrientableSurface.Gluing (g : ℕ) (p q : closedBall (0 : ℂ) 1) : Prop :=
  (g = 0 ∧ ‖(p : ℂ)‖ = 1 ∧ (q : ℂ) = conj (p : ℂ)) ∨
    ∃ l < g, ∃ e < 2, ∃ t ∈ Icc (0 : ℝ) 1,
      (p : ℂ) = edgePoint g (4 * l + e) t ∧ (q : ℂ) = edgePoint g (4 * l + e + 2) (1 - t)

def OrientableSurface (g : ℕ) : Type := Quot (OrientableSurface.Gluing g)

namespace OrientableSurface

instance (g : ℕ) : TopologicalSpace (OrientableSurface g) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def mk (g : ℕ) : closedBall (0 : ℂ) 1 → OrientableSurface g := Quot.mk _

end OrientableSurface

def SphereWithArc.north : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by
    simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩

def SphereWithArc.south : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 (-1), by
    simp only [Fin.isValue, mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_neg, norm_one]⟩

def SphereWithArc : Type :=
  Quot fun a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕ unitInterval ↦
    (a = .inr 0 ∧ b = .inl SphereWithArc.north) ∨ (a = .inr 1 ∧ b = .inl SphereWithArc.south)

namespace SphereWithArc

instance : TopologicalSpace SphereWithArc := inferInstanceAs (TopologicalSpace (Quot _))

def mk : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕ unitInterval → SphereWithArc := Quot.mk _

def arcB : Set SphereWithArc := mk '' (Sum.inl '' {p | p.1 1 = 0 ∧ 0 ≤ p.1 0})

end SphereWithArc

end Topology
