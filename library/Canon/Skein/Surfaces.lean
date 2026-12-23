import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.UnitInterval

open Complex Set Topology unitInterval

namespace Canon.Skein

abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

noncomputable def toDisc (z : ℂ) : Disc :=
  ⟨z / ((max 1 ‖z‖ : ℝ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    exact div_le_one_of_le₀ (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))⟩

noncomputable def polygonEdgeCode (g : ℕ) (z : ℂ) : Option (ℕ × Bool × ℝ) :=
  let u := 4 * g * Int.fract (arg z / (2 * Real.pi))
  let k := ⌊u⌋₊
  if Int.fract u = 0 then none
  else some (k / 4, k % 2 == 1, if k % 4 < 2 then Int.fract u else 1 - Int.fract u)

noncomputable def polygonCode (g : ℕ) (x : Disc) : ℂ ⊕ Option (ℕ × Bool × ℝ) :=
  if ‖(x : ℂ)‖ < 1 then .inl x else .inr (polygonEdgeCode g x)

def ClosedSurface (g : ℕ) : Type := Quotient (Setoid.ker (polygonCode g))

instance (g : ℕ) : TopologicalSpace (ClosedSurface g) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (polygonCode g))))

structure FiniteTypeSurface where
  genus : ℕ
  punctures : Finset (ClosedSurface genus)

namespace FiniteTypeSurface

def Carrier (F : FiniteTypeSurface) : Type := {x : ClosedSurface F.genus // x ∉ F.punctures}

instance (F : FiniteTypeSurface) : TopologicalSpace F.Carrier :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : CoeSort FiniteTypeSurface Type := ⟨Carrier⟩

def IsPeripheral {F : FiniteTypeSurface} (γ : C(Circle, F)) : Prop :=
  ∃ e : Disc → ClosedSurface F.genus, IsEmbedding e ∧
    (∀ z : Circle, e (toDisc z) = (γ z).1) ∧ ∃! v, v ∈ F.punctures ∧ v ∈ range e

end FiniteTypeSurface

def IsLoopIsotopy {X : Type} [TopologicalSpace X] (H : C(I × Circle, X)) (f g : Circle → X) :
    Prop :=
  (∀ t, IsEmbedding fun z => H (t, z)) ∧ (∀ z, H (0, z) = f z) ∧ ∀ z, H (1, z) = g z

def CurveRel {X : Type} [TopologicalSpace X] (f g : C(Circle, X)) : Prop :=
  IsEmbedding f ∧ IsEmbedding g ∧
    ∃ H : C(I × Circle, X), IsLoopIsotopy H f g ∨ IsLoopIsotopy H f fun z => g z⁻¹

def Curve (F : FiniteTypeSurface) : Type :=
  Quot fun f g : {f : C(Circle, F) // IsEmbedding f} => CurveRel f.1 g.1

structure BorderedSurface where
  genus : ℕ
  holes : ℕ
  hole : Fin holes → Disc → ClosedSurface genus
  isEmbedding_hole : ∀ i, IsEmbedding (hole i)
  pairwise_disjoint_hole : Pairwise fun i j => Disjoint (range (hole i)) (range (hole j))

namespace BorderedSurface

def Carrier (S : BorderedSurface) : Type :=
  {x : ClosedSurface S.genus // ∀ i (z : Disc), ‖(z : ℂ)‖ < 1 → S.hole i z ≠ x}

instance (S : BorderedSurface) : TopologicalSpace S.Carrier :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def boundary (S : BorderedSurface) : Set S.Carrier :=
  {x | ∃ i, ∃ z : Disc, ‖(z : ℂ)‖ = 1 ∧ S.hole i z = x.1}

def boundaryRank (S : BorderedSurface) : ℕ :=
  if S.genus = 0 ∧ S.holes = 2 then 1 else S.holes

end BorderedSurface

structure MarkedSurface where
  surface : BorderedSurface
  marks : Finset surface.Carrier
  marks_subset_boundary : ∀ x ∈ marks, x ∈ surface.boundary

def twicePuncturedDisk : Set ℂ := Metric.closedBall 0 4 \ (Metric.ball (-2) 1 ∪ Metric.ball 2 1)

def alpha0 : Set ℂ := ofReal '' Icc (-1) 1

def alpha1 : Set ℂ := ofReal '' Icc (-4) (-3)

def alpha2 : Set ℂ := ofReal '' Icc 3 4

def alpha3 : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc (-4) 4

def firstFoot (g h : ℕ) : ℕ :=
  if h < 2 * g then 4 * (h / 2) + h % 2 else 4 * g + 2 * (h - 2 * g)

def secondFoot (g h : ℕ) : ℕ :=
  if h < 2 * g then 4 * (h / 2) + h % 2 + 2 else 4 * g + 2 * (h - 2 * g) + 1

noncomputable def footPoint (m j : ℕ) (s : I) : Disc :=
  toDisc (Circle.exp (2 * Real.pi * (j + 1 / 4 + (s : ℝ) / 2) / (2 * m)))

inductive HandleGlue (g k : ℕ) : Disc ⊕ (Fin (2 * g + k) × I × I) →
    Disc ⊕ (Fin (2 * g + k) × I × I) → Prop
  | first (h : Fin (2 * g + k)) (s : I) :
      HandleGlue g k (.inl (footPoint (2 * g + k) (firstFoot g h) s)) (.inr (h, 0, s))
  | second (h : Fin (2 * g + k)) (s : I) :
      HandleGlue g k (.inl (footPoint (2 * g + k) (secondFoot g h) (σ s))) (.inr (h, 1, s))

def HandleSurface (g k : ℕ) : Type := Quot (HandleGlue g k)

instance (g k : ℕ) : TopologicalSpace (HandleSurface g k) :=
  inferInstanceAs (TopologicalSpace (Quot (HandleGlue g k)))

noncomputable def torusChart (u w : ℝ) : ClosedSurface 1 :=
  let a := u - round u
  let b := w - round w
  let z : ℂ := ⟨a - b, a + b⟩
  Quotient.mk _ (toDisc (z * ((|a - b| + |a + b|) / ‖z‖ : ℝ)))

noncomputable def pqCurve (p q : ℤ) (s : ℝ) : ClosedSurface 1 := torusChart (s * p) (s * q)

def det2 (p q r s : ℤ) : ℤ := !![p, q; r, s].det

@[simp] lemma det2_eq (p q r s : ℤ) : det2 p q r s = p * s - q * r :=
  Matrix.det_fin_two_of _ _ _ _

end Canon.Skein
