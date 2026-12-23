/-
Tests for the covariant derivative of matrix-valued functions, its iterates along a frame, and the
components of the curvature.
-/
import Canon.Published3.Gauge.CovariantDerivative
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Links3.Gauge.ConnectionOn
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for covariant derivatives along a frame

The covariant derivative is a derivation of the algebra of matrices, it is compatible with gauge
transformations, and over the whole space it is the value of the covariant exterior derivative of
`Gauge.Connection`.  The commutator of two covariant derivatives in coordinate directions is the
commutator with the component of the curvature.  Constant forms with matrices that do not commute
give values of the derivative, of the iterated derivatives in both orders, and of the curvature.
-/

noncomputable section

namespace Published3.Gauge.CovariantDerivativeSanity

open _root_.Gauge Set
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

section Derivative

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The covariant derivative satisfies the product rule. -/
theorem covariantDerivative_mul (A : DomainConnection G s) (v : E → E) {X Y : E → 𝔸} {x : E}
    (hx : x ∈ s) (hX : DifferentiableWithinAt ℝ X s x) (hY : DifferentiableWithinAt ℝ Y s x) :
    covariantDerivative A v (fun y => X y * Y y) x =
      covariantDerivative A v X x * Y x + X x * covariantDerivative A v Y x := by
  have h := (hX.hasFDerivWithinAt.mul' hY.hasFDerivWithinAt).fderivWithin (A.uniqueDiffOn x hx)
  have h' : fderivWithin ℝ (fun y => X y * Y y) s x (v x) =
      X x * fderivWithin ℝ Y s x (v x) + fderivWithin ℝ X s x (v x) * Y x := by
    refine (congrArg (fun L : E →L[ℝ] 𝔸 => L (v x)) h).trans ?_
    simp
  simp only [covariantDerivative, h', Ring.lie_def]
  noncomm_ring

/-- Over the whole space the covariant derivative along `v` is the value on `v` of the covariant
exterior derivative `d_A X = dX + [A, X]` of `Gauge.Connection`. -/
theorem covariantDerivative_eq_covariantExtDeriv (A : Connection 𝓘(ℝ, E) E G)
    (B : DomainConnection G (univ : Set E)) (hB : ∀ x v, B.form x v = A x ![v]) (v : E → E)
    {X : E → 𝔸} {x : E} (hX : DifferentiableAt ℝ X x) :
    covariantDerivative B v X x = A.covariantExtDeriv
      (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0)
        (X y)) x ![v x] := by
  have h1 := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, E)) X x hX.mdifferentiableAt (v x)
  have h2 := Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, E)) (M := E) (commutator 𝔸) A.toFun
    (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0)
      (X y)) x (v x)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2).symm
  rw [covariantDerivative, fderivWithin_univ, hB, mfderiv_eq_fderiv]
  rfl

/-- The covariant derivative is compatible with gauge transformations: if the form of `B` is
`g⁻¹ A g + g⁻¹ dg`, then `g⁻¹ X g` has the derivative `g⁻¹ (D X) g`. -/
theorem covariantDerivative_gauge {A B : DomainConnection G s} {g h X : E → 𝔸} {v : E → E} {x : E}
    (hx : x ∈ s) (hg : DifferentiableWithinAt ℝ g s x) (hh : DifferentiableWithinAt ℝ h s x)
    (hX : DifferentiableWithinAt ℝ X s x) (hhg : ∀ y ∈ s, h y * g y = 1)
    (hgh : ∀ y ∈ s, g y * h y = 1)
    (hB : B.form x (v x) = h x * A.form x (v x) * g x + h x * fderivWithin ℝ g s x (v x)) :
    covariantDerivative B v (fun y => h y * X y * g y) x =
      h x * covariantDerivative A v X x * g x := by
  have hu := A.uniqueDiffOn x hx
  have h1 : fderivWithin ℝ h s x (v x) * g x + h x * fderivWithin ℝ g s x (v x) = 0 := by
    have e := (hh.hasFDerivWithinAt.mul' hg.hasFDerivWithinAt).fderivWithin hu
    have e' : fderivWithin ℝ (fun y => h y * g y) s x = 0 := by
      rw [fderivWithin_congr hhg (hhg x hx)]
      exact fderivWithin_const_apply 1
    have e'' := congrArg (fun L : E →L[ℝ] 𝔸 => L (v x)) (e.symm.trans e')
    simpa [add_comm] using e''
  have h2 : fderivWithin ℝ h s x (v x) = -(h x * fderivWithin ℝ g s x (v x) * h x) := by
    have e := congrArg (· * h x) (eq_neg_of_add_eq_zero_left h1)
    simpa [mul_assoc, hgh x hx] using e
  have h3 : fderivWithin ℝ (fun y => h y * X y * g y) s x (v x) =
      fderivWithin ℝ h s x (v x) * X x * g x + h x * fderivWithin ℝ X s x (v x) * g x +
        h x * X x * fderivWithin ℝ g s x (v x) := by
    have e := ((hh.hasFDerivWithinAt.mul' hX.hasFDerivWithinAt).mul'
      hg.hasFDerivWithinAt).fderivWithin hu
    refine (congrArg (fun L : E →L[ℝ] 𝔸 => L (v x)) e).trans ?_
    simp
    noncomm_ring
  have h4 := hgh x hx
  simp only [covariantDerivative, h3, h2, hB, Ring.lie_def]
  generalize fderivWithin ℝ g s x (v x) = γ
  generalize fderivWithin ℝ X s x (v x) = ξ
  generalize A.form x (v x) = a
  generalize h x = k at h4 ⊢
  generalize g x = g at h4 ⊢
  generalize X x = X
  have e1 : (k * a * g + k * γ) * (k * X * g) = k * a * X * g + k * γ * k * X * g := by
    calc (k * a * g + k * γ) * (k * X * g) = k * a * (g * k) * X * g + k * γ * k * X * g := by
          noncomm_ring
      _ = _ := by rw [h4, mul_one]
  have e2 : k * X * g * (k * a * g + k * γ) = k * X * a * g + k * X * γ := by
    calc k * X * g * (k * a * g + k * γ) = k * X * (g * k) * a * g + k * X * (g * k) * γ := by
          noncomm_ring
      _ = _ := by rw [h4, mul_one]
  rw [e1, e2]
  noncomm_ring

/-- Two covariant derivatives along constant vector fields. -/
theorem covariantDerivative_covariantDerivative (A : DomainConnection G s) {X : E → 𝔸} {x : E}
    (hx : x ∈ s) (hX : ContDiffOn ℝ 2 X s) (u v : E) :
    covariantDerivative A (fun _ => u) (covariantDerivative A (fun _ => v) X) x =
      fderivWithin ℝ (fderivWithin ℝ X s) s x u v + ⁅A.partialDeriv x u v, X x⁆ +
        ⁅A.form x v, fderivWithin ℝ X s x u⁆ + ⁅A.form x u, fderivWithin ℝ X s x v⁆ +
          ⁅A.form x u, ⁅A.form x v, X x⁆⁆ := by
  have hu := A.uniqueDiffOn
  have hX1 : DifferentiableWithinAt ℝ X s x := (hX x hx).differentiableWithinAt (by norm_num)
  have hX2 : DifferentiableWithinAt ℝ (fderivWithin ℝ X s) s x :=
    ((hX x hx).fderivWithin_right hu (by norm_num) hx).differentiableWithinAt one_ne_zero
  have hA : DifferentiableWithinAt ℝ A.form s x :=
    (A.smoothOn x hx).differentiableWithinAt (by simp)
  have e1 := hX2.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const v x s)
  have e2 := hA.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const v x s)
  have e := (e1.add ((e2.mul' hX1.hasFDerivWithinAt).sub
    (hX1.hasFDerivWithinAt.mul' e2))).fderivWithin (hu x hx)
  have e' := congrArg (fun L : E →L[ℝ] 𝔸 => L u) e
  have h : fderivWithin ℝ (covariantDerivative A (fun _ => v) X) s x u =
      fderivWithin ℝ (fderivWithin ℝ X s) s x u v + ⁅A.partialDeriv x u v, X x⁆ +
        ⁅A.form x v, fderivWithin ℝ X s x u⁆ := by
    refine e'.trans ?_
    simp [Ring.lie_def, DomainConnection.partialDeriv]
    noncomm_ring
  rw [covariantDerivative, h]
  simp only [covariantDerivative, Ring.lie_def]
  noncomm_ring

end Derivative

section Coordinates

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)}

/-- The frame of the coordinate vector fields. -/
def coordinateFrame (μ : ι) (_ : ι → ℝ) : ι → ℝ := Pi.single μ 1

/-- The components of the curvature in terms of the components of the form. -/
theorem coordinateCurvature_eq (A : DomainConnection G s) (hs : IsOpen s) {x : ι → ℝ} (hx : x ∈ s)
    (μ ν : ι) :
    coordinateCurvature A μ ν x =
      fderiv ℝ (fun y => A.form y (Pi.single ν 1)) x (Pi.single μ 1) -
        fderiv ℝ (fun y => A.form y (Pi.single μ 1)) x (Pi.single ν 1) +
          ⁅A.form x (Pi.single μ 1), A.form x (Pi.single ν 1)⁆ := by
  have hA : DifferentiableAt ℝ A.form x :=
    ((A.smoothOn x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  simp [coordinateCurvature, DomainConnection.curvature, DomainConnection.partialDeriv,
    fderivWithin_of_isOpen hs hx, fderiv_clm_apply hA (differentiableAt_const _), Ring.lie_def]

/-- The commutator of the covariant derivatives in two coordinate directions is the commutator
with the component of the curvature. -/
theorem iteratedCovariantDerivative_sub_swap (A : DomainConnection G s) (hs : IsOpen s)
    {X : (ι → ℝ) → 𝔸} {x : ι → ℝ} (hx : x ∈ s) (hX : ContDiffOn ℝ 2 X s) (μ ν : ι) :
    iteratedCovariantDerivative A coordinateFrame [μ, ν] X x -
      iteratedCovariantDerivative A coordinateFrame [ν, μ] X x =
        ⁅coordinateCurvature A μ ν x, X x⁆ := by
  have h := covariantDerivative_covariantDerivative A hx hX
  have h1 := h (Pi.single μ 1) (Pi.single ν 1)
  have h2 := h (Pi.single ν 1) (Pi.single μ 1)
  have hsymm : fderivWithin ℝ (fderivWithin ℝ X s) s x (Pi.single μ 1) (Pi.single ν 1) =
      fderivWithin ℝ (fderivWithin ℝ X s) s x (Pi.single ν 1) (Pi.single μ 1) :=
    (hX x hx).isSymmSndFDerivWithinAt (by simp) A.uniqueDiffOn
      (subset_closure (hs.interior_eq.symm ▸ hx)) hx _ _
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  rw [hsymm]
  simp only [coordinateCurvature, DomainConnection.curvature, Ring.lie_def]
  noncomm_ring

/-- The components of the curvature of a connection with constant components. -/
theorem coordinateCurvature_constant (a : ι → 𝔸) (x : ι → ℝ) (μ ν : ι) :
    coordinateCurvature (constantConnection a) μ ν x = a μ * a ν - a ν * a μ :=
  constantConnection_curvature a x μ ν

/-- The covariant derivatives of a constant function for constant components. -/
theorem covariantDerivative_constant (a : ι → 𝔸) (X : 𝔸) (x : ι → ℝ) (μ : ι) :
    covariantDerivative (constantConnection a) (coordinateFrame μ) (fun _ => X) x =
      a μ * X - X * a μ := by
  simp only [covariantDerivative, coordinateFrame, constantConnection_form, Ring.lie_def]
  rw [fderivWithin_univ, fderiv_fun_const]
  simp

/-- The iterated covariant derivatives of a constant function for constant components: the last
index of the list acts first. -/
theorem iteratedCovariantDerivative_constant (a : ι → 𝔸) (X : 𝔸) (x : ι → ℝ) (μ ν : ι) :
    iteratedCovariantDerivative (constantConnection a) coordinateFrame [μ, ν] (fun _ => X) x =
      a μ * (a ν * X - X * a ν) - (a ν * X - X * a ν) * a μ := by
  have h : covariantDerivative (constantConnection a) (coordinateFrame ν) (fun _ => X) =
      fun _ => a ν * X - X * a ν := funext fun y => covariantDerivative_constant a X y ν
  refine Eq.trans ?_ (covariantDerivative_constant a (a ν * X - X * a ν) x μ)
  exact congrArg (fun Y => covariantDerivative (constantConnection a) (coordinateFrame μ) Y x) h

end Coordinates

section Values

open scoped Matrix.Norms.L2Operator

/-- The constant components `(0 1; 0 0)` and `(0 0; 1 0)` on the plane. -/
def planeConnection : DomainConnection (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))
    (univ : Set (Fin 2 → ℝ)) :=
  constantConnection ![!![0, 1; 0, 0], !![0, 0; 1, 0]]

/-- A value of the covariant derivative. -/
theorem covariantDerivative_plane : covariantDerivative planeConnection (coordinateFrame 0)
    (fun _ => !![0, 0; 1, 0]) 0 = !![1, 0; 0, -1] := by
  refine (covariantDerivative_constant _ _ _ _).trans ?_
  simp

/-- The derivatives along the two coordinate vectors do not commute: in one order they give twice
the matrix, in the other zero. -/
theorem iteratedCovariantDerivative_plane :
    iteratedCovariantDerivative planeConnection coordinateFrame [0, 1] (fun _ => !![0, 1; 0, 0]) 0 =
      !![0, 2; 0, 0] ∧
    iteratedCovariantDerivative planeConnection coordinateFrame [1, 0] (fun _ => !![0, 1; 0, 0]) 0 =
      0 := by
  constructor
  · refine (iteratedCovariantDerivative_constant _ _ _ _ _).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  · refine (iteratedCovariantDerivative_constant _ _ _ _ _).trans ?_
    simp

/-- The connection is not flat: the component of its curvature is the commutator. -/
theorem coordinateCurvature_plane :
    coordinateCurvature planeConnection 0 1 0 = !![1, 0; 0, -1] := by
  refine (coordinateCurvature_constant _ _ _ _).trans ?_
  simp

end Values

end Published3.Gauge.CovariantDerivativeSanity

end
