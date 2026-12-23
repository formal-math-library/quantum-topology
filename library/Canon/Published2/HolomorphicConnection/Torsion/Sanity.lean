/-
Tests for `Canon.Published2.HolomorphicConnection.Torsion`.
-/
import Canon.Published2.HolomorphicConnection.Torsion
import Canon.Lemmas.RozanskyWitten.Charts
import Canon.Lemmas.Links2.HolomorphicConnection.VectorSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Tests for the torsion of a connection on the holomorphic tangent bundle

* In every chart the torsion is the antisymmetric part of the Christoffel symbols of that chart.
* For the symbols of a covariant derivative of Mathlib it is the torsion of Mathlib.
* Of two connections that differ by a tensor the torsions differ by its antisymmetric part, so the
  connections without torsion differ by the symmetric tensors.
* The connection `∇v = dv + ∂f ⊗ v` of the plane has the torsion `∂f (u) v - ∂f (v) u`, which is
  zero exactly where `∂f` is.
-/

namespace Published2.HolomorphicConnection.TorsionSanity

open scoped Manifold ContDiff
open Manifold Set VectorField

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

section Pointwise

/-- The torsion is alternating. -/
theorem torsion_self {Γ : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ) (x : X)
    (u : TangentSpace 𝓘(ℂ, E) x) : torsion Γ hΓ x u u = 0 :=
  sub_self (Γ x u u)

/-- Of two connections that differ by the tensor `S`, the torsions differ by its antisymmetric
part. -/
theorem torsion_add {Γ S : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ)
    (hS : IsConnectionOneZero (Γ + S)) (x : X) (u v : TangentSpace 𝓘(ℂ, E) x) :
    torsion (Γ + S) hS x u v =
      torsion Γ hΓ x u v + (show TangentSpace 𝓘(ℂ, E) x from S x u v - S x v u) := by
  change Γ x u v + S x u v - (Γ x v u + S x v u) = Γ x u v - Γ x v u + (S x u v - S x v u)
  abel

/-- Of two connections, the first without torsion, the second has no torsion exactly when their
difference is symmetric. -/
theorem torsion_add_eq_zero_iff {Γ S : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ)
    (hS : IsConnectionOneZero (Γ + S)) (h : ∀ x, torsion Γ hΓ x = 0) :
    (∀ x, torsion (Γ + S) hS x = 0) ↔ ∀ x u v, S x u v = S x v u := by
  have key : ∀ x u v, torsion (Γ + S) hS x u v = S x u v - S x v u := fun x u v => by
    rw [torsion_add hΓ, h]
    exact zero_add _
  constructor
  · intro h' x u v
    exact sub_eq_zero.1 ((key x u v).symm.trans (by rw [h']; rfl))
  · intro h' x
    exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
      (key x u v).trans (sub_eq_zero.2 (h' x u v))

end Pointwise

section Charts

/-- The antisymmetric part of the Christoffel symbols in the chart at `a` is the torsion read in
that chart: the torsion is a tensor. -/
theorem christoffelInChart_sub_swap {Γ : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ)
    {a x : X} (hx : x ∈ (extChartAt 𝓘(ℂ, E) a).source) (u v : E) :
    christoffelInChart Γ a (extChartAt 𝓘(ℂ, E) a x) u v -
        christoffelInChart Γ a (extChartAt 𝓘(ℂ, E) a x) v u =
      tangentCoordChange 𝓘(ℂ, E) x a x
        (torsion Γ hΓ x (tangentCoordChange 𝓘(ℂ, E) a x x u)
          (tangentCoordChange 𝓘(ℂ, E) a x x v)) := by
  have hz : extChartAt 𝓘(ℂ, E) a x ∈ chartOverlap a x :=
    ⟨(extChartAt 𝓘(ℂ, E) a).map_source hx, by
      rw [mem_preimage, (extChartAt 𝓘(ℂ, E) a).left_inv hx]
      exact mem_extChartAt_source x⟩
  have hs := fderiv_fderiv_chartChange_symm hz u v
  rw [christoffelInChart_apply, christoffelInChart_apply]
  simp only [chartChangeDeriv, (extChartAt 𝓘(ℂ, E) a).left_inv hx]
  rw [hs, ← map_sub, add_sub_add_left_eq_sub]
  rfl

/-- A connection has no torsion exactly when its symbols are symmetric in every chart. -/
theorem torsion_eq_zero_iff {Γ : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ) :
    (∀ x, torsion Γ hΓ x = 0) ↔ ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u v : E,
      christoffelInChart Γ a z u v = christoffelInChart Γ a z v u := by
  constructor
  · intro h a z hz u v
    have h' := christoffelInChart_sub_swap hΓ ((extChartAt 𝓘(ℂ, E) a).map_target hz) u v
    rw [(extChartAt 𝓘(ℂ, E) a).right_inv hz, h] at h'
    exact sub_eq_zero.1 (h'.trans (map_zero _))
  · intro h x
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have h' := h x _ (mem_extChartAt_target x) u v
    rw [christoffelInChart_self] at h'
    exact sub_eq_zero.2 h'

end Charts

section Mathlib

omit [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] [TopologicalSpace X] in
/-- The bracket of two constant fields is zero. -/
theorem lieBracketWithin_const (u w : E) (s : Set E) (z : E) :
    lieBracketWithin ℂ (fun _ => u) (fun _ => w) s z = 0 := by
  simp [lieBracketWithin_eq]

/-- Mathlib extends a tangent vector at `x` by constant components in the chart at `x`. -/
theorem mpullbackWithin_extend {x : X} (w : TangentSpace 𝓘(ℂ, E) x) :
    mpullbackWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm
      (FiberBundle.extend E w) (range 𝓘(ℂ, E)) =ᶠ[nhds (extChartAt 𝓘(ℂ, E) x x)]
      fun _ => (w : E) := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds (mem_extChartAt_target x)
  have : IsManifold 𝓘(ℂ, E) 1 X := IsManifold.of_le (n := ω) le_top
  filter_upwards [hn] with y hy
  have hs : (extChartAt 𝓘(ℂ, E) x).symm y ∈ (chartAt E x).source := by
    rw [← extChartAt_source 𝓘(ℂ, E)]
    exact (extChartAt 𝓘(ℂ, E) x).map_target hy
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℂ, E)) hs
  rw [(extChartAt 𝓘(ℂ, E) x).right_inv hy] at h
  have hw : (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x ⟨x, w⟩).2 = w := by
    have h' := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℂ, E))
      (mem_chart_source E x)
    rw [mfderiv_extChartAt_self] at h'
    refine Eq.trans ?_ (DFunLike.congr_fun h' w)
    rw [Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ (FiberBundle.mem_baseSet_trivializationAt' x)]
  have e : FiberBundle.extend E w ((extChartAt 𝓘(ℂ, E) x).symm y) =
      mfderivWithin 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x).symm (range 𝓘(ℂ, E)) y w := by
    rw [← h, FiberBundle.extend, hw]
    exact (Bundle.Trivialization.symmL_apply (R := ℂ) (F := E)
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x) hs (show E from w)).symm
  rw [mpullbackWithin_apply, e]
  exact (isInvertible_mfderivWithin_extChartAt_symm hy).inverse_apply_eq.2 rfl

/-- Coordinate fields commute. -/
theorem mlieBracket_extend {x : X} (u w : TangentSpace 𝓘(ℂ, E) x) :
    mlieBracket 𝓘(ℂ, E) (FiberBundle.extend E u) (FiberBundle.extend E w) x = 0 := by
  have h := Filter.EventuallyEq.lieBracketWithin_vectorField_eq
    (s := (extChartAt 𝓘(ℂ, E) x).symm ⁻¹' univ ∩ range 𝓘(ℂ, E)) (𝕜 := ℂ)
    ((mpullbackWithin_extend u).filter_mono nhdsWithin_le_nhds)
    (mpullbackWithin_extend u).self_of_nhds
    ((mpullbackWithin_extend w).filter_mono nhdsWithin_le_nhds)
    (mpullbackWithin_extend w).self_of_nhds
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply]
  exact (congrArg _ (h.trans (lieBracketWithin_const (E := E) u w _ _))).trans (map_zero _)

/-- Let `Γ` be the Christoffel symbols of a covariant derivative of Mathlib on the tangent bundle of
a complex manifold: `Γ x (v, w)` is the derivative at `x` along `v` of the field with the constant
components `w` in the chart at `x`.  Its torsion is that of Mathlib. -/
theorem torsion_eq_torsion [FiniteDimensional ℂ E] [CompleteSpace E] [IsManifold 𝓘(ℂ, E) 2 X]
    (cov : CovariantDerivative 𝓘(ℂ, E) E (TangentSpace 𝓘(ℂ, E) : X → Type _))
    {Γ : X → E →L[ℂ] E →L[ℂ] E} (hΓ : IsConnectionOneZero Γ)
    (h : ∀ (x : X) (v w : TangentSpace 𝓘(ℂ, E) x), Γ x v w = cov (FiberBundle.extend E w) x v)
    (x : X) : torsion Γ hΓ x = cov.torsion x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [cov.torsion_apply_eq_extend, mlieBracket_extend, sub_zero, FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self, ← h, ← h]
  rfl

end Mathlib

section Conformal

/-- The symbols `(u, v) ↦ θ (u) v` on the plane, for a one-form `θ`. -/
def conformal (θ : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ) (x : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (θ x).smulRight (ContinuousLinearMap.id ℂ (ℂ × ℂ))

/-- For a smooth form they are a connection. -/
theorem isConnectionOneZero_conformal {θ : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ} (hθ : ContDiff ℝ ∞ θ) :
    IsConnectionOneZero (conformal θ) := by
  rw [isConnectionOneZero_iff_contDiff]
  let A : (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ →L[ℂ] ℂ × ℂ)).flip
      (ContinuousLinearMap.id ℂ (ℂ × ℂ))
  exact (A.restrictScalars ℝ).contDiff.comp hθ

/-- The torsion is `θ (u) v - θ (v) u`. -/
theorem torsion_conformal {θ : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ} (hθ : ContDiff ℝ ∞ θ) (x u v : ℂ × ℂ) :
    torsion (conformal θ) (isConnectionOneZero_conformal hθ) x u v = θ x u • v - θ x v • u := rfl

/-- It is zero at the points where `θ` is zero and nowhere else. -/
theorem torsion_conformal_eq_zero_iff {θ : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ} (hθ : ContDiff ℝ ∞ θ)
    (x : ℂ × ℂ) : torsion (conformal θ) (isConnectionOneZero_conformal hθ) x = 0 ↔ θ x = 0 := by
  constructor
  · intro h
    have h1 : θ x (1, 0) • (0, 1) - θ x (0, 1) • (1, 0) = (0 : ℂ × ℂ) :=
      DFunLike.congr_fun (DFunLike.congr_fun h ((1 : ℂ), (0 : ℂ))) ((0 : ℂ), (1 : ℂ))
    have h2 : θ x (1, 0) = 0 := by simpa using congrArg Prod.snd h1
    have h3 : θ x (0, 1) = 0 := by simpa using congrArg Prod.fst h1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_add,
      map_smul, map_smul, h2, h3]
    simp
  · intro h
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    refine (torsion_conformal hθ x u v).trans ?_
    rw [h]
    exact (congrArg₂ (· - ·) (zero_smul ℂ (v : ℂ × ℂ)) (zero_smul ℂ (u : ℂ × ℂ))).trans (sub_self 0)

end Conformal

end

end Published2.HolomorphicConnection.TorsionSanity
