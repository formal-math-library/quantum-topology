/-
Tests for `Canon.Published2.RozanskyWitten.SymplecticTensors`.
-/
import Canon.Published2.RozanskyWitten.SymplecticTensors
import Canon.Lemmas.Links2.HolomorphicConnection.VectorSpace
import Canon.Lemmas.Links2.RozanskyWitten.Plane
import Canon.Lemmas.RozanskyWitten.Representatives

/-!
# Tests for the tensors of a holomorphic symplectic manifold

* The matrix `ε^{ij}` inverts `ε_{ij}`, is antisymmetric and depends holomorphically on the point;
  it changes with the chart as a bivector does.  For `c dz₁ ∧ dz₂` it is computed.
* The lowered curvatures are exactly the representatives of the Atiyah class with lowered index, and
  a lowered curvature vanishes only with the curvature.
* The lowered torsion is alternating in the last two slots, and vanishes only with the torsion.
-/

namespace Published2.RozanskyWitten.SymplecticTensorsSanity

open scoped Manifold ContDiff Matrix ComplexConjugate
open Manifold HolomorphicConnection
open _root_.RozanskyWitten (Coord coordMatrix twoFormMatrix)

set_option maxSynthPendingDepth 3

noncomputable section

/-- A vector with which all vectors pair to zero is zero. -/
theorem eq_zero_of_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : E [⋀^Fin 2]→L[ℂ] ℂ} (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) (w : E)
    (h : ∀ v, s ![v, w] = 0) : w = 0 := by
  refine hs w fun v => ?_
  have h' := s.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h'
  exact h'.trans (neg_eq_zero.2 (h v))

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℂ, Coord m) ω Y] {σ : (y : Y) → TangentSpace 𝓘(ℂ, Coord m) y [⋀^Fin 2]→L[ℂ] ℂ}

section Inverse

/-- The matrix of the components of a 2-form in a chart. -/
def components (σ : (y : Y) → TangentSpace 𝓘(ℂ, Coord m) y [⋀^Fin 2]→L[ℂ] ℂ) (a : Y)
    (z : Coord m) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => twoFormInChart a σ z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The two matrices are inverse to each other. -/
theorem inverseForm_mul_components (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : Y} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    inverseForm σ hσ a z * components σ a z = 1 ∧ components σ a z * inverseForm σ hσ a z = 1 :=
  have h := _root_.RozanskyWitten.isUnit_det_twoFormInChart hσ hz
  ⟨Matrix.nonsing_inv_mul _ h, Matrix.mul_nonsing_inv _ h⟩

/-- The inverse is antisymmetric. -/
theorem inverseForm_antisymm (hσ : IsNondegenerateHolomorphicTwoForm σ) (a : Y) (z : Coord m)
    (i j : Fin m) : inverseForm σ hσ a z j i = -inverseForm σ hσ a z i j :=
  _root_.RozanskyWitten.bivectorInChart_antisymm a z i j

/-- The inverse is holomorphic. -/
theorem contDiffAt_inverseForm (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : Y} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (i j : Fin m) :
    ContDiffAt ℂ ω (fun w => inverseForm σ hσ a w i j) z :=
  contDiffAt_pi.1 (contDiffAt_pi.1 (_root_.RozanskyWitten.contDiffAt_bivectorInChart hσ hz) i) j

/-- The inverse changes with the chart as a bivector does. -/
theorem inverseForm_chartChange (hσ : IsNondegenerateHolomorphicTwoForm σ) {a b : Y} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) :
    inverseForm σ hσ b (chartChange a b z) = coordMatrix (chartChangeDeriv a b z) *
      inverseForm σ hσ a z * (coordMatrix (chartChangeDeriv a b z))ᵀ :=
  (_root_.RozanskyWitten.bivectorInChart_eq_chartChange hσ hz).symm

/-- In the chart at the point it is the bivector with which the forms of diagrams are contracted. -/
theorem inverseForm_extChartAt (hσ : IsNondegenerateHolomorphicTwoForm σ) (y : Y) :
    inverseForm σ hσ y (extChartAt 𝓘(ℂ, Coord m) y y) = _root_.RozanskyWitten.poissonBivector σ y :=
  _root_.RozanskyWitten.bivectorInChart_center y

/-- The inverse of `c dz₁ ∧ dz₂`. -/
theorem inverseForm_areaForm {c : ℂ} (hc : c ≠ 0) (a z : Plane) :
    inverseForm (Y := Plane) (fun _ => areaForm c) (isNondegenerateHolomorphicTwoForm_areaForm hc)
      a z = !![0, -c⁻¹; c⁻¹, 0] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [twoFormInChart_vectorSpace]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, areaForm_apply]
  fin_cases i <;> fin_cases j <;> simp [hc]

end Inverse

section Curvature

variable {Γ : Y → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The values of the lowered curvature. -/
theorem loweredCurvature_apply (hΓ : IsConnectionOneZero Γ) (y : Y) (u : Fin 1 → Coord m)
    (v : Fin 3 → Coord m) :
    (show Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3 from loweredCurvature σ Γ hΓ y) u v =
      (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ y) ![v 0,
        (show Coord m [⋀^Fin 1]→L[ℝ] (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) from
          atiyahForm Γ y) u (v 1) (v 2)] := rfl

/-- The lowered curvatures are the representatives of the Atiyah class with lowered index. -/
theorem isThetaRepresentative_iff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (Φ : (y : Y) → TangentSpace 𝓘(ℝ, Coord m) y [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3) :
    _root_.RozanskyWitten.IsThetaRepresentative σ Φ ↔
      ∃ (Γ : Y → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (hΓ : IsConnectionOneZero Γ),
        Φ = loweredCurvature σ Γ hΓ :=
  (_root_.RozanskyWitten.isThetaRepresentative_iff hσ).trans
    ⟨fun ⟨Γ, hΓ, e⟩ => ⟨Γ, hΓ, e⟩, fun ⟨Γ, hΓ, e⟩ => ⟨Γ, hΓ, e⟩⟩

/-- The lowered curvature vanishes where the curvature does and nowhere else. -/
theorem loweredCurvature_eq_zero_iff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (y : Y) : loweredCurvature σ Γ hΓ y = 0 ↔ atiyahForm Γ y = 0 := by
  constructor
  · intro h
    refine ContinuousAlternatingMap.ext fun u => ContinuousLinearMap.ext fun v =>
      ContinuousLinearMap.ext fun w => eq_zero_of_pairing (hσ.2 y) _ fun v₀ => ?_
    exact (loweredCurvature_apply (σ := σ) hΓ y u ![v₀, v, w]).symm.trans
      (DFunLike.congr_fun (DFunLike.congr_fun h u) ![v₀, v, w])
  · intro h
    refine ContinuousAlternatingMap.ext fun u => ContinuousMultilinearMap.ext fun v => ?_
    refine (loweredCurvature_apply (σ := σ) hΓ y u v).trans ?_
    rw [h]
    exact map_zero (_root_.RozanskyWitten.pairing (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ y) (v 0))

end Curvature

section Torsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ} {Γ : X → E →L[ℂ] E →L[ℂ] E}

/-- The values of the lowered torsion. -/
theorem loweredTorsion_apply (hΓ : IsConnectionOneZero Γ) (x : X) (v : Fin 3 → E) :
    loweredTorsion σ Γ hΓ x v =
      (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![v 0, Γ x (v 1) (v 2) - Γ x (v 2) (v 1)] := rfl

/-- The lowered torsion vanishes where the torsion does and nowhere else. -/
theorem loweredTorsion_eq_zero_iff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (x : X) : loweredTorsion σ Γ hΓ x = 0 ↔ torsion Γ hΓ x = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      eq_zero_of_pairing (E := E) (hσ.2 x) _ fun v₀ => ?_
    exact DFunLike.congr_fun h ![v₀, v, w]
  · intro h
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [loweredTorsion, h]
    exact map_zero (_root_.RozanskyWitten.pairing (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) (v 0))

end Torsion

section Plane

/-- The lowered curvature of a connection on the plane. -/
theorem loweredCurvature_planeSymbols (c : ℂ) (z u : Plane) (v : Fin 3 → Plane) :
    (show Plane [⋀^Fin 1]→L[ℝ] CovariantTensor Plane 3 from
      loweredCurvature (fun _ => areaForm c) planeSymbols isConnectionOneZero_planeSymbols z)
        (fun _ => u) v = c * (conj (u 0) * v 1 0) * (v 0 0 * v 2 1 - v 0 1 * v 2 0) := by
  refine (loweredCurvature_apply isConnectionOneZero_planeSymbols z (fun _ => u) v).trans ?_
  rw [atiyahForm_planeSymbols]
  refine (areaForm_apply c _ _).trans ?_
  simp
  ring

/-- The lowered torsion of a connection on the plane. -/
theorem loweredTorsion_planeSymbols (c : ℂ) (z : Plane) (v : Fin 3 → Plane) :
    loweredTorsion (fun _ => areaForm c) planeSymbols isConnectionOneZero_planeSymbols z v =
      c * conj (z 0) * v 0 0 * (v 1 0 * v 2 1 - v 1 1 * v 2 0) := by
  refine (loweredTorsion_apply isConnectionOneZero_planeSymbols z v).trans ?_
  refine (areaForm_apply c _ _).trans ?_
  simp [planeSymbols]
  ring

end Plane

end

end Published2.RozanskyWitten.SymplecticTensorsSanity
