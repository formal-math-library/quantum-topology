/-
Tests for the curve operators.
-/
import Canon.QuantumRep.CurveOperator
import Canon.Lemmas.QuantumRep.HeegaardOperators
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.Representation

/-!
# Tests for `QuantumRep.curveOperator`

* Links: `Op_k` of a framed link is its action through the collar.
* Algebra: `Op_k(1) = 1`, `Op_k(f g) = Op_k(f) Op_k(g)`, and `Op_k` is the natural representation
  of the skein algebra at `ζ_k` after specialisation.
* The root: the variable acts on the identity by `-exp(iπ/(2k))` and by no other number.
* The torus: the meridian multiplies the vacuum by `-2 cos(π/k)`, the longitude does not kill it
  for `k ≥ 3`, and one twist multiplies by `exp(-3πi/(2k))`.
* The operator space: `Op_k` factors through the skeins modulo the radical.
-/

namespace QuantumRep

open scoped Manifold ContDiff LaurentPolynomial
open Skein WRT

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The curve operator of a framed link is the action of that link at `ζ_k` through the
collar. -/
theorem curveOperator_mk (s : HeegaardSplitting oF g) (k : ℕ)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    curveOperator s k (SkeinModule.mk (thickenedOrientation oF) ℂ[T;T⁻¹] laurentVariable L) =
      skeinOperator s ℂ _ (SkeinModule.mk (thickenedOrientation oF) ℂ _ L) :=
  congrArg (skeinOperator s ℂ (levelRoot k)) (SkeinModule.specialize_mk _ _ L)

/-- The curve operator of the unit is the identity of the space. -/
theorem curveOperator_one (s : HeegaardSplitting oF g) (k : ℕ) :
    curveOperator s k (1 : SkeinAlgebra oF ℂ[T;T⁻¹] laurentVariable) = 1 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ (levelRoot k)
  change skeinOperator s ℂ (levelRoot k) (SkeinModule.specialize (thickenedOrientation oF)
    (levelRoot k) 1) = 1
  rw [SkeinAlgebra.specialize_one, ← hρ]
  exact map_one ρ

/-- Stacking of skeins goes to composition of operators. -/
theorem curveOperator_mul (s : HeegaardSplitting oF g) (k : ℕ)
    (f f' : SkeinAlgebra oF ℂ[T;T⁻¹] laurentVariable) :
    curveOperator s k (f * f') = curveOperator s k f * curveOperator s k f' := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ (levelRoot k)
  change skeinOperator s ℂ (levelRoot k) (SkeinModule.specialize (thickenedOrientation oF)
    (levelRoot k) (f * f')) = _
  rw [SkeinAlgebra.specialize_mul, ← hρ]
  refine (map_mul ρ _ _).trans ?_
  rw [hρ, hρ]
  rfl

/-- `Op_k` is the representation of the skein algebra at `ζ_k`, composed with the
specialisation of the variable. -/
theorem exists_isRepresentation_curveOperator (s : HeegaardSplitting oF g) (k : ℕ) :
    ∃ ρ, IsRepresentation s ℂ _ ρ ∧
      ∀ f, curveOperator s k f = ρ (SkeinModule.specialize (thickenedOrientation oF) _ f) := by
  obtain ⟨ρ, hρ, -⟩ := s.existsUnique_isRepresentation ℂ (levelRoot k)
  exact ⟨ρ, hρ, fun f => (hρ.apply_eq_skeinOperator _).symm⟩

/-- The variable acts on the identity operator by `ζ_k = -exp(iπ/(2k))` and by no other
number. -/
theorem curveOperator_T_smul_one_iff (s : HeegaardSplitting oF g) (k : ℕ) (a : ℂ) :
    curveOperator s k ((LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) • 1) = a • curveOperator s k 1 ↔
      a = -Complex.exp (Real.pi * Complex.I / (2 * k)) := by
  have h1 := curveOperator_one s k
  rw [map_smulₛₗ, LaurentPolynomial.eval₂_T, zpow_one, h1, levelRoot, coe_wittenRoot]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← sub_eq_zero, ← sub_smul] at h
  rcases smul_eq_zero.1 h with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd (LinearMap.congr_fun h (BHMVSpace.ofLink s ℂ _ ∅))
      (s.mk_mk_empty_ne_zero ℂ _)

/-- `Op_k` factors through the operator space of the surface, the skeins modulo the radical. -/
theorem exists_linearMap_operatorSpace_curveOperator [IsEmpty (J.boundary F)]
    (s : HeegaardSplitting oF g) (k : ℕ) :
    ∃ Φ : OperatorSpace oF (∅ : Set F) (levelRoot k) 0 0 →ₗ[ℂ] _,
      ∀ f, Φ (laurentOperator oF (levelRoot k) 0 0 f) = curveOperator s k f := by
  obtain ⟨Φ, hΦ⟩ := s.exists_linearMap_operatorSpace (levelRoot k) 0 0
  refine ⟨Φ, fun f => LinearMap.congr_fun
    (SkeinModule.semilinearMap_ext (F := Φ.comp (laurentOperator oF (levelRoot k) 0 0))
      (G := curveOperator s k) fun L => ?_) f⟩
  rw [curveOperator_mk]
  obtain ⟨L', hL'⟩ := exists_shadow_eq_coe oF L
  change Φ (laurentOperator oF (levelRoot k) 0 0 _) = _
  rw [laurentOperator_mk oF (levelRoot k) 0 0 hL']
  exact hΦ L' L hL'.symm

end General

/-! ### The torus -/

section Torus

variable (s : HeegaardSplitting Surface.torusOrientation 1)

/-- The meridian of the first solid torus multiplies the vector of the empty link by
`-2 cos(π/k)`. -/
theorem curveOperator_meridian (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) (k : ℕ) :
    curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
        (torusCurve 0 1)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) =
      ((-(2 * Real.cos (Real.pi / k)) : ℝ) : ℂ) • BHMVSpace.ofLink s ℂ (levelRoot k) ∅ := by
  rw [curveClass, curveOperator_mk]
  exact Clifford.skeinOperator_meridian_wittenRoot s hl hb k

/-- For `k ≥ 3` the longitude sends the vector of the empty link to a vector that is not zero. -/
theorem curveOperator_longitude_ne_zero (hb : s.bicollar = Clifford.bicollar) {k : ℕ}
    (hk : 3 ≤ k) :
    curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
        (torusCurve 1 0)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) ≠ 0 := by
  rw [curveClass, curveOperator_mk]
  exact Clifford.skeinOperator_longitude_wittenRoot_ne_zero s hb hk

/-- The curve of slope `(1, 1)` sends the vector of the empty link to `exp(-3πi/(2k))` times
the image of that vector under the longitude. -/
theorem curveOperator_twist (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) (k : ℕ) :
    curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
        (torusCurve 1 1)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) =
      Complex.exp (-(3 * Real.pi * Complex.I / (2 * k))) •
        curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
          (torusCurve 1 0)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) := by
  rw [curveClass, curveClass, curveOperator_mk, curveOperator_mk]
  exact Clifford.skeinOperator_torusCurve_one_one_wittenRoot s hl hb k

/-- The operators of a splitting of the 3-sphere along the Clifford torus: on the vector of the
empty link the meridian is `-2 cos(π/k)`, the longitude is not zero for `k ≥ 3`, and one twist
of the longitude is `exp(-3πi/(2k))`. -/
theorem exists_curveOperator_torus :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, ∀ k : ℕ,
      curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
          (torusCurve 0 1)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) =
        ((-(2 * Real.cos (Real.pi / k)) : ℝ) : ℂ) • BHMVSpace.ofLink s ℂ (levelRoot k) ∅ ∧
      (3 ≤ k → curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
          (torusCurve 1 0)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) ≠ 0) ∧
      curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
          (torusCurve 1 1)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) =
        Complex.exp (-(3 * Real.pi * Complex.I / (2 * k))) •
          curveOperator s k (curveClass Surface.torusOrientation ℂ[T;T⁻¹] laurentVariable
            (torusCurve 1 0)) (BHMVSpace.ofLink s ℂ (levelRoot k) ∅) := by
  obtain ⟨s, hl, -, hb⟩ := Clifford.exists_heegaardSplitting
  exact ⟨s, fun k => ⟨curveOperator_meridian s hl hb k,
    curveOperator_longitude_ne_zero s hb, curveOperator_twist s hl hb k⟩⟩

end Torus

end QuantumRep
