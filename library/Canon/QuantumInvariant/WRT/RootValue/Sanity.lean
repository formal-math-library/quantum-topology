import Canon.Lemmas.RootSystem.RootLengthRatio
import Canon.QuantumInvariant.WRT.RootValue
import Canon.QuantumInvariant.WRT.Sanity

/-!
# Tests for the quantum invariant at a root of unity of admissible order

It is a value of the invariant at the root, at a root of finite order divisible by the lacing
number, and there is none at a number that is not a root of unity. A value exists for simple Lie
algebras and closed manifolds only. The 3-sphere has the value `1` at every root of unity over which
a strong Kirby level lies; for `sl₂` the product `S¹ × S²` has the value `30` at `1`. For type `B₂`,
with lacing number two, there is no value at `1`, although the surgery formula gives one there.
-/


namespace WRT.Lie.RootValueSanity

open scoped Manifold ContDiff
open QuantumGroup CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I) (M : Type*)
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M)

/-- At a root of unity of order divisible by the lacing number the values are those of
`WRT.Lie.IsValueAt`. -/
theorem isQuantumValue_iff_of_dvd {ξ : ℂ} (hξ : IsOfFinOrder ξ)
    (hd : C.rootLengthRatio ∣ orderOf ξ) (z : ℂ) :
    IsQuantumValue C ξ M o z ↔ IsValueAt C ξ M o z :=
  ⟨fun h => h.2.2, fun h => ⟨hξ, hd, h⟩⟩

/-- A number that is not a root of unity carries no value. -/
theorem not_isQuantumValue_two (z : ℂ) : ¬ IsQuantumValue C 2 M o z := by
  rintro ⟨h, -, -⟩
  obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h3 := congrArg norm h2
  rw [norm_pow, Complex.norm_ofNat, norm_one] at h3
  exact absurd h3 (one_lt_pow₀ one_lt_two hn.ne').ne'

variable {C M o}

/-- Only simple Lie algebras have a value. -/
theorem isSimple {ξ z : ℂ} (h : IsQuantumValue C ξ M o z) : C.IsSimple :=
  have ⟨_, _, hv⟩ := h.2.2
  hv.1.isSimple

/-- Only compact connected manifolds have a value. -/
theorem compactSpace_connectedSpace {ξ z : ℂ} (h : IsQuantumValue C ξ M o z) :
    CompactSpace M ∧ ConnectedSpace M :=
  have ⟨_, _, hv⟩ := h.2.2
  hv.nonempty_compactSpace_connectedSpace.2

/-- The 3-sphere has the value `1` at every root of unity of admissible order over which a strong
Kirby level lies. -/
theorem isQuantumValue_sphere {ζ : ℂ} (h : IsStrongKirbyLevel C ζ)
    (hd : C.rootLengthRatio ∣ orderOf (ζ ^ (2 * C.index))) :
    IsQuantumValue C (ζ ^ (2 * C.index)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨isOfFinOrder_of_isValueAt h.isValueAt_sphere, hd, h.isValueAt_sphere⟩

/-- For `sl₂` the product `S¹ × S²`, with any orientation, has the value `30` at `1`. -/
theorem isQuantumValue_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsQuantumValue (typeA 1) 1 (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 30 :=
  ⟨IsOfFinOrder.one, by rw [typeA1_rootLengthRatio]; exact one_dvd _,
    isValueAt_typeA_one_one_circleSphere o⟩

/-- The order has to be a multiple of the lacing number: for type `B₂` the surgery formula gives the
3-sphere the value `1` at `1`, and this is no value of the invariant. -/
theorem not_isQuantumValue_typeB2 :
    IsValueAt typeB2 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 ∧
      ∀ z, ¬ IsQuantumValue typeB2 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z := by
  refine ⟨?_, fun z h => ?_⟩
  · have h := isStrongKirbyLevel_one_typeA2_typeB2_typeG2.2.1.isValueAt_sphere
    rwa [one_zpow] at h
  · have hd := h.2.1
    rw [orderOf_one, typeB2_rootLengthRatio] at hd
    omega

end WRT.Lie.RootValueSanity
