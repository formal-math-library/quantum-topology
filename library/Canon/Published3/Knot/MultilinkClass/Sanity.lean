/-
Tests for the classes of multilinks.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Links3.Knot.MultilinkClass
import Canon.Published3.Knot.MultilinkClass

/-!
# Tests for `Published3.IsMultilinkClass`

Every multilink of the 3-sphere has exactly one class.  Its value on a longitude is the sum of the
linking numbers with the components, multiplied by the multiplicities.  For the great circle of the
3-sphere with the multiplicity `m` the class has the value `m (p + k q)` on the curve of type
`(p, q)` of the tube with `k` twists.
-/

namespace Published3

open scoped Manifold
open AlgebraicTopology Knot Knot.SphereTube

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {m m' : Fin n → ℤ} {φ φ' : (singularChainComplexB ℤ L.complement).homology 1 →+ ℤ}

/-- Every multilink has exactly one class. -/
theorem existsUnique_isMultilinkClass
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (m : Fin n → ℤ) :
    ∃! φ, IsMultilinkClass (Manifold.sphereOrientation 3) L m φ := by
  obtain ⟨T, -, hT, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
    (Set.subset_univ _)
  obtain ⟨φ, hφ, -, hu⟩ := Multilink.existsUnique_hom T hT m
  exact ⟨φ, fun T' hT' i => (congrArg φ (Multilink.meridian_eq T' T hT' hT i)).trans (hφ i),
    fun ψ hψ => hu ψ (hψ T hT)⟩

/-- The value on a longitude is the sum of its linking numbers with the components, each multiplied
by the multiplicity. -/
theorem IsMultilinkClass.longitude (h : IsMultilinkClass (Manifold.sphereOrientation 3) L m φ)
    (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j : Fin n) :
    φ (peripheralClass T j 0 1) = ∑ i, m i *
      L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i := by
  obtain ⟨φ', -, hl, hu⟩ := Multilink.existsUnique_hom T hT m
  rw [hu φ (h T hT), hl]

/-- The classes of multilinks add up. -/
theorem IsMultilinkClass.add (h : IsMultilinkClass (Manifold.sphereOrientation 3) L m φ)
    (h' : IsMultilinkClass (Manifold.sphereOrientation 3) L m' φ') :
    IsMultilinkClass (Manifold.sphereOrientation 3) L (m + m') (φ + φ') :=
  fun T hT i => congrArg₂ (· + ·) (h T hT i) (h' T hT i)

/-- For the great circle with the multiplicity `m 0`, the class has the value `m 0 * (p + k * q)` on
the curve of type `(p, q)` of the tube with `k` twists. -/
theorem isMultilinkClass_greatCircle {m : Fin 1 → ℤ}
    {φ : (singularChainComplexB ℤ greatCircle.complement).homology 1 →+ ℤ}
    (h : IsMultilinkClass (Manifold.sphereOrientation 3) greatCircle m φ) (k p q : ℤ) :
    φ (peripheralClass (tube k) 0 p q) = m 0 * (p + k * q) := by
  rw [Multilink.greatCircle_eq_zsmul, map_zsmul,
    h (tube k) (preservesOrientation_tube k) 0, smul_eq_mul, mul_comm]

end Published3
