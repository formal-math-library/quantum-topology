/-
Tests for the homology classes of meridians and longitudes.
-/
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Links3.Knot.PeripheralClass
import Canon.Published3.Knot.PeripheralClass

/-!
# Tests for `Published3.peripheralClass`

Properties, for a link in a 3-manifold: the class of the curve of type `(p, q)` is the image of its
loop under the Hurewicz homomorphism, it is `p` times the class of the meridian plus `q` times that
of the longitude, and the class of the meridian is the same for all tubes that preserve an
orientation.

Values: for the great circle of the 3-sphere and its tube with `k` twists the first homology is the
group of integers and the class of type `(p, q)` is `p + k q`.  For every link of the 3-sphere the
classes of the meridians are a basis of the first homology of the complement, and the coordinates of
the longitudes are the rows of the linking matrix.
-/

namespace Published3

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup Knot Knot.SphereTube

/-- Property. The class of type `(p, q)` is the image under the Hurewicz homomorphism of the element
of the group of the link which the curve of type `(p, q)` represents. -/
theorem peripheralClass_eq_loopClass {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) (p q : ℤ) :
    peripheralClass T i p q = Hurewicz.loopClass (coeffEquiv.{0} ℤ) (T.basePoint i)
      (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i p q)))) :=
  cycleClass_loop _ _

/-- Property. The class of type `(p, q)` is `p` times the class of the meridian plus `q` times the
class of the longitude. -/
theorem peripheralClass_eq_add {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) (p q : ℤ) :
    peripheralClass T i p q = p • peripheralClass T i 1 0 + q • peripheralClass T i 0 1 := by
  simp only [peripheralClass_eq_loopClass]
  rw [T.torus_eq_zpow_mul_zpow i (T.torusLoop i) (fun _ _ _ => rfl) p q, ofMul_mul, map_add,
    ofMul_zpow, ofMul_zpow, map_zsmul, map_zsmul]
  rfl

/-- Property. The class of the meridian does not depend on the tube: in an oriented 3-manifold it is
the same for all tubes of the link that preserve the orientation. -/
theorem peripheralClass_meridian_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} (T T' : Tube L)
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hT' : T'.PreservesOrientation o) (i : Fin n) :
    peripheralClass T i 1 0 = peripheralClass T' i 1 0 := by
  obtain ⟨k, γ, hγ, -⟩ := T.exists_path_meridian_parallel T' hT hT' i (T.torusLoop i 1 0)
    (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1) (T.coe_torusLoop_one_zero i)
    (T.coe_torusLoop_zero_one i) (T'.coe_torusLoop_one_zero i) (T'.coe_torusLoop_zero_one i)
  rw [peripheralClass_eq_loopClass, peripheralClass_eq_loopClass, ← hγ]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ γ _

/-- Value. For the tube with `k` twists around the great circle of the 3-sphere, the class of type
`(p, q)` is `p + k q`, in the first homology of the complement, which is the group of integers. -/
theorem exists_addEquiv_peripheralClass_greatCircle (k : ℤ) :
    ∃ e : (singularChainComplexB ℤ greatCircle.complement).homology 1 ≃+ ℤ,
      ∀ p q : ℤ, e (peripheralClass (tube k) 0 p q) = p + k * q := by
  obtain ⟨e, he⟩ := exists_addEquiv_greatCircle_complement
  refine ⟨e, fun p q => ?_⟩
  rw [peripheralClass_eq_loopClass, he]
  exact congrArg Multiplicative.toAdd (groupEquiv_tubeLoop k p q _ fun _ => rfl)

/-- Value. For a link of the 3-sphere the classes of the meridians are a basis of the first homology
of the complement, and the coordinates of the longitudes are the rows of the linking matrix. -/
theorem exists_addEquiv_peripheralClass {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ e : (singularChainComplexB ℤ L.complement).homology 1 ≃+ (Fin n → ℤ),
      (∀ i, e (peripheralClass T i 1 0) = Pi.single i 1) ∧
      ∀ j, e (peripheralClass T j 0 1) =
        L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j := by
  simp only [peripheralClass_eq_loopClass]
  exact exists_addEquiv_complement_sphere T hT

end Published3
