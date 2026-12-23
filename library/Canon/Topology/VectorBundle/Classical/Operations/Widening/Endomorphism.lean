import Canon.Topology.VectorBundle.Classical.Operations

open Bundle

namespace VectorBundleEndWidening

/-- Doubling `(x, v) ↦ (x, 2 v)` on the trivial bundle `ℝ × ℤ → ℝ` with fibre `ℤ`, an endomorphism
over the coefficient ring `ℤ`: its fibre maps are not onto, and nonzero.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.31; Miller, Lectures on
Algebraic Topology.
Catalogue: ht-def-vector-bundle-endomorphism. -/
def doubleEnd : VectorBundleEnd ℤ ℤ (Trivial ℝ ℤ) where
  fiberMap _ := (2 : ℤ) • LinearMap.id
  continuous_toFun := by
    have hp : Continuous fun p : TotalSpace ℤ (Trivial ℝ ℤ) => (p.proj, p.snd) :=
      (Trivial.isInducing_toProd ℝ ℤ).continuous
    exact (Trivial.isInducing_toProd ℝ ℤ).continuous_iff.2
      (hp.fst.prodMk (continuous_const.mul hp.snd))

/-- Over every point, the fibre map of `doubleEnd` is `v ↦ 2 v`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.31; Miller, Lectures on
Algebraic Topology.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem doubleEnd_fiberMap_apply (x : ℝ) (v : ℤ) : doubleEnd.fiberMap x v = 2 * v :=
  rfl

/-- No fibre map of the endomorphism `doubleEnd` is onto: none hits `1`; and it is not
zero: it does not send `1` to `0`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.31; Miller, Lectures on
Algebraic Topology.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem doubleEnd_not_surjective_ne_zero (x : ℝ) :
    ¬ Function.Surjective (doubleEnd.fiberMap x) ∧ doubleEnd.fiberMap x 1 ≠ 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h 1
    have h2 : (2 : ℤ) * (show ℤ from v) = 1 := hv
    omega
  · show (2 : ℤ) * 1 ≠ 0
    decide

/-- The usual standing assumption fails at this instance: the fibre `ℤ` admits no complex
vector space structure, since `(1/2) • 1 + (1/2) • 1 = 1` would make `1` even.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.31; Miller, Lectures on
Algebraic Topology.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem isEmpty_module_complex_int : IsEmpty (Module ℂ ℤ) := by
  refine ⟨fun m => ?_⟩
  let _ : Module ℂ ℤ := m
  have h : ((1 / 2 : ℂ) • (1 : ℤ)) + ((1 / 2 : ℂ) • (1 : ℤ)) = 1 := by
    rw [← add_smul, add_halves, one_smul]
  omega

end VectorBundleEndWidening
