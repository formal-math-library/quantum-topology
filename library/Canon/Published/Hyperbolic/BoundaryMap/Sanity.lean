import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Links.Hyperbolic.BoundaryMap
import Canon.Lemmas.Links.Hyperbolic.RiemannSphere
import Canon.Published.Hyperbolic.BoundaryMap

/-!
# Tests for the extension of isometries to the sphere at infinity

The isometries act on the sphere at infinity by homeomorphisms. The extensions of similarities and
inversions are the expected maps of `ℝⁿ ∪ {∞}`, and in dimension three the extensions of the
isometries of `SL(2, ℂ)` are the Möbius transformations of the Riemann sphere.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

namespace BoundaryMapSanity

variable {n : ℕ}

/-- The image of a point at infinity is the limit of the isometry there. -/
theorem boundaryMap_eq_iff (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p q : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap g p = q ↔ Tendsto g (nhdsAtInfinity p) (nhdsAtInfinity q) :=
  ⟨fun h => h ▸ tendsto_boundaryMap g p, boundaryMap_eq⟩

/-- The identity and products of isometries. -/
theorem boundaryMap_action (g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (1 : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) p = p ∧
      boundaryMap (g * h) p = boundaryMap g (boundaryMap h p) :=
  ⟨boundaryMap_one p, boundaryMap_mul g h p⟩

/-- The extension of an isometry is a homeomorphism of the sphere at infinity. -/
theorem isHomeomorph_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    IsHomeomorph (boundaryMap g) :=
  isHomeomorph_iff_exists_inverse.2 ⟨continuous_boundaryMap g, boundaryMap g⁻¹,
    fun p => (boundaryMap_inv_eq_iff g _ p).2 rfl, fun p => (boundaryMap_inv_eq_iff g p _).1 rfl,
    continuous_boundaryMap g⁻¹⟩

/-- The endpoint of a ray is sent to the endpoint of its image. -/
theorem tendsto_ray {f : ℝ → HalfSpaceModel n} {p : OnePoint (EuclideanSpace ℝ (Fin n))}
    (hf : Tendsto f atTop (nhdsAtInfinity p)) (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Tendsto (fun t => g (f t)) atTop (nhdsAtInfinity (boundaryMap g p)) :=
  (tendsto_boundaryMap g p).comp hf

/-- The isometry `(a, r) ↦ (s L a + b, s r)` extends to the similarity `a ↦ s L a + b`. -/
theorem boundaryMap_similarity {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (similarity s hs L b) = OnePoint.map fun a => s • L a + b := by
  funext p
  induction p using OnePoint.rec with
  | infty => exact boundaryMap_similarity_infty hs L b
  | coe a => exact boundaryMap_similarity_coe hs L a b

/-- The inversion in a hemisphere exchanges its centre with `∞` and is the inversion of `ℝⁿ` in the
sphere that bounds the hemisphere. -/
theorem boundaryMap_inversion (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    boundaryMap (inversion c R hR) c = OnePoint.infty ∧
      boundaryMap (inversion c R hR) OnePoint.infty = c ∧
        ∀ a : EuclideanSpace ℝ (Fin n), a ≠ c →
          boundaryMap (inversion c R hR) a =
            ((c + (R ^ 2 / ‖a - c‖ ^ 2) • (a - c) : EuclideanSpace ℝ (Fin n)) : OnePoint _) := by
  refine ⟨boundaryMap_inversion_center c hR, boundaryMap_inversion_infty c hR, fun a ha => ?_⟩
  rw [boundaryMap_inversion_coe c hR ha, EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add,
    dist_eq_norm, div_pow, add_comm]

/-- Apart from dimension one, an isometry that fixes all points at infinity is the identity. -/
theorem eq_one_of_boundaryMap (hn : n ≠ 0) {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (h : ∀ p, boundaryMap g p = p) : g = 1 := by
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity g (by
    simpa only [h] using tendsto_boundaryMap g OnePoint.infty)
  have h1 : ∀ a, s • L a + b = a := fun a =>
    OnePoint.coe_injective ((boundaryMap_similarity_coe hs L a b).symm.trans (h a))
  have hb : b = 0 := by simpa using h1 0
  have h2 : s = 1 := by
    have : NeZero n := ⟨hn⟩
    have h3 := congrArg norm (h1 (EuclideanSpace.single 0 1))
    rw [hb, add_zero, norm_smul, L.norm_map, Real.norm_of_nonneg hs.le] at h3
    simpa using h3
  refine IsometryEquiv.ext fun x => ext_point ?_ ?_
  · rw [base_similarity, h1]; rfl
  · rw [height_similarity, h2, one_mul]; rfl

/-- In dimension three the isometry of a matrix of `SL(2, ℂ)` extends to its Möbius
transformation. -/
theorem boundaryMap_moebius (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : OnePoint ℂ) :
    boundaryMap (conjUpperHalfSpace (IsometryEquiv.constSMul A)) (ofRiemannSphere w) =
      ofRiemannSphere (moebiusAtInfinity A w) := by
  refine boundaryMap_eq ?_
  have h1 : Tendsto (fun x => upperHalfSpaceIsometryEquiv.symm x)
      (nhdsAtInfinity (ofRiemannSphere w)) (idealNhds w) := by
    refine (tendsto_ofRiemannSphere_iff w).1 (tendsto_id.congr fun x => ?_)
    exact (upperHalfSpaceIsometryEquiv.apply_symm_apply x).symm
  exact (tendsto_ofRiemannSphere_iff _).2 ((tendsto_smul_idealNhds A w).comp h1)

end BoundaryMapSanity

end Published.Hyperbolic

end
