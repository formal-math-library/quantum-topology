/-
Tests of the logarithm of the Kontsevich integral of a knot in the 3-sphere.
-/
import Canon.Jacobi.WheelDiagram
import Canon.Knot.SphereConnectedSum
import Canon.Knot.SphereMirror
import Canon.Kontsevich.LoopExpansion.Sanity
import Canon.StatementNotions.SphereLogIntegral
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.StatementNotions.SphereLogIntegral.Representatives
import Canon.Lemmas.StatementNotions.SphereLogIntegral.Mirror

/-!
# Tests of the logarithm of the Kontsevich integral in the 3-sphere

* The choice is harmless: every knot of `ℝ³` that represents the knot gives the value, isotopic
  knots of the sphere have the same one, and these two properties characterise the function.
* Orientation: `ℝ³` lies in the sphere with its orientation, and some knot has another value than
  its mirror image.
* Values: zero on the unknot, also in the position of a great circle through the point at infinity,
  which is the image of no knot of `ℝ³`; on the left trefoil, also when it is turned through that
  point, the term of degree two is `-1/2` times the wheel with two spokes.
* Laws: it is additive under connected sum and a series of connected diagrams.
-/

noncomputable section

namespace StatementNotions

namespace SphereLogIntegralSanity

open scoped Manifold

open Kontsevich Jacobi GradedCompletion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Property. Every knot of `ℝ³` whose image in the sphere is isotopic to the knot gives the
value. -/
theorem sphereLogIntegral_eq {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB k.toSphere) : sphereLogIntegral K = openLogIntegral k :=
  StatementNotions.sphereLogIntegral_eq_openLogIntegral h

/-- Link. On a knot of `ℝ³`, seen in the sphere, it is the logarithm for knots of `ℝ³`. -/
theorem sphereLogIntegral_toSphere (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLogIntegral k.toSphere = openLogIntegral k :=
  sphereLogIntegral_eq (Knot.Link.IsotopicB.refl _)

/-- Property. Isotopic knots of the sphere have the same value. -/
theorem sphereLogIntegral_congr (h : K.IsotopicB K') :
    sphereLogIntegral K = sphereLogIntegral K' := by
  obtain ⟨k, hk⟩ := K'.exists_isotopic_toSphere
  rw [sphereLogIntegral_eq hk, sphereLogIntegral_eq (h.trans hk)]

/-- Characterisation. It is the only isotopy invariant of knots of the sphere that is the logarithm
of the integral on the knots of `ℝ³`. -/
theorem eq_sphereLogIntegral
    {F : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)}
    (hF : ∀ K K', K.IsotopicB K' → F K = F K')
    (h : ∀ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, F k.toSphere = openLogIntegral k) :
    F = sphereLogIntegral := by
  funext K
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  rw [hF _ _ hk, h, sphereLogIntegral_eq hk]

/-- Convention. `ℝ³` lies in the sphere with its standard orientation, the sphere being oriented as
the boundary of the unit ball. -/
theorem preserves_stereoInv :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Knot.stereoInv :=
  Knot.preserves_stereoInv

/-- Non-example. Some knot has another value than its mirror image. -/
theorem exists_sphereLogIntegral_sphereMirror_ne :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      sphereLogIntegral K.sphereMirror ≠ sphereLogIntegral K := by
  obtain ⟨k, hk⟩ := exists_openLogIntegral_mirror_ne
  refine ⟨k.toSphere, ?_⟩
  rw [← LinkPoly.MortonCromwell.toSphere_mirror, sphereLogIntegral_toSphere,
    sphereLogIntegral_toSphere]
  exact hk

/-- Value. It is zero on the unknot. -/
theorem sphereLogIntegral_unknot : sphereLogIntegral Knot.unknot.toSphere = 0 :=
  (sphereLogIntegral_toSphere _).trans LoopExpansionSanity.openIntegral_unknot.2.2

/-- Property. Turning the sphere in a coordinate plane keeps the value. -/
theorem sphereLogIntegral_rotate {i j : Fin 4} (hij : i ≠ j) (φ : ℝ) :
    sphereLogIntegral (K.rotate (InnerProductGeometry.coordRotation i j hij φ)) =
      sphereLogIntegral K :=
  (sphereLogIntegral_congr (K.isotopic_rotate_coordRotation hij φ)).symm

/-- Example. The great circle through the point at infinity `(0, 0, 0, 1)` with the value zero. -/
theorem exists_greatCircle_through_pole :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, Real.sin t, 0, Real.cos t]) ∧
        sphereLogIntegral K = 0 := by
  refine ⟨Knot.unknot.toSphere.rotate
    (InnerProductGeometry.coordRotation 0 3 (by decide) (Real.pi / 2)), fun t => ?_,
    (sphereLogIntegral_rotate _ _).trans sphereLogIntegral_unknot⟩
  rw [Knot.Link.coe_rotate_apply, Knot.Link.toSphere_apply]
  have hu : Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl
  have hn : ‖Knot.unknot 0 t‖ = 1 := by
    rw [hu, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  ext k
  rw [InnerProductGeometry.coordRotation_apply, Knot.stereoInv_of_norm_eq_one hn, hu]
  fin_cases k <;> simp

/-- Example. The left trefoil, turned so that it runs through the point at infinity, is the image
of no knot of `ℝ³`; its term of degree two is `-1/2` times the wheel with two spokes. -/
theorem exists_trefoil_through_pole :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB Knot.leftTrefoil.toSphere ∧
        (∀ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toSphere ≠ K) ∧
          component _ 2 (sphereLogIntegral K) = (-1 / 2 : ℂ) • wheel ℂ 2 := by
  have hi := Knot.leftTrefoil.toSphere.isotopic_rotate_coordRotation (i := 0) (j := 3) (by decide)
    (Real.arcsin (3 / 5))
  refine ⟨_, hi.symm, fun k hk => Knot.stereoInv_apply_three_ne_one (k 0 0) ?_, ?_⟩
  · have h0 : Knot.leftTrefoil 0 0 = !₂[3, 0, 0] := by
      change !₂[_, _, _] = _
      norm_num
    have hn : ‖Knot.leftTrefoil 0 0‖ ^ 2 = 9 := by
      rw [h0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
      norm_num
    rw [← Knot.Link.toSphere_apply, hk, Knot.Link.coe_rotate_apply, Knot.Link.toSphere_apply,
      InnerProductGeometry.coordRotation_apply, Knot.stereoInv_apply, hn, h0,
      Real.sin_arcsin (by norm_num) (by norm_num), Real.cos_arcsin]
    have h4 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    simp
    norm_num
  · rw [sphereLogIntegral_rotate, sphereLogIntegral_toSphere,
      (LoopExpansionSanity.component_two_leftTrefoil).2.2]

/-- Law. It is additive under connected sum in the sphere. -/
theorem sphereLogIntegral_add
    {K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsSphereConnectedSum K₁ K₂ K) :
    sphereLogIntegral K = sphereLogIntegral K₁ + sphereLogIntegral K₂ :=
  StatementNotions.sphereLogIntegral_eq_add_of_isSphereConnectedSum h

/-- Property. Every term is a combination of connected open diagrams of its degree. -/
theorem sphereLogIntegral_mem_connected (d : ℕ) :
    component _ d (sphereLogIntegral K) ∈ Submodule.span ℂ {x : OpenSpace ℂ |
      ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧
        x = TangleSpace.of ℂ (fun _ : Unit => SiteKind.asterisk) D} :=
  LoopExpansionSanity.openLogIntegral_mem_connected _ d

end SphereLogIntegralSanity

end StatementNotions

end
