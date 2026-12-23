/-
Tests for closed orientable 3-manifolds and for homology 3-spheres with coefficients in `ℤ/r`.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.Models.Standard
import Canon.Manifold3.TopologicalHaken.Witnesses
import Canon.Published2.HomologySphere

/-!
# Tests for closed orientable 3-manifolds and `ℤ/r`-homology 3-spheres

Closed, connected, orientable 3-manifolds: the 3-sphere, `S¹ × S²`, the 3-torus and the lens
spaces are examples; a ball, two 3-spheres, a torus bundle whose monodromy is a reflection, and
the 2-sphere are not.

Homology spheres: the lens space `L(p, q)` is a `ℤ/r`-homology 3-sphere exactly when `p` and `r`
are coprime; the product `S¹ × S²` is one only for `r = 1`.
-/

namespace Published2.HomologySphere.Sanity

open scoped Manifold ContDiff TensorProduct
open Metric AlgebraicTopology

universe u

/-! ### Closed orientable 3-manifolds -/

/-- Property. For a compact connected `C¹` manifold charted over `ℝ³` the condition is that the
tangent spaces can be oriented continuously. -/
theorem isClosedOrientable_iff_isOrientableB {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] :
    IsClosedOrientableThreeManifold M ↔ Manifold.IsOrientableB (𝓡 3) M := by
  have h := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := M)
  rw [finrank_euclideanSpace_fin] at h
  exact ⟨fun hM => h.2 hM.orientable, fun ho => ⟨.of_chartedSpace, inferInstance, h.1 ho⟩⟩

/-- Property. The same for a manifold charted over the half-space without boundary. -/
theorem isClosedOrientable_iff_isOrientableB_halfSpace {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] [BoundarylessManifold (𝓡∂ 3) M] :
    IsClosedOrientableThreeManifold M ↔ Manifold.IsOrientableB (𝓡∂ 3) M :=
  ⟨fun hM => Manifold3.isOrientableB_iff_nonempty_topOrientation.2 hM.orientable, fun ho =>
    ⟨TopManifold.isClosedManifold_iff_boundarylessManifold.2 inferInstance, inferInstance,
      Manifold3.isOrientableB_iff_nonempty_topOrientation.1 ho⟩⟩

/-- Property. A closed orientable 3-manifold is path-connected. -/
theorem pathConnectedSpace {M : Type u} [TopologicalSpace M]
    (h : IsClosedOrientableThreeManifold M) : PathConnectedSpace M := by
  let _ := h.isClosedManifold.chartedSpace
  have := h.connectedSpace
  exact ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M

/-- Property. The notion is invariant under homeomorphisms. -/
theorem isClosedOrientable_of_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsClosedOrientableThreeManifold M) (e : M ≃ₜ N) : IsClosedOrientableThreeManifold N := by
  have hN := h.isClosedManifold.of_homeomorph e
  have := h.connectedSpace
  have := h.isClosedManifold.t2Space
  have := h.isClosedManifold.compactSpace
  have := hN.t2Space
  refine ⟨hN, e.surjective.connectedSpace e.continuous,
    Manifold3.nonempty_topOrientation_of_homeomorph e h.orientable fun y => ?_⟩
  have hopen : IsOpen (TopManifold.manifoldInterior 3 N) := by
    rw [TopManifold.manifoldInterior_eq_univ_of_forall_exists_chart hN.exists_chart]
    exact isOpen_univ
  obtain ⟨c, hc⟩ := hN.exists_chart y
  have : Nonempty ↥(TopManifold.manifoldInterior 3 N) := ⟨y⟩
  exact ⟨(hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans c,
    Set.mem_univ y, hc⟩

/-- Example. The 3-sphere. -/
theorem isClosedOrientable_threeSphere :
    IsClosedOrientableThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  have := Manifold3.ThreeSphere.connectedSpace
  isClosedOrientable_of_homeomorph
    (isClosedOrientable_iff_isOrientableB_halfSpace.2 Manifold3.ThreeSphere.isOrientable)
    Manifold3.ThreeSphere.ofSphere.toHomeomorph.symm

/-- Example. The product of a circle and a 2-sphere. -/
theorem isClosedOrientable_circle_prod_sphere :
    IsClosedOrientableThreeManifold (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  have := Manifold3.CircleSphere.connectedSpace
  isClosedOrientable_of_homeomorph
    (isClosedOrientable_iff_isOrientableB_halfSpace.2 Manifold3.CircleSphere.isOrientable)
    Manifold3.CircleSphere.toProd

/-- Example. The 3-torus. -/
theorem isClosedOrientable_threeTorus :
    IsClosedOrientableThreeManifold ((Circle × Circle) × Circle) :=
  isClosedOrientable_of_homeomorph
    (isClosedOrientable_iff_isOrientableB_halfSpace.2 Manifold3.ThreeTorus.isOrientable)
    Manifold3.ThreeTorus.toProd

/-- Example. The lens space `L(p, q)`. -/
theorem isClosedOrientable_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    IsClosedOrientableThreeManifold (Manifold3.LensSpace p q) := by
  obtain ⟨cs, hM, hloc⟩ := Manifold3.LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  let _ := cs
  have hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p q (Manifold3.LensSpace.mk p q) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have := hπ.t2Space hp
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have : IsManifold (𝓡 3) 1 (Manifold3.LensSpace p q) := .of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := hπ.exists_orientation
  exact isClosedOrientable_iff_isOrientableB.2 ⟨o⟩

/-- Non-example. The closed 3-ball has a boundary. -/
theorem not_isClosedOrientable_closedBall :
    ¬ IsClosedOrientableThreeManifold (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  TopManifold.not_isClosedManifold_closedBall h.isClosedManifold

/-- Non-example. Euclidean 3-space is not compact. -/
theorem not_isClosedOrientable_euclideanSpace :
    ¬ IsClosedOrientableThreeManifold (EuclideanSpace ℝ (Fin 3)) := fun h =>
  TopManifold.not_isClosedManifold_euclideanSpace h.isClosedManifold

/-- Non-example. Two 3-spheres are not connected. -/
theorem not_isClosedOrientable_two_spheres :
    ¬ IsClosedOrientableThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h =>
  have := isClosedOrientable_threeSphere.connectedSpace
  not_connectedSpace_sum _ _ h.connectedSpace

/-- Non-example. The torus bundle over the circle whose monodromy is the reflection
`(a, b) ↦ (a, b⁻¹)` is a closed connected 3-manifold, and is not orientable. -/
theorem not_isClosedOrientable_reflectionTorusBundle :
    let M := MappingTorusB ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))
    TopManifold.IsClosedManifold 3 M ∧ ConnectedSpace M ∧ ¬ IsClosedOrientableThreeManifold M := by
  have := Manifold3.ReflectionTorusBundle.boundarylessManifold
  have h : TopManifold.IsClosedManifold 3 Manifold3.ReflectionTorusBundle ∧
      ConnectedSpace Manifold3.ReflectionTorusBundle ∧
        ¬ IsClosedOrientableThreeManifold Manifold3.ReflectionTorusBundle :=
    ⟨TopManifold.isClosedManifold_iff_boundarylessManifold.2 inferInstance, inferInstance,
      fun h => Manifold3.ReflectionTorusBundle.not_isOrientable
        (isClosedOrientable_iff_isOrientableB_halfSpace.1 h)⟩
  exact h

/-- Non-example. The 2-sphere and the 4-sphere have the wrong dimension. -/
theorem not_isClosedOrientable_sphere {n : ℕ} (hn : n ≠ 3) :
    ¬ IsClosedOrientableThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := fun h =>
  have := h.connectedSpace
  hn ((TopManifold.isClosedManifold_sphere n).dim_unique h.isClosedManifold)

/-! ### Homology spheres -/

/-- Property. For a closed orientable 3-manifold `M` with fundamental group `π` at a point, the
condition is that every element of the abelianisation of `π`, the group `H₁(M; ℤ)`, is an `r`-th
power. -/
theorem isModHomologySphere_iff_forall_exists_pow_eq {M : Type u} [TopologicalSpace M]
    (hM : IsClosedOrientableThreeManifold M) (r : ℕ) (x : M) :
    IsModHomologySphere r M ↔ ∀ a : Abelianization (FundamentalGroup M x), ∃ b, b ^ r = a := by
  have := pathConnectedSpace hM
  obtain ⟨e⟩ := singularHomology_one_of_pathConnectedSpace (ZMod r) x
  set A := Additive (Abelianization (FundamentalGroup M x))
  have f : ZMod r ⊗[ℤ] A ≃ₗ[ℤ] A ⧸ (Ideal.span {(r : ℤ)} • (⊤ : Submodule ℤ A)) :=
    (TensorProduct.congr (Int.quotientSpanNatEquivZMod r).symm.toAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl ℤ A)).trans (TensorProduct.quotTensorEquivQuotSMul A _)
  rw [show IsModHomologySphere r M ↔ Subsingleton (singularHomology (ZMod r) 1 M) from
    ⟨fun h => h.subsingleton_singularHomology_one, fun h => ⟨hM, h⟩⟩,
    (e.toEquiv.trans f.toEquiv).subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    Submodule.ideal_span_singleton_smul, eq_top_iff]
  constructor
  · intro h a
    obtain ⟨b, -, hb⟩ := h (Submodule.mem_top (x := Additive.ofMul a))
    exact ⟨b.toMul, congrArg Additive.toMul ((natCast_zsmul b r).symm.trans hb)⟩
  · rintro h a -
    obtain ⟨b, hb⟩ := h a.toMul
    exact ⟨Additive.ofMul b, Submodule.mem_top,
      (natCast_zsmul (Additive.ofMul b) r).trans (congrArg Additive.ofMul hb)⟩

/-- Property. A closed orientable 3-manifold that has the homology of the 3-sphere with
coefficients in `ℤ/r` in every degree is a `ℤ/r`-homology 3-sphere. -/
theorem isModHomologySphere_of_hasHomologyOfSphere {M : Type u} [TopologicalSpace M]
    (hM : IsClosedOrientableThreeManifold M) {r : ℕ} (h : HasHomologyOfSphere (ZMod r) 3 M) :
    IsModHomologySphere r M :=
  ⟨hM, h.subsingleton_singularHomology_one (ZMod r) (by norm_num)⟩

/-- Property. For `r = 0` these are the integral homology 3-spheres. -/
theorem isModHomologySphere_zero_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : IsClosedOrientableThreeManifold M) :
    IsModHomologySphere 0 M ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  have := hM.isClosedManifold.t2Space
  have := hM.isClosedManifold.compactSpace
  ⟨fun h => ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    hM.connectedSpace, h.subsingleton_singularHomology_one⟩, fun h => ⟨hM, h.2.2.2.2.2⟩⟩

/-- Property. For `r = 1` there is no condition on the homology. -/
theorem isModHomologySphere_one_iff {M : Type u} [TopologicalSpace M] :
    IsModHomologySphere 1 M ↔ IsClosedOrientableThreeManifold M :=
  ⟨fun h => h.toIsClosedOrientableThreeManifold, fun h => ⟨h, Module.subsingleton (ZMod 1) _⟩⟩

/-- Example. The 3-sphere is a `ℤ/r`-homology 3-sphere for every `r`. -/
theorem isModHomologySphere_threeSphere (r : ℕ) :
    IsModHomologySphere r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isModHomologySphere_of_hasHomologyOfSphere isClosedOrientable_threeSphere
    (hasHomologyOfSphere_sphere (ZMod r) 3)

/-- Value. The lens space `L(p, q)` is a `ℤ/r`-homology 3-sphere exactly when `p` and `r` are
coprime.  So real projective 3-space `L(2, 1)` is one for odd `r` and for no even `r`. -/
theorem isModHomologySphere_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (r : ℕ) :
    IsModHomologySphere r (Manifold3.LensSpace p q) ↔ p.Coprime r := by
  have hM := isClosedOrientable_lensSpace p hp q hpq
  have := hM.connectedSpace
  obtain ⟨x⟩ : Nonempty (Manifold3.LensSpace p q) := inferInstance
  obtain ⟨e⟩ := Manifold3.ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic
    (f := Manifold3.LensSpace.mk p q) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hpq
    (fun x y => Quotient.eq (r := Manifold3.lensSetoid p q)) x
  let f : Abelianization (FundamentalGroup (Manifold3.LensSpace p q) x) ≃*
      Multiplicative (ZMod p) :=
    (MulEquiv.abelianizationCongr (G := FundamentalGroup (Manifold3.LensSpace p q) x)
      (H := Multiplicative (ZMod p)) e).trans
        (Abelianization.equivOfComm (H := Multiplicative (ZMod p))).symm
  rw [isModHomologySphere_iff_forall_exists_pow_eq hM r x, Nat.coprime_comm,
    ← ZMod.isUnit_iff_coprime]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h (f.symm (Multiplicative.ofAdd 1))
    refine IsUnit.of_mul_eq_one (f b).toAdd ?_
    rw [← nsmul_eq_mul, ← toAdd_pow, ← map_pow, hb, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  · rintro ⟨u, hu⟩ a
    refine ⟨f.symm (Multiplicative.ofAdd (↑u⁻¹ * (f a).toAdd)), f.injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul, ← hu,
      Units.mul_inv_cancel_left, ofAdd_toAdd]

/-- Non-example. The product `S¹ × S²` is a `ℤ/r`-homology 3-sphere for `r = 1` only. -/
theorem isModHomologySphere_circle_prod_sphere_iff (r : ℕ) :
    IsModHomologySphere r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ r = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isModHomologySphere_one_iff.2
    isClosedOrientable_circle_prod_sphere⟩
  obtain ⟨z, y⟩ := isClosedOrientable_circle_prod_sphere.connectedSpace.toNonempty.some
  let f := Abelianization.lift ((Circle.fundamentalGroupEquiv z).toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.fst :
      C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle)) (z, y)))
  obtain ⟨g, hg⟩ := ((Circle.fundamentalGroupEquiv z).surjective.comp
    (FundamentalGroup.map_fst_surjective z y)) (Multiplicative.ofAdd 1)
  obtain ⟨b, hb⟩ := (isModHomologySphere_iff_forall_exists_pow_eq
    isClosedOrientable_circle_prod_sphere r (z, y)).1 h (Abelianization.of g)
  have h1 : (r : ℤ) * (f b).toAdd = 1 := by
    rw [← nsmul_eq_mul, ← toAdd_pow, ← map_pow, hb]
    exact congrArg Multiplicative.toAdd hg
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 ⟨_, h1.symm⟩)

end Published2.HomologySphere.Sanity
