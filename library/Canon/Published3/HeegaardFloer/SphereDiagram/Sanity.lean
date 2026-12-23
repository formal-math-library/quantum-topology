/-
Tests for the Heegaard diagram of genus zero of the three-sphere.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Manifold3.WaldhausenSphere
import Canon.Published3.HeegaardFloer.SphereDiagram

/-!
# The Heegaard diagram of genus zero of the three-sphere, tested

The genus is zero, the bodies form the standard splitting, and the surface and the basepoint are
where they should be.  The Riemann sphere is embedded by a stereographic projection, and its metric
is the round one.  There is one generator, the diagram is admissible for every structure, and its
Floer groups are those of the three-sphere: one copy of the field with two elements in the hat
flavour, and the polynomials over it in the minus flavour.
-/

namespace Published3.SphereDiagramSanity

open HeegaardFloer Set Metric
open scoped Manifold ContDiff Polynomial

/-- The genus is zero: there is no circle of either kind. -/
theorem genus_sphereDiagram : sphereDiagram.genus = 0 := rfl

/-- The two bodies form the standard splitting of genus zero. -/
theorem isStandardHeegaardSplitting :
    Manifold3.IsStandardHeegaardSplitting 0 sphereDiagram.lowerBody sphereDiagram.upperBody := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 3)
  have hA (x : EuclideanSpace ℝ (Fin 4)) : A.symm x 3 = x 1 := by
    simp [A, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft']
  refine ⟨⟨Manifold.sphereEquiv A, (Manifold.contMDiff_sphereEquiv A).of_le le_top,
    (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top⟩, ?_, ?_⟩
  · exact ((Manifold.sphereEquiv A).image_eq_preimage_symm _).trans
      (Set.ext fun x => iff_of_eq (congrArg (0 ≤ ·) (hA x.1)))
  · exact ((Manifold.sphereEquiv A).image_eq_preimage_symm _).trans
      (Set.ext fun x => iff_of_eq (congrArg (· ≤ 0) (hA x.1)))

/-- The body of the first circles is the half sphere around `(0, 1, 0, 0)`. -/
theorem mem_lowerBody_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ sphereDiagram.lowerBody ↔
      dist p.1 !₂[0, 1, 0, 0] ≤ dist p.1 !₂[0, -1, 0, 0] := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sqrt_le_sqrt_iff (by positivity)]
  simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs]
  change 0 ≤ p.1 1 ↔ _
  simp
  constructor <;> intro h <;> nlinarith

/-- The body of the second circles is the half sphere around `(0, -1, 0, 0)`. -/
theorem mem_upperBody_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ sphereDiagram.upperBody ↔
      dist p.1 !₂[0, -1, 0, 0] ≤ dist p.1 !₂[0, 1, 0, 0] := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sqrt_le_sqrt_iff (by positivity)]
  simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs]
  change p.1 1 ≤ 0 ↔ _
  simp
  constructor <;> intro h <;> nlinarith

/-- The surface is the great two-sphere `x₁ = 0`. -/
theorem mem_range_inclusion_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ range sphereDiagram.inclusion ↔ (p : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  rw [sphereDiagram.isDiagram.complexStructure.range_eq, le_antisymm_iff, and_comm]
  rfl

/-- The basepoint is `(-1, 0, 0, 0)`. -/
theorem inclusion_basepoint :
    (sphereDiagram.inclusion sphereDiagram.basepoint : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1, 0, 0, 0] := by
  change !₂[(‖(0 : ℂ)‖ ^ 2 - 1) / (‖(0 : ℂ)‖ ^ 2 + 1), 0, 2 * (0 : ℂ).re / (‖(0 : ℂ)‖ ^ 2 + 1),
    2 * (0 : ℂ).im / (‖(0 : ℂ)‖ ^ 2 + 1)] = _
  simp

/-- The surface is parametrised by the stereographic projection from `(1, 0, 0, 0)`: this point, the
image of `z` and the point `(0, 0, Re z, Im z)` lie on a line. -/
theorem inclusion_mem_line (z : ℂ) :
    (sphereDiagram.inclusion (z : OnePoint ℂ)).1 ∈
      line[ℝ, !₂[1, 0, 0, 0], !₂[0, 0, z.re, z.im]] := by
  have h : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  convert AffineMap.lineMap_mem_affineSpan_pair (2 / (‖z‖ ^ 2 + 1)) _ _
  change !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1),
    2 * z.im / (‖z‖ ^ 2 + 1)] = _
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp
  ring

/-- The metric is a quarter of the metric of the great two-sphere in `ℝ⁴`: the point at `z + t v`
has at `t = 0` a velocity whose square is four times the square of `v` in the metric. -/
theorem exists_hasDerivAt_inclusion (z v : ℂ) :
    ∃ u, HasDerivAt (fun t : ℝ => (sphereDiagram.inclusion ((z + t * v : ℂ) : OnePoint ℂ)).1) u 0 ∧
      ‖u‖ ^ 2 = 4 * sphereDiagram.metric.inner (z : OnePoint ℂ) v v := by
  have hv : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have hd := Manifold3.hasDerivAt_stereographic 1
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hv)
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hv)
  have hm : sphereDiagram.metric.inner (z : OnePoint ℂ) v v =
      ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖v‖ ^ 2 := by
    change fubiniStudyMetric (Canon.Models.RiemannSphereOnePoint.chartZero (z : OnePoint ℂ)) v v = _
    rw [Canon.Models.RiemannSphereOnePoint.chartZero_coe, ← real_inner_self_eq_norm_sq v]
    rfl
  refine ⟨_, hd.congr_of_eventuallyEq (.of_forall fun t => ?_), ?_⟩
  · exact HeegaardFloer.SphereDiagram.planeVec_eq _
  · rw [hm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
      HeegaardFloer.SphereDiagram.norm_sq_eq, HeegaardFloer.SphereDiagram.norm_sq_eq]
    have h : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
    simp
    field_simp
    ring

/-- The basepoint is the only marked point. -/
theorem marked_sphereDiagram : sphereDiagram.marked = {sphereDiagram.basepoint} := rfl

/-- There is exactly one generator, the empty tuple of points. -/
theorem nonempty_unique_generator : Nonempty (Unique sphereDiagram.Generator) :=
  PointModel.nonempty_unique_torus_inter _ _

/-- The surface is one region, that of the basepoint, so every periodic domain vanishes on it. -/
theorem eq_zero_of_isPeriodicDomain {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (sphereDiagram.lowerBody ∩ sphereDiagram.upperBody)
      (Manifold3.circleSet fun i => sphereDiagram.inclusion ∘ sphereDiagram.lower i)
      (Manifold3.circleSet fun i => sphereDiagram.inclusion ∘ sphereDiagram.upper i)
      {sphereDiagram.inclusion sphereDiagram.basepoint} φ)
    (y) (hy : y ∈ sphereDiagram.lowerBody ∩ sphereDiagram.upperBody) : φ y = 0 := by
  have hι := sphereDiagram.isDiagram.complexStructure
  have hS : IsPreconnected (range sphereDiagram.inclusion) :=
    isPreconnected_range (α := OnePoint ℂ) hι.isEmbedding.continuous
  have hoff : range sphereDiagram.inclusion ⊆
      (sphereDiagram.lowerBody ∩ sphereDiagram.upperBody) \
        (Manifold3.circleSet (fun i => sphereDiagram.inclusion ∘ sphereDiagram.lower i) ∪
          Manifold3.circleSet fun i => sphereDiagram.inclusion ∘ sphereDiagram.upper i) := by
    refine fun q hq => ⟨hι.range_eq ▸ hq, ?_⟩
    rintro (h | h) <;> exact (mem_iUnion.1 h).elim fun k => k.elim0
  rw [← hι.range_eq] at hy
  rw [← hφ.1 y (hoff hy) _ (hS.subset_connectedComponentIn hy hoff (mem_range_self _)),
    hφ.2.1 _ rfl]

/-- The diagram is admissible for every flavour and every `Spin^c` structure. -/
theorem isAdmissibleFor_sphereDiagram (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereDiagram.IsAdmissibleFor f s :=
  ⟨fun _ _ hφ ⟨y, hy, h⟩ => (h (eq_zero_of_isPeriodicDomain hφ y hy.1)).elim,
    fun _ _ hφ ⟨y, hy, h⟩ => (h (eq_zero_of_isPeriodicDomain hφ y hy.1)).elim⟩

/-- No holomorphic disk is counted: the symmetric product is one point. -/
theorem levelCount_eq_zero (J : sphereDiagram.StructurePath)
    (x y : (univ : Set sphereDiagram.Generator)) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ sphereDiagram.lower) (range ∘ sphereDiagram.upper)
      sphereDiagram.basepoint J (x.1 : sphereDiagram.SymProduct)
      (y.1 : sphereDiagram.SymProduct) n = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := fun S _ _ _ _ a b u v φ h =>
    one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      key sphereDiagram.Surface _ _ _ _ φ h.1

/-- Value: the hat group of the three-sphere is the field with two elements. -/
theorem homology_hat (J : sphereDiagram.StructurePath) :
    Nonempty (sphereDiagram.homology J .hat univ ≃+ ZMod 2) := by
  obtain ⟨u⟩ := nonempty_unique_generator
  let _ : Unique (univ : Set sphereDiagram.Generator) :=
    { default := ⟨u.default, trivial⟩, uniq := fun x => Subtype.ext (u.uniq _) }
  let _ : Unique Flavour.hat.levels := { default := ⟨0, rfl⟩, uniq := fun i => Subtype.ext i.2 }
  obtain ⟨Φ, -⟩ := FlavourValues.exists_addEquiv (G := (univ : Set sphereDiagram.Generator))
    (L := Flavour.hat.levels) (levelCount_eq_zero J)
  exact ⟨Φ.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default).toAddEquiv⟩

/-- Value: the minus group of the three-sphere is free of rank one over the polynomials. -/
theorem homology_minus (J : sphereDiagram.StructurePath) :
    Nonempty (sphereDiagram.homology J .minus univ ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  obtain ⟨u⟩ := nonempty_unique_generator
  let _ : Unique (univ : Set sphereDiagram.Generator) :=
    { default := ⟨u.default, trivial⟩, uniq := fun x => Subtype.ext (u.uniq _) }
  exact FlavourValues.exists_linearEquiv_minus (G := (univ : Set sphereDiagram.Generator))
    (levelCount_eq_zero J)

end Published3.SphereDiagramSanity
