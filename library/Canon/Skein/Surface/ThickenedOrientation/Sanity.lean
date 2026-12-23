import Canon.Skein.Surface.ThickenedOrientation

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ThickenedOrientationSanity

open ThickenedOrientation

/-- The model space of the square has dimension 2 (the dimension binder of the oriented cube
charts of its thickening). -/
instance fact_finrank_squareModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

/-- The model space of the plane has dimension 2. -/
instance fact_finrank_planeModel : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

section Orient

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable {ι ι' : Type*}

/-- Reindexing an orientation commutes with carrying it along a linear equivalence. -/
theorem orientation_reindex_map (f : ι ≃ ι') (e : M ≃ₗ[R] N) (o : Orientation R M ι) :
    Orientation.reindex R N f (Orientation.map ι e o) =
      Orientation.map ι' e (Orientation.reindex R M f o) := by
  induction o using Module.Ray.ind with | h v hv =>
  rfl

/-- Reindexing back and forth is the identity. -/
theorem orientation_reindex_reindex_symm (f : ι ≃ ι') (o : Orientation R M ι') :
    Orientation.reindex R M f (Orientation.reindex R M f.symm o) = o :=
  (Orientation.reindex R M f).apply_symm_apply o

end Orient

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]

/-- A manifold whose charts are affine in a global coordinate `ψ`, with a continuous
`T : ℝ³ → M` such that `ψ ∘ T` is a linear isomorphism `e₀` on an open neighbourhood `U` of the
cube: the restriction of `T` to the cube is an oriented cube chart for the orientation
`ofAffineCharts` built from the image of the standard orientation of `ℝ³` under `e₀`. -/
theorem mem_orientedCharts_ofAffineCharts [IsManifold I ∞ M] [SecondCountableTopology M]
    [T2Space M] [Fact (Module.finrank ℝ E = 3)]
    (ψ : M → E) (c : E) (L : M → (E ≃L[ℝ] E))
    (h : ∀ x z, extChartAt I x z = c + L x (ψ z))
    (T : ℝ × ℝ × ℝ → M) (hT : Continuous T) (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hcube : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U)
    (e₀ : (ℝ × ℝ × ℝ) ≃L[ℝ] E) (he₀ : ∀ p ∈ U, ψ (T p) = e₀ p) :
    (⟨fun q => T q.1, hT.comp continuous_subtype_val⟩ : C(SkeinCube, M)) ∈
      SkeinCube.orientedCharts (ManifoldOrientation.ofAffineCharts ψ c L h
        (Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3)).symm
          (Orientation.map (Fin 3) e₀.toLinearEquiv Canon.Skein.StandardBall.orientation))) := by
  refine ⟨inferInstance, U, T, hU, fun q => hcube (SkeinCube.ofStandardBall q).2, ?_, ?_, ?_,
    fun q => rfl⟩
  ·
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_target]
    refine ⟨hT.continuousAt, ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun q : ℝ × ℝ × ℝ => c + L (T p) (e₀ q)) p := by
      rw [contMDiffAt_iff_contDiffAt]
      exact (contDiff_const.add ((L (T p)).contDiff.comp e₀.contDiff)).contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with q hq
    simp only [Function.comp_apply, h, he₀ q hq]
  ·
    intro p hp q hq hpq
    apply e₀.injective
    rw [← he₀ p hp, ← he₀ q hq, hpq]
  ·
    intro p hp
    refine ⟨e₀.trans (L (T p)), ?_, ?_⟩
    · have h1 : (fun y => extChartAt I (T p) (T y)) =ᶠ[𝓝 p]
          fun y => c + (e₀.trans (L (T p))) y := by
        filter_upwards [hU.mem_nhds hp] with q hq
        simp only [h, he₀ q hq, ContinuousLinearEquiv.trans_apply]
      rw [h1.fderiv_eq, fderiv_const_add]
      exact ((e₀.trans (L (T p))).fderiv).symm
    · show _ = Orientation.reindex ℝ E (finCongr _)
        (Orientation.map _ (L (T p)).toLinearEquiv (Orientation.reindex ℝ E (finCongr _).symm
          (Orientation.map (Fin 3) e₀.toLinearEquiv _)))
      rw [orientation_reindex_map, orientation_reindex_reindex_symm,
        ManifoldOrientation.orientation_map_map]
      rfl

end General

/-- At a point other than the right end the chart of `[-1,1]` has linear part the identity. -/
theorem chartSign_of_lt (a : Icc (-1 : ℝ) 1) (h : (a : ℝ) < 1) :
    chartSign a = ContinuousLinearEquiv.refl ℝ E1 := by
  simp [chartSign, h]

/-- At the right end the chart of `[-1,1]` has linear part minus the identity: the orientation
is not constant in charts. -/
theorem chartSign_one :
    chartSign (⟨1, by norm_num, le_rfl⟩ : Icc (-1 : ℝ) 1) = ContinuousLinearEquiv.neg ℝ := by
  simp [chartSign]

/-- Halving: `toEHalf t = toE (t / 2)`. -/
theorem toEHalf_apply (t : ℝ) : toEHalf t = toE (t / 2) := by
  simp [toEHalf, Units.smul_def, div_eq_inv_mul]

/-- The retraction onto `[-1,1]` fixes the points of `[-1,1]`. -/
theorem clamp_coe (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (clamp t : ℝ) = t := by
  rw [clamp, Set.coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]

/-- On `(-2, 2)` the retraction does nothing to `t / 2`. -/
theorem clamp_half (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : toE (clamp (t / 2) : ℝ) = toEHalf t := by
  rw [toEHalf_apply, clamp, Set.coe_projIcc, min_eq_right (by linarith [ht.2]),
    max_eq_right (by linarith [ht.1])]

/-- The open box `(-2,2)³`. -/
def squareBox : Set (ℝ × ℝ × ℝ) := Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2

theorem isOpen_squareBox : IsOpen squareBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem cube_subset_squareBox : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ squareBox := by
  rintro ⟨x, y, z⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith

/-- On the box `(-2,2)³` the map `squareMap`, read in the global coordinate, is the linear
isomorphism `squareIso`. -/
theorem squareCoord_squareMap (p : ℝ × ℝ × ℝ) (hp : p ∈ squareBox) :
    squareCoord (squareMap p) = squareIso p := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := hp
  simp only [squareCoord, squareMap, squareIso, clamp_half _ hx, clamp_half _ hy, clamp_half _ hz]
  rfl

/-- **The inhabitant.** The cube chart `(x, y, z) ↦ ((x/2, y/2), z/2)` is an oriented cube chart
of the orientation `squareOrientation` of the thickened square. -/
theorem squareChart_mem_orientedCharts :
    squareChart ∈ SkeinCube.orientedCharts squareOrientation :=
  mem_orientedCharts_ofAffineCharts squareCoord squareOffset squareSign
    extChartAt_thickenedSquare squareMap continuous_squareMap squareBox isOpen_squareBox
    cube_subset_squareBox squareIso squareCoord_squareMap

/-- The thickened square has an orientation with an oriented cube chart. -/
theorem exists_orientation_thickenedSquare :
    ∃ o : ManifoldOrientation (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1))
        ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1),
      (SkeinCube.orientedCharts o).Nonempty :=
  ⟨squareOrientation, squareChart, squareChart_mem_orientedCharts⟩

/-- The cube chart of the thickened square is injective (it is a chart, not a collapse). -/
theorem squareChart_injective : Function.Injective squareChart := by
  intro q q' hqq
  apply Subtype.ext
  apply squareIso.injective
  rw [← squareCoord_squareMap q.1 (cube_subset_squareBox q.2),
    ← squareCoord_squareMap q'.1 (cube_subset_squareBox q'.2)]
  exact congrArg squareCoord hqq

/-- The height of the cube chart of the thickened square is half the height in the cube. -/
theorem squareChart_snd (q : SkeinCube) : ((squareChart q).2 : ℝ) = q.1.2.2 / 2 := by
  obtain ⟨⟨x, y, z⟩, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := q
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  show (clamp (z / 2) : ℝ) = z / 2
  exact clamp_coe _ ⟨by linarith, by linarith⟩

/-- At a point other than the right end the chart of `[0,1]` has linear part the identity. -/
theorem unitChartSign_of_lt (a : unitInterval) (h : (a : ℝ) < 1) :
    unitChartSign a = ContinuousLinearEquiv.refl ℝ E1 := by
  simp [unitChartSign, h]

/-- At the right end the chart of `[0,1]` has linear part minus the identity: the orientation is
not constant in charts. -/
theorem unitChartSign_one : unitChartSign (1 : unitInterval) = ContinuousLinearEquiv.neg ℝ := by
  simp [unitChartSign]

/-- The value of `unitSquareOrientation` at `p`: the image, under the linear part of the chart at
`p`, of the standard orientation of `ℝ³` carried by `(x, y, z) ↦ ((x/2, y/2), z/2)`. -/
theorem unitSquareOrientation_toFun (p : ThickenedUnitSquare) :
    unitSquareOrientation.toFun p =
      Orientation.map _ (unitSquareSign p).toLinearEquiv
        (Orientation.reindex ℝ ((E1 × E1) × E1) (finCongr finrank_thickenedSquare).symm
          (Orientation.map (Fin 3) squareIso.toLinearEquiv
            Canon.Skein.StandardBall.orientation)) :=
  rfl

/-- The thickened unit square has a point. -/
theorem thickenedUnitSquare_nonempty : Nonempty ThickenedUnitSquare :=
  ⟨((⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩), 0)⟩

/-- **The inhabitant.** The orientation `unitSquareOrientation` of the thickened unit square
`([-1,1] × [-1,1]) × [0,1]` has an oriented cube chart (every orientation of a non-empty Hausdorff
smooth 3-manifold has one, `SkeinCube.orientedCharts_nonempty`). -/
theorem unitSquareOrientation_orientedCharts_nonempty :
    (SkeinCube.orientedCharts unitSquareOrientation).Nonempty := by
  have := thickenedUnitSquare_nonempty
  exact SkeinCube.orientedCharts_nonempty unitSquareOrientation

/-- The thickened unit square has an orientation with an oriented cube chart. -/
theorem exists_orientation_thickenedUnitSquare :
    ∃ o : ManifoldOrientation (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1))
        ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × unitInterval),
      (SkeinCube.orientedCharts o).Nonempty :=
  ⟨unitSquareOrientation, unitSquareOrientation_orientedCharts_nonempty⟩

/-- The open slab `ℝ² × (-2,2)`. -/
def planeSlab : Set (ℝ × ℝ × ℝ) := univ ×ˢ univ ×ˢ Ioo (-2 : ℝ) 2

theorem isOpen_planeSlab : IsOpen planeSlab := isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo)

theorem cube_subset_planeSlab : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ planeSlab := by
  rintro ⟨x, y, z⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  refine ⟨mem_univ _, mem_univ _, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith

/-- On the slab `ℝ² × (-2,2)` the map `planeMap`, read in the global coordinate, is the linear
isomorphism `planeIso`. -/
theorem planeCoord_planeMap (p : ℝ × ℝ × ℝ) (hp : p ∈ planeSlab) :
    planeCoord (planeMap p) = planeIso p := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨-, -, hz⟩ := hp
  simp only [planeCoord, planeMap, planeIso, clamp_half _ hz]
  rfl

/-- **The inhabitant.** The cube chart `(x, y, z) ↦ ((x, y), z/2)` is an oriented cube chart of
the orientation `planeOrientation` of the thickened plane. -/
theorem planeChart_mem_orientedCharts :
    planeChart ∈ SkeinCube.orientedCharts planeOrientation :=
  mem_orientedCharts_ofAffineCharts planeCoord planeOffset planeSign extChartAt_thickenedPlane
    planeMap continuous_planeMap planeSlab isOpen_planeSlab cube_subset_planeSlab planeIso
    planeCoord_planeMap

/-- The thickened plane has an orientation with an oriented cube chart. -/
theorem exists_orientation_thickenedPlane :
    ∃ o : ManifoldOrientation ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) ((ℝ × ℝ) × Icc (-1 : ℝ) 1),
      (SkeinCube.orientedCharts o).Nonempty :=
  ⟨planeOrientation, planeChart, planeChart_mem_orientedCharts⟩

/-- The cube chart of the thickened plane is injective. -/
theorem planeChart_injective : Function.Injective planeChart := by
  intro q q' hqq
  apply Subtype.ext
  apply planeIso.injective
  rw [← planeCoord_planeMap q.1 (cube_subset_planeSlab q.2),
    ← planeCoord_planeMap q'.1 (cube_subset_planeSlab q'.2)]
  exact congrArg planeCoord hqq

end ThickenedOrientationSanity
