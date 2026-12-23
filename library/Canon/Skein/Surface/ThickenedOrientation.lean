import Canon.Skein.Link.Framed

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ManifoldOrientation

section Orient

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]
variable {ι : Type*}

/-- Carrying an orientation along two linear equivalences in turn is carrying it along their
composite.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem orientation_map_map (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) (o : Orientation R M ι) :
    Orientation.map ι e₂ (Orientation.map ι e₁ o) = Orientation.map ι (e₁.trans e₂) o := by
  induction o using Module.Ray.ind with | h v hv =>
  rfl

end Orient

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If all extended charts are affine in a global coordinate `ψ`,
`extChartAt I x z = c + L x (ψ z)`, the derivative of the chart at `x`, at a point `y` of its
source, is `L x ∘ (L y)⁻¹`.
See more: none (infrastructure, calculus on manifolds).
Catalogue: infrastructure. -/
theorem hasMFDerivAt_extChartAt_of_affine (ψ : M → E) (c : E) (L : M → (E ≃L[ℝ] E))
    (h : ∀ x z, extChartAt I x z = c + L x (ψ z)) (x y : M) (hy : y ∈ (chartAt H x).source) :
    HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x) y
      (((L y).symm.trans (L x) : E ≃L[ℝ] E) : E →L[ℝ] E) := by
  refine ⟨continuousAt_extChartAt' (by rwa [extChartAt_source]), ?_⟩
  have hg : HasFDerivWithinAt (fun v : E => c + L x ((L y).symm (v - c)))
      (((L y).symm.trans (L x) : E ≃L[ℝ] E) : E →L[ℝ] E) (range I) (extChartAt I y y) := by
    have h0 : HasFDerivAt (fun v : E => ((L y).symm.trans (L x) : E ≃L[ℝ] E) v)
        (((L y).symm.trans (L x) : E ≃L[ℝ] E) : E →L[ℝ] E) (extChartAt I y y - c) :=
      ((L y).symm.trans (L x)).hasFDerivAt
    have h1 : HasFDerivAt (fun v : E => v - c) (ContinuousLinearMap.id ℝ E) (extChartAt I y y) :=
      (hasFDerivAt_id _).sub_const c
    have h2 := (h0.comp (extChartAt I y y) h1).const_add c
    exact h2.hasFDerivWithinAt
  have key : ∀ v ∈ (extChartAt I y).target,
      extChartAt I x ((extChartAt I y).symm v) = c + L x ((L y).symm (v - c)) := by
    intro v hv
    have h1 := h y ((extChartAt I y).symm v)
    rw [(extChartAt I y).right_inv hv] at h1
    rw [h x, (L y).symm_apply_eq.2 (sub_eq_of_eq_add' h1)]
  refine hg.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with v hv
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq] using key v hv
  · simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq] using key _ (mem_extChartAt_target (I := I) y)

/-- The local constancy clause of `ManifoldOrientation` for `x ↦ (L x)_* o₀`, when all extended
charts are affine in a global coordinate with linear parts `L x`.
See more: none (infrastructure, calculus on manifolds).
Catalogue: infrastructure. -/
theorem eventually_det_pos_of_affine (ψ : M → E) (c : E) (L : M → (E ≃L[ℝ] E))
    (h : ∀ x z, extChartAt I x z = c + L x (ψ z))
    (o₀ : Orientation ℝ E (Fin (Module.finrank ℝ E))) (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      b.orientation = Orientation.map _ (L x).toLinearEquiv o₀ →
      b'.orientation = Orientation.map _ (L y).toLinearEquiv o₀ →
      0 < b.det fun i ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (b' i) := by
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy b b' hb hb'
  rw [(hasMFDerivAt_extChartAt_of_affine ψ c L h x y hy).mfderiv]
  have h1 : (b'.map ((L y).symm.trans (L x)).toLinearEquiv).orientation = b.orientation := by
    have h0 : (L y).toLinearEquiv.trans ((L y).symm.trans (L x)).toLinearEquiv =
        (L x).toLinearEquiv := by
      ext v
      simp
    rw [Module.Basis.orientation_map, hb, hb', orientation_map_map, h0]
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos] at h1
  exact h1

variable [FiniteDimensional ℝ E]

/-- The orientation of a manifold all of whose extended charts are affine in one global coordinate:
`ψ : M → E`, a constant `c : E` and linear isomorphisms `L x : E ≃L[ℝ] E` with
`extChartAt I x z = c + L x (ψ z)` for all `x z : M`; `o₀` is an orientation of the model vector
space `E`, and the orientation of `T_x M = E` is the image `(L x)_* o₀` of `o₀` under the linear
part of the chart at `x`. Read through the coordinate `ψ` it is the constant orientation `o₀`.
The continuity clause of `ManifoldOrientation` holds because the chart at `x` read in the chart at
a nearby `y` has derivative `L x ∘ (L y)⁻¹` (`hasMFDerivAt_extChartAt_of_affine`).
Used for: products of closed intervals and real vector spaces, where the charts of `[a, b]` are
`z ↦ z - a` and `z ↦ b - z` (linear parts `1` and `-1`), so that a manifold with boundary and
with more than one chart is covered; `ManifoldOrientation.ofSingleChart` is the case `L x = 1`
without boundary.
Not claimed: manifolds whose transition maps are not affine (the circle with its Mathlib charts,
spheres, closed surfaces).
See more: none
Catalogue: infrastructure. -/
def ofAffineCharts (ψ : M → E) (c : E) (L : M → (E ≃L[ℝ] E))
    (h : ∀ x z, extChartAt I x z = c + L x (ψ z))
    (o₀ : Orientation ℝ E (Fin (Module.finrank ℝ E))) : ManifoldOrientation I M :=
  ⟨fun x => Orientation.map _ (L x).toLinearEquiv o₀, eventually_det_pos_of_affine ψ c L h o₀⟩

end Affine

end ManifoldOrientation

namespace ThickenedOrientation

/-- The model vector space `ℝ¹` of the interval `[-1,1]`.
See more: none (infrastructure: Mathlib's model of a closed interval).
Catalogue: infrastructure. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The linear isomorphism `ℝ ≃ ℝ¹`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def toE : ℝ ≃L[ℝ] E1 :=
  (PiLp.equivOfUnique 2 ℝ (fun (_ : Fin 1) ↦ ℝ)).symm

/-- The linear part of the chart of `[-1,1]` at `a`: the identity for the left chart `z ↦ z + 1`
(`a < 1`), minus the identity for the right chart `z ↦ 1 - z` (`a = 1`).
See more: none (infrastructure: Mathlib's two charts of a closed interval).
Catalogue: infrastructure. -/
def chartSign (a : Icc (-1 : ℝ) 1) : E1 ≃L[ℝ] E1 :=
  if (a : ℝ) < 1 then ContinuousLinearEquiv.refl ℝ _ else ContinuousLinearEquiv.neg ℝ

/-- The extended charts of `[-1,1]` are affine in the coordinate `z ↦ z`:
the chart at `a` is `z ↦ 1 + z` for `a < 1` and `z ↦ 1 - z` for `a = 1`.
See more: none (infrastructure: Mathlib's two charts of a closed interval).
Catalogue: infrastructure. -/
theorem extChartAt_Icc (a z : Icc (-1 : ℝ) 1) :
    extChartAt (𝓡∂ 1) a z = toE 1 + chartSign a (toE z) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    Icc_chartedSpaceChartAt, chartSign]
  split_ifs with h
  · rw [IccLeftChart_apply]
    ext i
    simp [toE]
    ring
  · rw [IccRightChart_apply]
    ext i
    simp [toE]
    ring

/-- Halving, as a linear isomorphism `ℝ ≃ ℝ¹`: `t ↦ t / 2`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def toEHalf : ℝ ≃L[ℝ] E1 :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2⁻¹ : ℝ) (by norm_num))).trans toE

/-- The retraction of `ℝ` onto `[-1,1]`.
See more: none (infrastructure, point-set topology).
Catalogue: infrastructure. -/
def clamp (t : ℝ) : Icc (-1 : ℝ) 1 := Set.projIcc (-1 : ℝ) 1 (by norm_num) t

/-- The retraction of `ℝ` onto `[-1,1]` is continuous.
See more: none (infrastructure, point-set topology).
Catalogue: infrastructure. -/
theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  exact continuous_projIcc

/-- The thickened square `([-1,1] × [-1,1]) × [-1,1]`: the square `[-1,1]²` (a disc with corners,
the surface of the bigon) times the interval.
See more: none (infrastructure: the thickening `F × [-1,1]` of the surface `F = [-1,1]²`).
Catalogue: infrastructure. -/
abbrev ThickenedSquare : Type := (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1

/-- The model vector space of the thickened square has dimension `3`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem finrank_thickenedSquare :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) = 3 := by
  simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceAdd]

/-- The global coordinate of the thickened square, `((x, y), z) ↦ ((x, y), z)` into its model
vector space.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def squareCoord (z : ThickenedSquare) : (E1 × E1) × E1 := ((toE z.1.1, toE z.1.2), toE z.2)

/-- The constant part `((1, 1), 1)` of the extended charts of the thickened square.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def squareOffset : (E1 × E1) × E1 := ((toE 1, toE 1), toE 1)

/-- The linear part of the extended chart of the thickened square at `x`: on each of the three
factors the identity, or minus the identity where that coordinate of `x` is `1`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def squareSign (x : ThickenedSquare) : ((E1 × E1) × E1) ≃L[ℝ] ((E1 × E1) × E1) :=
  ((chartSign x.1.1).prodCongr (chartSign x.1.2)).prodCongr (chartSign x.2)

/-- The extended charts of the thickened square are affine in `squareCoord`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem extChartAt_thickenedSquare (x z : ThickenedSquare) :
    extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) x z =
      squareOffset + squareSign x (squareCoord z) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_Icc, squareOffset, squareSign,
    squareCoord, ContinuousLinearEquiv.prodCongr_apply, Prod.mk_add_mk]

/-- The linear isomorphism `(x, y, z) ↦ ((x/2, y/2), z/2)` from `ℝ³` onto the model vector space
of the thickened square.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def squareIso : (ℝ × ℝ × ℝ) ≃L[ℝ] (E1 × E1) × E1 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
    ((toEHalf.prodCongr toEHalf).prodCongr toEHalf)

/-- An orientation of the thickened square `([-1,1] × [-1,1]) × [-1,1]`: read through the global
coordinate `((x, y), z)` it is the image of the standard orientation of `ℝ³`
(`Canon.Skein.StandardBall.orientation`, the ordered basis `v₁, v₂, v₃`) under
`(x, y, z) ↦ ((x/2, y/2), z/2)`; at a point `p` it is that orientation carried by the linear part
`squareSign p` of the chart at `p`.
The value is NOT constant in charts: at a point with one coordinate equal to `1` the chart
reverses that coordinate and the value is the mirror image.
Not claimed: equality with the orientation carried by the unscaled `(x, y, z) ↦ ((x, y), z)`
(true, halving has positive determinant; not proved here).
See more: none
Catalogue: infrastructure. -/
def squareOrientation :
    ManifoldOrientation (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ThickenedSquare :=
  ManifoldOrientation.ofAffineCharts squareCoord squareOffset squareSign
    extChartAt_thickenedSquare
    (Orientation.reindex ℝ ((E1 × E1) × E1) (finCongr finrank_thickenedSquare).symm
      (Orientation.map (Fin 3) squareIso.toLinearEquiv Canon.Skein.StandardBall.orientation))

/-- The map `(x, y, z) ↦ ((x/2, y/2), z/2)` of `ℝ³` to the thickened square, each coordinate
retracted onto `[-1,1]` (no retraction happens on the box `(-2,2)³`).
See more: none (infrastructure).
Catalogue: infrastructure. -/
def squareMap (p : ℝ × ℝ × ℝ) : ThickenedSquare :=
  ((clamp (p.1 / 2), clamp (p.2.1 / 2)), clamp (p.2.2 / 2))

/-- `squareMap` is continuous.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem continuous_squareMap : Continuous squareMap := by
  unfold squareMap
  exact ((continuous_clamp.comp (by fun_prop)).prodMk
    (continuous_clamp.comp (by fun_prop))).prodMk (continuous_clamp.comp (by fun_prop))

/-- The cube chart `(x, y, z) ↦ ((x/2, y/2), z/2)` of the thickened square: the cube `[-1,1]³`
onto the half-size cube `[-1/2,1/2]³` in the interior.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def squareChart : C(SkeinCube, ThickenedSquare) :=
  ⟨fun q => squareMap q.1, continuous_squareMap.comp continuous_subtype_val⟩

/-- The linear part of the chart of `[0,1]` at `a`: the identity for the left chart `z ↦ z`
(`a < 1`), minus the identity for the right chart `z ↦ 1 - z` (`a = 1`).
See more: none (infrastructure: Mathlib's two charts of a closed interval).
Catalogue: infrastructure. -/
def unitChartSign (a : unitInterval) : E1 ≃L[ℝ] E1 :=
  if (a : ℝ) < 1 then ContinuousLinearEquiv.refl ℝ _ else ContinuousLinearEquiv.neg ℝ

/-- The extended charts of `[0,1]` are affine in the coordinate `z ↦ z - ½`: the chart at `a` is
`z ↦ ½ + (z - ½)` for `a < 1` and `z ↦ ½ - (z - ½)` for `a = 1`.
See more: none (infrastructure: Mathlib's two charts of a closed interval).
Catalogue: infrastructure. -/
theorem extChartAt_unitInterval (a z : unitInterval) :
    extChartAt (𝓡∂ 1) a z = toE (1 / 2) + unitChartSign a (toE ((z : ℝ) - 1 / 2)) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    Icc_chartedSpaceChartAt, unitChartSign]
  split_ifs with h
  · rw [IccLeftChart_apply]
    ext i
    simp [toE]
  · rw [IccRightChart_apply]
    ext i
    simp [toE]
    ring

/-- The thickened unit square `([-1,1] × [-1,1]) × [0,1]`: the square `[-1,1]²` times the unit
interval (the thickening `Σ × [0,1]` of cobordisms over the surface `Σ = [-1,1]²`).
See more: none (infrastructure: the thickening `F × [0,1]` of the surface `F = [-1,1]²`).
Catalogue: infrastructure. -/
abbrev ThickenedUnitSquare : Type := (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × unitInterval

/-- The global coordinate `((x, y), z) ↦ ((x, y), z - ½)` of the thickened unit square into its
model vector space.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def unitSquareCoord (z : ThickenedUnitSquare) : (E1 × E1) × E1 :=
  ((toE z.1.1, toE z.1.2), toE ((z.2 : ℝ) - 1 / 2))

/-- The constant part `((1, 1), ½)` of the extended charts of the thickened unit square.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def unitSquareOffset : (E1 × E1) × E1 := ((toE 1, toE 1), toE (1 / 2))

/-- The linear part of the extended chart of the thickened unit square at `x`: on each of the
three factors the identity, or minus the identity where that coordinate of `x` is `1`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def unitSquareSign (x : ThickenedUnitSquare) : ((E1 × E1) × E1) ≃L[ℝ] ((E1 × E1) × E1) :=
  ((chartSign x.1.1).prodCongr (chartSign x.1.2)).prodCongr (unitChartSign x.2)

/-- The extended charts of the thickened unit square are affine in `unitSquareCoord`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem extChartAt_thickenedUnitSquare (x z : ThickenedUnitSquare) :
    extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) x z =
      unitSquareOffset + unitSquareSign x (unitSquareCoord z) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_Icc, extChartAt_unitInterval,
    unitSquareOffset, unitSquareSign, unitSquareCoord, ContinuousLinearEquiv.prodCongr_apply,
    Prod.mk_add_mk]

/-- An orientation of the thickened unit square `([-1,1] × [-1,1]) × [0,1]` on the product model:
read through the global coordinate `((x, y), z - ½)` it is the image of the standard orientation
of `ℝ³` (`Canon.Skein.StandardBall.orientation`) under `(x, y, z) ↦ ((x/2, y/2), z/2)`; at a point
`p` it is that orientation carried by the linear part `unitSquareSign p` of the chart at `p` (as
`squareOrientation` of `([-1,1] × [-1,1]) × [-1,1]`). So the surface coordinates `x, y` followed
by the height `z` are positively oriented.
The value is NOT constant in charts: at a point with one coordinate equal to `1` the chart
reverses that coordinate and the value is the mirror image.
See more: none (infrastructure: the product orientation of a box, for the thickening `Σ × [0,1]`
over the square; a convention of this library; no sentence of the sources quoted settles it).
Catalogue: infrastructure. -/
def unitSquareOrientation :
    ManifoldOrientation (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ThickenedUnitSquare :=
  ManifoldOrientation.ofAffineCharts unitSquareCoord unitSquareOffset unitSquareSign
    extChartAt_thickenedUnitSquare
    (Orientation.reindex ℝ ((E1 × E1) × E1) (finCongr finrank_thickenedSquare).symm
      (Orientation.map (Fin 3) squareIso.toLinearEquiv Canon.Skein.StandardBall.orientation))

/-- The thickened plane `(ℝ × ℝ) × [-1,1]`.
See more: none (infrastructure: the thickening `F × [-1,1]` of the surface `F = ℝ²`).
Catalogue: infrastructure. -/
abbrev ThickenedPlane : Type := (ℝ × ℝ) × Icc (-1 : ℝ) 1

/-- The model vector space of the thickened plane has dimension `3`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem finrank_thickenedPlane :
    Module.finrank ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) = 3 := by
  simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin,
    Nat.reduceAdd]

/-- The global coordinate of the thickened plane, `((x, y), z) ↦ ((x, y), z)` into its model
vector space.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def planeCoord (z : ThickenedPlane) : (ℝ × ℝ) × E1 := (z.1, toE z.2)

/-- The constant part `((0, 0), 1)` of the extended charts of the thickened plane.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def planeOffset : (ℝ × ℝ) × E1 := (0, toE 1)

/-- The linear part of the extended chart of the thickened plane at `x`: the identity on the
plane, and on the interval factor the identity, or minus the identity where the height is `1`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def planeSign (x : ThickenedPlane) : ((ℝ × ℝ) × E1) ≃L[ℝ] ((ℝ × ℝ) × E1) :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr (chartSign x.2)

/-- The extended charts of the thickened plane are affine in `planeCoord`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem extChartAt_thickenedPlane (x z : ThickenedPlane) :
    extChartAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) x z = planeOffset + planeSign x (planeCoord z) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_Icc, planeOffset, planeSign,
    planeCoord, ContinuousLinearEquiv.prodCongr_apply, Prod.mk_add_mk,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, ContinuousLinearEquiv.coe_refl',
    zero_add]

/-- The linear isomorphism `(x, y, z) ↦ ((x, y), z/2)` from `ℝ³` onto the model vector space of
the thickened plane.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
def planeIso : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) × E1 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
    ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr toEHalf)

/-- An orientation of the thickened plane `(ℝ × ℝ) × [-1,1]`: read through the global coordinate
`((x, y), z)` it is the image of the standard orientation of `ℝ³`
(`Canon.Skein.StandardBall.orientation`) under `(x, y, z) ↦ ((x, y), z/2)`; at a point `p` it is
that orientation carried by the linear part `planeSign p` of the chart at `p`. The value is not constant in charts: at height `1` the
chart reverses the height and the value is the mirror image.
Not claimed: equality with the orientation carried by the unscaled `(x, y, z) ↦ ((x, y), z)`
(true; not proved here).
See more: none
Catalogue: infrastructure. -/
def planeOrientation :
    ManifoldOrientation ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) ThickenedPlane :=
  ManifoldOrientation.ofAffineCharts planeCoord planeOffset planeSign extChartAt_thickenedPlane
    (Orientation.reindex ℝ ((ℝ × ℝ) × E1) (finCongr finrank_thickenedPlane).symm
      (Orientation.map (Fin 3) planeIso.toLinearEquiv Canon.Skein.StandardBall.orientation))

/-- The map `(x, y, z) ↦ ((x, y), z/2)` of `ℝ³` to the thickened plane, the height retracted onto
`[-1,1]` (no retraction happens on the slab `ℝ² × (-2,2)`).
See more: none (infrastructure).
Catalogue: infrastructure. -/
def planeMap (p : ℝ × ℝ × ℝ) : ThickenedPlane := ((p.1, p.2.1), clamp (p.2.2 / 2))

/-- `planeMap` is continuous.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem continuous_planeMap : Continuous planeMap := by
  unfold planeMap
  exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_clamp.comp (by fun_prop))

/-- The cube chart `(x, y, z) ↦ ((x, y), z/2)` of the thickened plane: the cube `[-1,1]³` onto
`[-1,1]² × [-1/2,1/2]`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def planeChart : C(SkeinCube, ThickenedPlane) :=
  ⟨fun q => planeMap q.1, continuous_planeMap.comp continuous_subtype_val⟩

end ThickenedOrientation
