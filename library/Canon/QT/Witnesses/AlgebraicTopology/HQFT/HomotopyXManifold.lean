import Canon.AlgebraicTopology.HQFT.HomotopyXManifold
import Canon.AlgebraicTopology.HQFT.HomotopyXManifold.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

open HQFT HQFT.Sanity

namespace QT.Witnesses.AlgebraicTopology.HQFT.HomotopyXManifold

/-- The coordinate of a vector of `ℝ¹`. -/
def coord (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

theorem smul_single_eq (w : EuclideanSpace ℝ (Fin 1)) :
    w 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = w := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr w]
  rw [Fin.sum_univ_one, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

theorem eq_zero_of_coord {w : EuclideanSpace ℝ (Fin 1)} (h : coord w = 0) : w = 0 := by
  have h' : w 0 = 0 := h
  rw [← smul_single_eq w, h', zero_smul]

theorem coord_ne_zero {w : EuclideanSpace ℝ (Fin 1)} (hw : w ≠ 0) : coord w ≠ 0 :=
  fun h => hw (eq_zero_of_coord h)

theorem continuous_coord : Continuous coord :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0 :
    Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0)

/-- In dimension one a linear map is multiplication by its determinant. -/
theorem coord_apply_eq_det_mul
    (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    coord (T w) =
      LinearMap.det (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord w := by
  have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      T (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_unique,
      LinearMap.toMatrix_apply, Fin.default_eq_zero, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rfl
  rw [hdet, coord, coord]
  conv_lhs => rw [← smul_single_eq w]
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- The sign bookkeeping of the coherence condition, over `ℝ`. -/
theorem sign_aux {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hb : b = d * c)
    (hac : 0 < a * c) :
    0 < (if 0 < a then (1 : ℝ) else -1) * (if 0 < b then (1 : ℝ) else -1) * d := by
  subst hb
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hc with hc | hc <;>
    rcases lt_or_gt_of_ne hd with hd | hd <;> split_ifs with h1 h2 <;> nlinarith

theorem cast_ite_sign (p : Prop) [Decidable p] :
    ((((if p then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) = if p then (1 : ℝ) else -1 := by
  split_ifs <;> simp

/-- A nonzero vector of the Lie algebra of `S¹`: `e₁ ∈ T₁S¹ = ℝ¹`. -/
def circleGen : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem circleGen_ne_zero : circleGen ≠ 0 := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp [circleGen] at h0

/-- The left-invariant vector field `g ↦ d(L_g)₁ e₁` of `S¹`, as a vector of `T_g S¹ = ℝ¹`. -/
def circleField (g : Circle) : EuclideanSpace ℝ (Fin 1) :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle) circleGen g

/-- The left-invariant vector field is nowhere zero: `d(L_{g⁻¹})_g` inverts `d(L_g)₁`. -/
theorem circleField_ne_zero (g : Circle) : circleField g ≠ 0 := by
  intro h
  have hd : ∀ a x : Circle, MDifferentiableAt (𝓡 1) (𝓡 1) (a * ·) x := fun a x =>
    (contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := a)).mdifferentiableAt one_ne_zero
  have h1 : HasMFDerivAt (𝓡 1) (𝓡 1) ((g⁻¹ * ·) ∘ (g * ·)) (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (g * ·) 1)) :=
    HasMFDerivAt.comp (1 : Circle) (hd g⁻¹ (g * 1)).hasMFDerivAt (hd g 1).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) (𝓡 1) id (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (g * ·) 1)) :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun x => (inv_mul_cancel_left g x).symm)
  have h3 := h2.mfderiv
  rw [mfderiv_id] at h3
  have h4 := DFunLike.congr_fun h3 circleGen
  simp only [ContinuousLinearMap.coe_id', id_eq] at h4
  have h5 : mfderiv (𝓡 1) (𝓡 1) (g * ·) (1 : Circle) circleGen = 0 := h
  have h6 : mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)
      (mfderiv (𝓡 1) (𝓡 1) (g * ·) (1 : Circle) circleGen) = 0 := by
    rw [h5]
    exact map_zero _
  exact circleGen_ne_zero (h4.trans h6)

/-- The left-invariant vector field as a section of the tangent bundle. -/
def fieldSection (h : Circle) : TangentBundle (𝓡 1) Circle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) h (circleField h)

/-- The vector field at `h`, read in the preferred chart at `g`. -/
def fieldIn (g h : Circle) : EuclideanSpace ℝ (Fin 1) :=
  tangentCoordChange (𝓡 1) h g h (circleField h)

theorem fieldIn_self (g : Circle) : fieldIn g g = circleField g :=
  tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 1) g)

theorem fieldIn_comp {g h : Circle} (hh : h ∈ (extChartAt (𝓡 1) g).source) :
    tangentCoordChange (𝓡 1) g h h (fieldIn g h) = circleField h := by
  rw [fieldIn, tangentCoordChange_comp ⟨⟨mem_extChartAt_source (I := 𝓡 1) h, hh⟩,
    mem_extChartAt_source (I := 𝓡 1) h⟩,
    tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 1) h)]

/-- Read in the chart at `g`, the vector field is continuous near `g`: it is the second
component of the trivialisation at `g` applied to the (continuous) field. -/
theorem continuousAt_fieldIn (g : Circle) : ContinuousAt (fieldIn g) g := by
  have hV : Continuous fieldSection :=
    (contMDiff_mulInvariantVectorField (I := 𝓡 1) (G := Circle) circleGen).continuous
  have hmem : fieldSection g ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have hT : ContinuousAt
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g) ∘ fieldSection) g := by
    refine ContinuousAt.comp (f := fieldSection) (x := g) ?_ hV.continuousAt
    exact (Trivialization.continuousOn _).continuousAt
      ((trivializationAt _ _ g).open_source.mem_nhds hmem)
  have heq : fieldIn g = Prod.snd ∘
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g) ∘ fieldSection) := rfl
  rw [heq]
  exact continuous_snd.continuousAt.comp hT

/-- The sign of the preferred chart at `g`: the sign of the left-invariant vector field read in
that chart. -/
def circleSign (g : Circle) : ℤˣ := if 0 < coord (circleField g) then 1 else -1

/-- The counterclockwise orientation of the unit circle `S¹ ⊂ ℂ`, as chart signs: at `g` the
sign of `d(L_g)₁ e₁` in the preferred chart at `g`. Coherent because, for `h` near `g`, the
field read in the chart at `g` keeps the sign it has at `g`, and the coordinate change from
the chart at `g` to the chart at `h` multiplies it by its determinant. -/
def circleOrientation : ManifoldOrientation (𝓡 1) Circle where
  sign := circleSign
  eventually_coherent g := by
    have ha : coord (circleField g) ≠ 0 := coord_ne_zero (circleField_ne_zero g)
    have hpos : 0 < coord (circleField g) * coord (fieldIn g g) := by
      rw [fieldIn_self]
      exact mul_self_pos.2 ha
    have hcont : ContinuousAt (fun h => coord (circleField g) * coord (fieldIn g h)) g :=
      continuousAt_const.mul (continuous_coord.continuousAt.comp (continuousAt_fieldIn g))
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) g, hcont.eventually (lt_mem_nhds hpos)]
      with h hh hac
    have hb : coord (circleField h) =
        LinearMap.det (tangentCoordChange (𝓡 1) g h h :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord (fieldIn g h) := by
      rw [← fieldIn_comp hh]
      exact coord_apply_eq_det_mul _ _
    have hc : coord (fieldIn g h) ≠ 0 := fun h0 =>
      coord_ne_zero (circleField_ne_zero h) (by rw [hb, h0, mul_zero])
    have hd : LinearMap.det (tangentCoordChange (𝓡 1) g h h :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h0 =>
      coord_ne_zero (circleField_ne_zero h) (by rw [hb, h0, zero_mul])
    simp only [circleSign, Units.val_mul, Int.cast_mul, cast_ite_sign]
    exact sign_aux ha hc hd hb hac

/-- The oriented circle `S¹` with base point `1`: a pointed closed oriented `1`-manifold. -/
def pointedCircle : PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := circleOrientation
  basepoints := {1}
  existsUnique_basepoint m :=
    ⟨1, ⟨Set.mem_singleton 1, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ 1⟩, fun p hp => hp.1⟩

/-- The degree-two map `z ↦ z²` of the circle. -/
def squareMap : C(Circle, Circle) := ⟨fun z => z ^ 2, continuous_pow 2⟩

theorem squareMap_apply (z : Circle) : squareMap z = z ^ 2 := rfl

/-- The degree-two map sends the base point `1` to `1`. -/
theorem squareMap_basepoint : ∀ p ∈ ({1} : Set Circle), squareMap p = 1 := fun p hp => by
  rw [Set.mem_singleton_iff.1 hp, squareMap_apply, one_pow]

/-- The circle with the degree-two characteristic map `z ↦ z²`: the `(S¹, 1)`-manifold whose
characteristic class is twice the generator of `π₁(S¹, 1) = ℤ`. -/
def circleSquareX : HQFT.XManifold.{0} Circle 1 1 :=
  { pointedCircle with
    charMap := squareMap
    charMap_basepoint := squareMap_basepoint }

/-- The degree-two map as a map of pairs `(S¹, {1}) → (S¹, 1)`. -/
def squareBasedMap : BasedMap Circle 1 Circle pointedCircle.basepoints :=
  ⟨squareMap, squareMap_basepoint⟩

/-- The homotopy `(S¹, 1)`-manifold `(S¹, [z ↦ z²])`: the oriented circle with base point `1`
and the homotopy class rel `{1}` of the degree-two map. -/
def circleSquareHXM : HQFT.HomotopyXManifold.{0} Circle 1 1 := circleSquareX.toHomotopy

/-- The class of `circleSquareHXM` is the class of the degree-two map. -/
theorem circleSquareHXM_charClass :
    circleSquareHXM.charClass = BasedMap.HomotopyClass.mk squareBasedMap := rfl

/-- The degree-two map is a representative of the class of `circleSquareHXM`. -/
def squareRep : circleSquareHXM.charClass.Rep := ⟨squareBasedMap, rfl⟩

/-- The identity X-homeomorphism of the degree-two homotopy `(S¹, 1)`-manifold. -/
def circleSquareXHomeomorph : circleSquareHXM.XHomeomorph circleSquareHXM := hRefl circleSquareHXM

end QT.Witnesses.AlgebraicTopology.HQFT.HomotopyXManifold

end
