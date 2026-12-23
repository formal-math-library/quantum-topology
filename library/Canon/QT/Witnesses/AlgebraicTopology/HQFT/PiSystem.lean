import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.AlgebraicTopology.HQFT.PiSystem.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.CWComplex.Classical.Finite

open Set Metric Filter Topology Bundle Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.HQFT.PiSystem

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
def circleOrientation : HQFT.ManifoldOrientation (𝓡 1) Circle where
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
def pointedCircle : HQFT.PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := circleOrientation
  basepoints := {1}
  existsUnique_basepoint m :=
    ⟨1, ⟨Set.mem_singleton 1, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ 1⟩, fun p hp => hp.1⟩

/-- The circle `S¹` with the identity characteristic map `S¹ → S¹ = K(ℤ, 1)`: the
`(S¹, 1)`-manifold whose characteristic class is the generator of `π₁(S¹) = ℤ`. -/
def circleX : HQFT.XManifold.{0} Circle 1 1 :=
  { pointedCircle with
    charMap := ContinuousMap.id Circle
    charMap_basepoint := fun _ hp => hp }

/-- The norm of a vector of `Fin 1 → ℝ` (sup norm) is the absolute value of its coordinate. -/
theorem norm_fin_one (s : Fin 1 → ℝ) : ‖s‖ = |s 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm s 0

theorem mem_ball_fin_one {s : Fin 1 → ℝ} : s ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |s 0| < 1 := by
  rw [mem_ball_zero_iff, norm_fin_one]

theorem mem_closedBall_fin_one {s : Fin 1 → ℝ} :
    s ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |s 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_fin_one]

theorem mem_sphere_fin_one {s : Fin 1 → ℝ} : s ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |s 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one]

/-- The edge chart `t ↦ exp(π(t + 1))`: it runs once round `S¹` from `1` (at `t = -1`) back to
`1` (at `t = 1`). -/
def edgeMap (t : Fin 1 → ℝ) : Circle := Circle.exp (Real.pi * (t 0 + 1))

/-- The inverse of the edge chart on `S¹ ∖ {1}`: `z ↦ arg(exp(π) z) / π ∈ (-1, 1)`. -/
def edgeInv (z : Circle) : Fin 1 → ℝ := fun _ =>
  Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi

theorem continuous_edgeMap : Continuous edgeMap :=
  Circle.exp.continuous.comp (by fun_prop)

/-- The endpoints `t = ±1` of the edge go to the vertex `1`. -/
theorem edgeMap_eq_one {s : Fin 1 → ℝ} (hs : |s 0| = 1) : edgeMap s = 1 := by
  show Circle.exp (Real.pi * (s 0 + 1)) = 1
  rcases (abs_eq zero_le_one).1 hs with h | h
  · rw [h, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
  · rw [h, show Real.pi * (-1 + 1) = 0 by ring, Circle.exp_zero]

/-- The open edge misses the vertex. -/
theorem edgeMap_ne_one {t : Fin 1 → ℝ} (ht : |t 0| < 1) : edgeMap t ≠ 1 := by
  intro h
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm1 : (m : ℝ) < 1 := by nlinarith
  have hm0' : (0 : ℤ) < m := Int.cast_pos.1 hm0
  have hm1' : m < 1 := by exact_mod_cast hm1
  omega

theorem arg_ne_pi_of_ne_one {z : Circle} (hz : z ≠ 1) :
    Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) ≠ Real.pi := by
  intro h
  have h1 := Circle.exp_arg (Circle.exp Real.pi * z)
  rw [h] at h1
  exact hz (mul_left_cancel (h1.symm.trans (mul_one _).symm))

theorem abs_edgeInv_lt_one {z : Circle} (hz : z ≠ 1) : |edgeInv z 0| < 1 := by
  have hpi := Real.pi_pos
  show |Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi| < 1
  rw [abs_div, abs_of_pos hpi, div_lt_one hpi, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (arg_ne_pi_of_ne_one hz)⟩

theorem edgeInv_edgeMap {t : Fin 1 → ℝ} (ht : |t 0| < 1) : edgeInv (edgeMap t) = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  funext i
  rw [Subsingleton.elim i 0]
  show Complex.arg ((Circle.exp Real.pi * Circle.exp (Real.pi * (t 0 + 1)) : Circle) : ℂ) /
    Real.pi = t 0
  rw [← Circle.exp_add, show Real.pi + Real.pi * (t 0 + 1) = Real.pi * t 0 + 2 * Real.pi by ring,
    Circle.exp_add_two_pi, Circle.arg_exp (by nlinarith) (by nlinarith),
    mul_div_cancel_left₀ _ hpi.ne']

theorem edgeMap_edgeInv (z : Circle) : edgeMap (edgeInv z) = z := by
  have hpi := Real.pi_pos
  show Circle.exp (Real.pi * (Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi + 1))
    = z
  rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one, Circle.exp_add, Circle.exp_arg,
    mul_comm (Circle.exp Real.pi) z, mul_assoc, ← Circle.exp_add,
    show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi, mul_one]

/-- `exp(π) z` lies in the slit plane when `z ≠ 1`: its argument is not `π`. -/
theorem mem_slitPlane_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ((Circle.exp Real.pi * z : Circle) : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.2 ⟨arg_ne_pi_of_ne_one hz, Circle.coe_ne_zero _⟩

theorem continuousOn_edgeInv : ContinuousOn edgeInv {z : Circle | z ≠ 1} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_pi.2 fun _ => ?_
  show ContinuousAt
    (fun w : Circle => Complex.arg ((Circle.exp Real.pi * w : Circle) : ℂ) / Real.pi) z
  refine ContinuousAt.div_const ?_ _
  exact ContinuousAt.comp (f := fun w : Circle => ((Circle.exp Real.pi * w : Circle) : ℂ))
    (Complex.continuousAt_arg (mem_slitPlane_of_ne_one hz))
    (continuous_subtype_val.comp (continuous_const.mul continuous_id)).continuousAt

/-- The edge chart as a partial equivalence: source the open interval, target `S¹ ∖ {1}`. -/
def edgeChart : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun := edgeMap
  invFun := edgeInv
  source := ball 0 1
  target := {z | z ≠ 1}
  map_source' _ ht := edgeMap_ne_one (mem_ball_fin_one.1 ht)
  map_target' _ hz := mem_ball_fin_one.2 (abs_edgeInv_lt_one hz)
  left_inv' _ ht := edgeInv_edgeMap (mem_ball_fin_one.1 ht)
  right_inv' z _ := edgeMap_edgeInv z

/-- The vertex chart: the point `1` as a `0`-cell. -/
def vertexChart : PartialEquiv (Fin 0 → ℝ) Circle where
  toFun _ := 1
  invFun _ := 0
  source := ball 0 1
  target := {1}
  map_source' _ _ := Set.mem_singleton 1
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' t _ := Subsingleton.elim _ t
  right_inv' _ hz := (Set.mem_singleton_iff.1 hz).symm

/-- The cells of the circle: one vertex (dimension `0`), one edge (dimension `1`), nothing else. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps: the vertex chart and the edge chart. -/
def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => vertexChart
  | 1, _ => edgeChart
  | _ + 2, i => PEmpty.elim i

theorem eventually_isEmpty_circleCell : ∀ᶠ n in Filter.atTop, IsEmpty (circleCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn => by
    rcases n with _ | _ | n
    · exact absurd hn (by omega)
    · exact absurd hn (by omega)
    · exact ⟨fun i => PEmpty.elim i⟩⟩

theorem finite_circleCell (n : ℕ) : Finite (circleCell n) := by
  rcases n with _ | _ | n
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite PEmpty)

theorem circleMap_source (n : ℕ) (i : circleCell n) : (circleMap n i).source = ball 0 1 := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact PEmpty.elim i

theorem circleMap_continuousOn (n : ℕ) (i : circleCell n) :
    ContinuousOn (circleMap n i) (closedBall 0 1) := by
  rcases n with _ | _ | n
  · exact continuousOn_const
  · exact continuous_edgeMap.continuousOn
  · exact PEmpty.elim i

theorem circleMap_continuousOn_symm (n : ℕ) (i : circleCell n) :
    ContinuousOn (circleMap n i).symm (circleMap n i).target := by
  rcases n with _ | _ | n
  · exact continuousOn_const
  · exact continuousOn_edgeInv
  · exact PEmpty.elim i

/-- The open vertex `{1}` and the open edge `S¹ ∖ {1}` are disjoint. -/
theorem disjoint_vertex_edge (i : circleCell 0) (j : circleCell 1) :
    Disjoint (circleMap 0 i '' ball 0 1) (circleMap 1 j '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, -, rfl⟩ ⟨s, hs, hz⟩
  exact edgeMap_ne_one (mem_ball_fin_one.1 hs) hz

theorem circleMap_pairwiseDisjoint : (univ : Set (Σ n, circleCell n)).PairwiseDisjoint
    fun ni => circleMap ni.1 ni.2 '' ball 0 1 := by
  rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | m, j⟩ - hne
  · have h : i = j := Subsingleton.elim (α := Unit) i j
    exact absurd (congrArg (Sigma.mk _) h) hne
  · exact disjoint_vertex_edge i j
  · exact PEmpty.elim j
  · exact (disjoint_vertex_edge j i).symm
  · have h : i = j := Subsingleton.elim (α := Unit) i j
    exact absurd (congrArg (Sigma.mk _) h) hne
  · exact PEmpty.elim j
  · exact PEmpty.elim i
  · exact PEmpty.elim i
  · exact PEmpty.elim i

/-- The edge is attached to the vertex: both endpoints `t = ±1` go to `1`. -/
theorem circleMap_mapsTo (n : ℕ) (i : circleCell n) : MapsTo (circleMap n i) (sphere 0 1)
    (⋃ (m < n) (j : circleCell m), circleMap m j '' closedBall 0 1) := by
  rcases n with _ | _ | n
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]
    exact mapsTo_empty _ _
  · intro s hs
    refine mem_iUnion₂.2 ⟨0, by omega, mem_iUnion.2 ⟨(), ?_⟩⟩
    exact ⟨0, mem_closedBall_self zero_le_one, (edgeMap_eq_one (mem_sphere_fin_one.1 hs)).symm⟩
  · exact PEmpty.elim i

/-- The closed edge is the whole circle. -/
theorem circleMap_union :
    ⋃ (n : ℕ) (j : circleCell n), circleMap n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion₂.2 ⟨1, (), ?_⟩
  by_cases hz : z = 1
  · refine ⟨fun _ => 1, mem_closedBall_fin_one.2 abs_one.le, ?_⟩
    rw [hz]
    exact edgeMap_eq_one (s := fun _ => 1) abs_one
  · exact ⟨edgeInv z, mem_closedBall_fin_one.2 (abs_edgeInv_lt_one hz).le, edgeMap_edgeInv z⟩

/-- `S¹` as a finite CW complex with one vertex `1` and one edge, no faces. -/
instance circleCW : CWComplex (univ : Set Circle) :=
  CWComplex.mkFinite univ circleCell circleMap eventually_isEmpty_circleCell finite_circleCell
    circleMap_source circleMap_continuousOn circleMap_continuousOn_symm
    circleMap_pairwiseDisjoint circleMap_mapsTo circleMap_union

/-- The circle has no cells of dimension `≥ 2`. -/
theorem isEmpty_cell_add_two (n : ℕ) : IsEmpty (cell (univ : Set Circle) (n + 2)) :=
  ⟨fun Δ => PEmpty.elim Δ⟩

/-- Turaev-regularity holds vacuously: the circle has no faces. -/
theorem hasRegularFaces_circle : HasRegularFaces (univ : Set Circle) := fun Δ => PEmpty.elim Δ

/-- The base point `1` of the circle is its vertex. -/
theorem one_mem_vertices : (1 : Circle) ∈ vertices (univ : Set Circle) :=
  mem_iUnion.2 ⟨(), ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩

/-- The circle's CW structure, keyed on the carrier of the X-manifold `circleX`. -/
instance circleXCW : CWComplex (univ : Set circleX.M) := circleCW

/-- Model: the one-vertex, one-edge CW structure is a CW-decomposition of the degree-one
`(S¹, 1)`-manifold `S¹ → S¹`: no faces, and the base point `1` is the vertex (Turaev §7.2,
the CW-decomposition of an X-manifold). -/
theorem circleX_isCWDecomposition : circleX.IsCWDecomposition where
  hasRegularFaces Δ := PEmpty.elim Δ
  basepoints_subset p hp := by
    obtain rfl : p = (1 : Circle) := hp
    exact one_mem_vertices

/-- Model: the ℤ-system on the one-edge circle with holonomy the generator, `g_e = 1 ∈ ℤ`
(written multiplicatively), `g_{e⁻¹} = -1`: the combinatorial form of the generator loop of
`π₁(S¹) = ℤ` (Turaev §7.2, a π-system on a regular CW-complex). There are no faces, so (ii) is
vacuous. -/
def circleSystem : Topology.CWComplex.PiSystem (univ : Set Circle) (Multiplicative ℤ) where
  toFun ε := if ε.2 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)
  map_rev := by
    rintro ⟨e, b⟩
    cases b <;> simp [OrientedEdge.rev]
  prod_boundary Δ _ _ := PEmpty.elim Δ

/-- The model is not the trivial system: the edge carries the generator. -/
theorem circleSystem_ne_one (e : cell (univ : Set Circle) 1) : circleSystem (e, true) ≠ 1 := by
  show Multiplicative.ofAdd (1 : ℤ) ≠ 1
  simp

end QT.Witnesses.AlgebraicTopology.HQFT.PiSystem

end
