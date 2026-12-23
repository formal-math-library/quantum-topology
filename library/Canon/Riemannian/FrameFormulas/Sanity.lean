/-
Tests for the frame formulas: Levi-Civita coefficients, curl and divergence on an oriented
Riemannian 3-manifold with a global positively oriented orthonormal frame.
-/
import Canon.Riemannian.FrameFormulas
import Canon.Geometry.Manifold.VectorBundle.Connection.VectorCalculus
import Canon.Lemmas.Riemannian.FrameExamples
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

/-!
# Tests for the frame formulas

* General facts, for every `Riemannian.LeviCivitaFrame`: the frame is a basis of each tangent
  space; the expansion `∇_{e_i} e_j = ∑ k, coeff i j k • e_k`; the antisymmetry of the
  coefficients, their torsion relation and the Koszul formula; uniqueness of the Levi-Civita
  connection; the formulas for `∇X`, `div X` and `curl X` in terms of the components of `X` and
  the coefficients; `div X = trace ∇X`; the curl as the axis of the antisymmetric part of `∇X`;
  independence of the frame; the sign of the curl under reversal of the orientation; links with
  `CovariantDerivative.frameDivergence`, `CovariantDerivative.frameCurl` and Mathlib's
  `CovariantDerivative.IsMetricCompatible`.
* Flat `ℝ³`: vanishing coefficients, the classical divergence and curl, the radial field and a
  rotation field.
* Hyperbolic space in horospherical coordinates: the table of coefficients, the divergence and
  curl of the normal field of the horospheres, and the curl of `e^{-3t} e₁`.
* Non-examples and the convention at points where a field is not differentiable.
-/

namespace Riemannian

namespace LeviCivitaFrame

section General

open Bundle
open scoped Manifold ContDiff

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M ↦ TangentSpace I x)} {o : Manifold.Orientation I M}

/-- The connection of a `LeviCivitaFrame` has no torsion. -/
theorem torsion_free (F : LeviCivitaFrame g o) : F.conn.torsion = 0 :=
  (Subtype.property F).1.1

/-- The connection of a `LeviCivitaFrame` is compatible with the metric:
`v (Y · Z) = ∇_v Y · Z + Y · ∇_v Z`. -/
theorem metric_compatible (F : LeviCivitaFrame g o) (Y Z : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x v =
      g.inner x (F.conn Y x v) (Z x) + g.inner x (Y x) (F.conn Z x v) :=
  (Subtype.property F).1.2 Y Z x v hY hZ

/-- The frame fields of a `LeviCivitaFrame` are smooth. -/
theorem contMDiff_vec (F : LeviCivitaFrame g o) (i : Fin 3) : CMDiff ∞ (T% (F.vec i)) :=
  (Subtype.property F).2.1 i

/-- The frame of a `LeviCivitaFrame` is orthonormal at every point. -/
theorem orthonormal (F : LeviCivitaFrame g o) (x : M) (i j : Fin 3) :
    g.inner x (F.vec i x) (F.vec j x) = if i = j then 1 else 0 :=
  (Subtype.property F).2.2.1 x i j

/-- The frame of a `LeviCivitaFrame` is positively oriented at every point. -/
theorem positive (F : LeviCivitaFrame g o) (x : M) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I x), (∀ i, b i = F.vec i x) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        o.toFun x :=
  (Subtype.property F).2.2.2 x

/-- The frame fields are differentiable at every point. -/
theorem mdifferentiableAt_vec (F : LeviCivitaFrame g o) (i : Fin 3) (x : M) :
    MDiffAt (T% (F.vec i)) x :=
  (F.contMDiff_vec i x).mdifferentiableAt (by simp)

/-- The inner product of two differentiable vector fields is a differentiable function. -/
theorem mdifferentiableAt_inner {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ g.inner y (Y y) (Z y)) x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact MDifferentiableAt.inner_bundle (b := fun y : M ↦ y) hY hZ

/-- The basis of the tangent space at `x` formed by the frame. -/
noncomputable def basis (F : LeviCivitaFrame g o) (x : M) :
    Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
  (F.positive x).choose

/-- The vectors of the basis at `x` are the values of the frame fields. -/
theorem basis_apply (F : LeviCivitaFrame g o) (x : M) (i : Fin 3) : F.basis x i = F.vec i x :=
  (F.positive x).choose_spec.1 i

/-- The orientation of the manifold is the one defined by the frame: the frame determines it. -/
theorem basis_orientation (F : LeviCivitaFrame g o) (x : M) :
    ((F.basis x).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation = o.toFun x :=
  (F.positive x).choose_spec.2

/-- The coordinates of a tangent vector in the frame are its inner products with the frame. -/
theorem basis_repr (F : LeviCivitaFrame g o) (x : M) (v : TangentSpace I x) (k : Fin 3) :
    (F.basis x).repr v k = g.inner x v (F.vec k x) := by
  conv_rhs => rw [← (F.basis x).sum_repr v]
  simp [map_sum, F.basis_apply, F.orthonormal]

/-- Every tangent vector is the sum of its components along the frame:
`v = ∑ k, (v · e_k) e_k`. -/
theorem sum_inner_smul_vec (F : LeviCivitaFrame g o) (x : M) (v : TangentSpace I x) :
    ∑ k, g.inner x v (F.vec k x) • F.vec k x = v := by
  conv_rhs => rw [← (F.basis x).sum_repr v]
  simp [F.basis_repr, F.basis_apply]

/-- The expansion of the connection in the frame: `∇_{e_i} e_j = ∑ k, (∇_{e_i} e_j · e_k) e_k`,
with the Levi-Civita coefficients as components. -/
theorem conn_vec_eq_sum_coeff (F : LeviCivitaFrame g o) (i j : Fin 3) (x : M) :
    F.conn (F.vec j) x (F.vec i x) = ∑ k, F.coeff i j k x • F.vec k x :=
  (F.sum_inner_smul_vec x _).symm

/-- The frame coefficients of a connection compatible with the metric are antisymmetric in the
last two indices. -/
theorem inner_cov_vec_antisymm (F : LeviCivitaFrame g o)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (hmet : ∀ (Y Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x),
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x v =
          g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v))
    (i j k : Fin 3) (x : M) :
    g.inner x (cov (F.vec j) x (F.vec i x)) (F.vec k x) =
      -g.inner x (cov (F.vec k) x (F.vec i x)) (F.vec j x) := by
  have h := hmet (F.vec j) (F.vec k) x (F.vec i x) (F.mdifferentiableAt_vec j x)
    (F.mdifferentiableAt_vec k x)
  have hconst : (fun y ↦ g.inner y (F.vec j y) (F.vec k y)) =
      fun _ ↦ (if j = k then (1 : ℝ) else 0) := funext fun y ↦ F.orthonormal y j k
  rw [hconst, mvfderiv_const, g.symm x (F.vec j x)] at h
  simp only [zero_apply] at h
  linarith

/-- The frame coefficients of a torsion-free connection: their antisymmetric part in the first
two indices is given by the brackets of the frame fields. -/
theorem inner_cov_vec_sub (F : LeviCivitaFrame g o)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (htor : cov.torsion = 0) (i j k : Fin 3) (x : M) :
    g.inner x (cov (F.vec j) x (F.vec i x)) (F.vec k x)
        - g.inner x (cov (F.vec i) x (F.vec j x)) (F.vec k x) =
      g.inner x (VectorField.mlieBracket I (F.vec i) (F.vec j) x) (F.vec k x) := by
  have h := (cov.torsion_eq_zero_iff).mp htor (F.mdifferentiableAt_vec i x)
    (F.mdifferentiableAt_vec j x)
  rw [← h]
  simp

/-- The Koszul formula in an orthonormal frame: the frame coefficients of a torsion-free
connection compatible with the metric are `(c i j k - c j k i + c k i j) / 2`, where
`c i j k = [e_i, e_j] · e_k`. -/
theorem inner_cov_vec_eq_koszul (F : LeviCivitaFrame g o)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (htor : cov.torsion = 0)
    (hmet : ∀ (Y Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x),
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x v =
          g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v))
    (i j k : Fin 3) (x : M) :
    g.inner x (cov (F.vec j) x (F.vec i x)) (F.vec k x) =
      (g.inner x (VectorField.mlieBracket I (F.vec i) (F.vec j) x) (F.vec k x)
        - g.inner x (VectorField.mlieBracket I (F.vec j) (F.vec k) x) (F.vec i x)
        + g.inner x (VectorField.mlieBracket I (F.vec k) (F.vec i) x) (F.vec j x)) / 2 := by
  have t1 := F.inner_cov_vec_sub cov htor i j k x
  have t2 := F.inner_cov_vec_sub cov htor j k i x
  have t3 := F.inner_cov_vec_sub cov htor k i j x
  have a1 := F.inner_cov_vec_antisymm cov hmet i j k x
  have a2 := F.inner_cov_vec_antisymm cov hmet j k i x
  have a3 := F.inner_cov_vec_antisymm cov hmet k i j x
  linarith

/-- The Levi-Civita coefficients are antisymmetric in the last two indices:
`∇_{e_i} e_j · e_k = -∇_{e_i} e_k · e_j`. -/
theorem coeff_antisymm (F : LeviCivitaFrame g o) (i j k : Fin 3) (x : M) :
    F.coeff i j k x = -F.coeff i k j x :=
  F.inner_cov_vec_antisymm F.conn F.metric_compatible i j k x

/-- No torsion: `∇_{e_i} e_j · e_k - ∇_{e_j} e_i · e_k = [e_i, e_j] · e_k`. -/
theorem coeff_sub_coeff (F : LeviCivitaFrame g o) (i j k : Fin 3) (x : M) :
    F.coeff i j k x - F.coeff j i k x =
      g.inner x (VectorField.mlieBracket I (F.vec i) (F.vec j) x) (F.vec k x) :=
  F.inner_cov_vec_sub F.conn F.torsion_free i j k x

/-- The Koszul formula: the Levi-Civita coefficients are determined by the brackets of the frame
fields, `∇_{e_i} e_j · e_k = ([e_i, e_j] · e_k - [e_j, e_k] · e_i + [e_k, e_i] · e_j) / 2`. -/
theorem coeff_eq_koszul (F : LeviCivitaFrame g o) (i j k : Fin 3) (x : M) :
    F.coeff i j k x =
      (g.inner x (VectorField.mlieBracket I (F.vec i) (F.vec j) x) (F.vec k x)
        - g.inner x (VectorField.mlieBracket I (F.vec j) (F.vec k) x) (F.vec i x)
        + g.inner x (VectorField.mlieBracket I (F.vec k) (F.vec i) x) (F.vec j x)) / 2 :=
  F.inner_cov_vec_eq_koszul F.conn F.torsion_free F.metric_compatible i j k x

/-- A vector field is the sum of its components along the frame, as a field. -/
theorem eq_sum_inner_smul_vec (F : LeviCivitaFrame g o) (X : Π x : M, TangentSpace I x) :
    X = fun y ↦ ∑ j, g.inner y (X y) (F.vec j y) • F.vec j y :=
  funext fun y ↦ (F.sum_inner_smul_vec y (X y)).symm

/-- The covariant derivative in terms of components: for `X = ∑ j, X^j e_j`,
`∇_v X = ∑ j, (X^j ∇_v e_j + v(X^j) e_j)`. -/
theorem conn_sum_smul_vec (F : LeviCivitaFrame g o)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (f : Fin 3 → M → ℝ) {x : M} (hf : ∀ j, MDiffAt (f j) x) (v : TangentSpace I x) :
    cov (fun y ↦ ∑ j, f j y • F.vec j y) x v =
      ∑ j, (f j x • cov (F.vec j) x v + mvfderiv I (f j) x v • F.vec j x) :=
  cov.apply_sum_smul Finset.univ F.vec f hf (fun j ↦ F.mdifferentiableAt_vec j x) v

/-- Uniqueness of the Levi-Civita connection: a torsion-free connection compatible with the
metric agrees with the connection of the frame on every vector field, at every point where the
field is differentiable. -/
theorem conn_unique (F : LeviCivitaFrame g o)
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (htor : cov.torsion = 0)
    (hmet : ∀ (Y Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x),
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x v =
          g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v))
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    cov X x = F.conn X x := by
  have hvec : ∀ j i, cov (F.vec j) x (F.vec i x) = F.conn (F.vec j) x (F.vec i x) := by
    intro j i
    rw [← F.sum_inner_smul_vec x (cov (F.vec j) x (F.vec i x)),
      ← F.sum_inner_smul_vec x (F.conn (F.vec j) x (F.vec i x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [F.inner_cov_vec_eq_koszul cov htor hmet,
      F.inner_cov_vec_eq_koszul F.conn F.torsion_free F.metric_compatible]
  have hframe : ∀ j, cov (F.vec j) x = F.conn (F.vec j) x := by
    intro j
    refine ContinuousLinearMap.coe_injective ((F.basis x).ext fun i ↦ ?_)
    simpa [F.basis_apply] using hvec j i
  have hf : ∀ j, MDiffAt (fun y ↦ g.inner y (X y) (F.vec j y)) x := fun j ↦
    mdifferentiableAt_inner hX (F.mdifferentiableAt_vec j x)
  ext v
  rw [F.eq_sum_inner_smul_vec X, F.conn_sum_smul_vec cov _ hf, F.conn_sum_smul_vec F.conn _ hf]
  simp [hframe]

/-- Two frames for the same metric carry the same connection: the Levi-Civita connection does not
depend on the frame. -/
theorem conn_eq_conn {o' : Manifold.Orientation I M} (F : LeviCivitaFrame g o)
    (F' : LeviCivitaFrame g o') {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) : F'.conn X x = F.conn X x :=
  F.conn_unique F'.conn F'.torsion_free F'.metric_compatible hX

/-- At a point where the field is differentiable, the divergence is the frame sum
`∑ i, ∇_{e_i} X · e_i`. -/
theorem div_of_mdifferentiableAt (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    F.div X x = ∑ i : Fin 3, g.inner x (F.conn X x (F.vec i x)) (F.vec i x) := by
  simp [div, hX]

/-- At a point where the field is not differentiable, the divergence is `0`. -/
theorem div_of_not_mdifferentiableAt (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x}
    {x : M} (hX : ¬ MDiffAt (T% X) x) : F.div X x = 0 := by
  simp [div, hX]

/-- At a point where the field is differentiable, the curl is the frame sum
`∑ i, (∇_{e_i} X · e_{i+1} - ∇_{e_{i+1}} X · e_i) e_{i+2}`. -/
theorem curl_of_mdifferentiableAt (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x}
    {x : M} (hX : MDiffAt (T% X) x) :
    F.curl X x = ∑ i : Fin 3, (g.inner x (F.conn X x (F.vec i x)) (F.vec (i + 1) x)
      - g.inner x (F.conn X x (F.vec (i + 1) x)) (F.vec i x)) • F.vec (i + 2) x := by
  simp [curl, hX]

/-- At a point where the field is not differentiable, the curl is `0`. -/
theorem curl_of_not_mdifferentiableAt (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x}
    {x : M} (hX : ¬ MDiffAt (T% X) x) : F.curl X x = 0 := by
  simp [curl, hX]

/-- The divergence is the trace of the endomorphism `Y ↦ ∇_Y X` of the tangent space. -/
theorem div_eq_trace (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    F.div X x = LinearMap.trace ℝ (TangentSpace I x)
      (F.conn X x : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
  rw [F.div_of_mdifferentiableAt hX, LinearMap.trace_eq_matrix_trace ℝ (F.basis x), Matrix.trace]
  simp [LinearMap.toMatrix_apply, F.basis_repr, F.basis_apply]

/-- The curl is the axis of the antisymmetric part of `∇X`: for all tangent vectors `u`, `v`,
`∇_u X · v - ∇_v X · u = det (curl X, u, v)`, the determinant in the frame, that is, the
oriented volume of the three vectors. With the cross product this reads
`∇_u X · v - ∇_v X · u = ((curl X) × u) · v`. -/
theorem inner_conn_sub_eq_det (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (u v : TangentSpace I x) :
    g.inner x (F.conn X x u) v - g.inner x (F.conn X x v) u =
      (F.basis x).det ![F.curl X x, u, v] := by
  have hu := (F.sum_inner_smul_vec x u).symm
  have hv := (F.sum_inner_smul_vec x v).symm
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, F.basis_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [F.curl_of_mdifferentiableAt hX]
  conv_lhs => rw [hu, hv]
  simp [Fin.sum_univ_three, F.orthonormal, map_add, map_smul]
  ring

/-- The divergence does not depend on the frame, nor on the orientation. -/
theorem div_eq_div {o' : Manifold.Orientation I M} (F : LeviCivitaFrame g o)
    (F' : LeviCivitaFrame g o') : F'.div = F.div := by
  funext X x
  by_cases hX : MDiffAt (T% X) x
  · rw [F.div_eq_trace hX, F'.div_eq_trace hX, F.conn_eq_conn F' hX]
  · rw [F.div_of_not_mdifferentiableAt hX, F'.div_of_not_mdifferentiableAt hX]

/-- The frame is an orthonormal basis for the inner product that the metric gives to the tangent
space. -/
theorem orthonormal_basis (F : LeviCivitaFrame g o) (x : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    Orthonormal ℝ (F.basis x) := by
  intro _
  rw [orthonormal_iff_ite]
  intro i j
  rw [F.basis_apply, F.basis_apply]
  exact F.orthonormal x i j

/-- The determinant form of the frame at `x` is the volume form of the oriented Riemannian
manifold: two positively oriented orthonormal frames have the same determinant form. -/
theorem basis_det_eq (F F' : LeviCivitaFrame g o) (x : M) :
    (F'.basis x).det = (F.basis x).det := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h := (OrthonormalBasis.same_orientation_iff_det_eq_det
    (e := (F'.basis x).toOrthonormalBasis (F'.orthonormal_basis x))
    (f := (F.basis x).toOrthonormalBasis (F.orthonormal_basis x))).mpr (by
      have h1 := F.basis_orientation x
      rw [← F'.basis_orientation x, Module.Basis.orientation_reindex,
        Module.Basis.orientation_reindex] at h1
      simpa using ((Orientation.reindex ℝ (TangentSpace I x) _).injective h1).symm)
  simpa using h

/-- Frames of opposite orientations have opposite determinant forms. -/
theorem basis_det_eq_neg (F : LeviCivitaFrame g o) (F' : LeviCivitaFrame g (-o)) (x : M) :
    (F'.basis x).det = -(F.basis x).det := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h := OrthonormalBasis.det_eq_neg_det_of_opposite_orientation
    ((F'.basis x).toOrthonormalBasis (F'.orthonormal_basis x))
    ((F.basis x).toOrthonormalBasis (F.orthonormal_basis x)) (by
      intro hcon
      have h1 := F.basis_orientation x
      have h2 := F'.basis_orientation x
      simp only [Module.Basis.toBasis_toOrthonormalBasis] at hcon
      rw [Module.Basis.orientation_reindex] at h1 h2
      rw [hcon, h1] at h2
      have h3 : o.toFun x = -o.toFun x := h2
      exact Module.Ray.ne_neg_self _ h3)
  simpa using h

/-- The component of a vector along `e_k` is the oriented volume that it spans with `e_{k+1}` and
`e_{k+2}`. -/
theorem basis_det_vec (F : LeviCivitaFrame g o) (x : M) (w : TangentSpace I x) (k : Fin 3) :
    (F.basis x).det ![w, F.vec (k + 1) x, F.vec (k + 2) x] = g.inner x w (F.vec k x) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, F.basis_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fin_cases k <;> simp [F.orthonormal]

/-- A tangent vector is determined by its inner products with the frame. -/
theorem ext_inner (F : LeviCivitaFrame g o) (x : M) {w w' : TangentSpace I x}
    (h : ∀ k, g.inner x w (F.vec k x) = g.inner x w' (F.vec k x)) : w = w' := by
  rw [← F.sum_inner_smul_vec x w, ← F.sum_inner_smul_vec x w']
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

/-- The curl does not depend on the frame: it is the curl of the oriented Riemannian manifold. -/
theorem curl_eq_curl (F F' : LeviCivitaFrame g o) : F'.curl = F.curl := by
  funext X x
  by_cases hX : MDiffAt (T% X) x
  · refine F.ext_inner x fun k ↦ ?_
    rw [← F.basis_det_vec, ← F.basis_det_vec, ← F.inner_conn_sub_eq_det hX, ← F.basis_det_eq F',
      ← F'.inner_conn_sub_eq_det hX, F.conn_eq_conn F' hX]
  · rw [F.curl_of_not_mdifferentiableAt hX, F'.curl_of_not_mdifferentiableAt hX]

/-- Reversing the orientation of the manifold changes the sign of the curl. -/
theorem curl_eq_neg_curl (F : LeviCivitaFrame g o) (F' : LeviCivitaFrame g (-o))
    (X : Π x : M, TangentSpace I x) (x : M) : F'.curl X x = -F.curl X x := by
  by_cases hX : MDiffAt (T% X) x
  · refine F.ext_inner x fun k ↦ ?_
    have h := F'.inner_conn_sub_eq_det hX (F.vec (k + 1) x) (F.vec (k + 2) x)
    rw [F.basis_det_eq_neg F', F.conn_eq_conn F' hX, F.inner_conn_sub_eq_det hX] at h
    simp only [AlternatingMap.neg_apply, F.basis_det_vec] at h
    simp only [map_neg, neg_apply]
    linarith
  · rw [F.curl_of_not_mdifferentiableAt hX, F'.curl_of_not_mdifferentiableAt hX, neg_zero]

/-- A field with differentiable components in the frame is differentiable. -/
theorem mdifferentiableAt_sum_smul_vec (F : LeviCivitaFrame g o) (f : Fin 3 → M → ℝ) {x : M}
    (hf : ∀ j, MDiffAt (f j) x) : MDiffAt (T% (fun y ↦ ∑ j, f j y • F.vec j y)) x :=
  MDifferentiableAt.sum_section fun j _ ↦ (hf j).smul_section (F.mdifferentiableAt_vec j x)

/-- The divergence from the components and the Levi-Civita coefficients: for `X = ∑ j, X^j e_j`,
`div X = ∑ i, (e_i(X^i) + ∑ j, X^j (∇_{e_i} e_j · e_i))`. -/
theorem div_sum_smul_vec (F : LeviCivitaFrame g o) (f : Fin 3 → M → ℝ) {x : M}
    (hf : ∀ j, MDiffAt (f j) x) :
    F.div (fun y ↦ ∑ j, f j y • F.vec j y) x =
      ∑ i, (mvfderiv I (f i) x (F.vec i x) + ∑ j, f j x * F.coeff i j i x) := by
  rw [F.div_of_mdifferentiableAt (F.mdifferentiableAt_sum_smul_vec f hf)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.conn_sum_smul_vec F.conn f hf]
  simp [coeff, Finset.sum_add_distrib, F.orthonormal, add_comm]

/-- The curl from the components and the Levi-Civita coefficients: for `X = ∑ j, X^j e_j`, the
component of `curl X` along `e_{i+2}` is
`e_i(X^{i+1}) - e_{i+1}(X^i) + ∑ j, X^j (∇_{e_i} e_j · e_{i+1} - ∇_{e_{i+1}} e_j · e_i)`. -/
theorem curl_sum_smul_vec (F : LeviCivitaFrame g o) (f : Fin 3 → M → ℝ) {x : M}
    (hf : ∀ j, MDiffAt (f j) x) :
    F.curl (fun y ↦ ∑ j, f j y • F.vec j y) x =
      ∑ i : Fin 3, (mvfderiv I (f (i + 1)) x (F.vec i x) - mvfderiv I (f i) x (F.vec (i + 1) x)
        + ∑ j, f j x * (F.coeff i j (i + 1) x - F.coeff (i + 1) j i x)) • F.vec (i + 2) x := by
  rw [F.curl_of_mdifferentiableAt (F.mdifferentiableAt_sum_smul_vec f hf)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.conn_sum_smul_vec F.conn f hf, F.conn_sum_smul_vec F.conn f hf]
  congr 1
  simp [coeff, Finset.sum_add_distrib, F.orthonormal, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Link with `CovariantDerivative.divergence`, the trace of `∇X`. -/
theorem div_eq_divergence (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) : F.div X x = F.conn.divergence X x :=
  F.div_eq_trace hX

/-- Link with `CovariantDerivative.curl`, the curl of the endomorphism `∇X` of the oriented
inner product space that the metric and the orientation make of each tangent space. -/
theorem curl_eq_curl_conn (F : LeviCivitaFrame g o) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : ∀ x : M, Fact (Module.finrank ℝ (TangentSpace I x) = 3) :=
      fun _ ↦ ⟨finrank_euclideanSpace_fin⟩
    F.curl X x = F.conn.curl (fun y ↦ (F.basis y).orientation) X x := by
  intro _ _
  rw [CovariantDerivative.curl, Orientation.curl_eq_sum_orthonormalBasis _ _
    ((F.basis x).toOrthonormalBasis (F.orthonormal_basis x)) (by simp),
    F.curl_of_mdifferentiableAt hX]
  simp [F.basis_apply]
  rfl

/-- Link with Mathlib: the compatibility law of the structure is Mathlib's
`CovariantDerivative.IsMetricCompatible` for the inner products that the metric gives to the
tangent spaces. Together with `torsion_free` this is the definition of the Levi-Civita
connection. -/
theorem conn_isMetricCompatible (F : LeviCivitaFrame g o) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    F.conn.IsMetricCompatible := by
  intro _
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  exact F.metric_compatible σ τ x (X x) hσ hτ

end General

section Flat

open Bundle
open scoped Manifold ContDiff

/-- Euclidean space `ℝ³` with its flat metric, the standard orientation, the flat connection
`∇_v X = dX(v)` and the standard frame `∂₀, ∂₁, ∂₂`. -/
noncomputable def euclidean : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (Manifold.Orientation.euclidean 3) :=
  Subtype.mk (christoffelConn 0, scaledFrame fun _ _ ↦ 1)
    ⟨⟨christoffelConn_torsion fun _ _ _ ↦ rfl, christoffelConn_zero_metric⟩,
      contMDiff_scaledFrame fun _ ↦ contDiff_const, scaledFrame_one_orthonormal,
      scaledFrame_positive fun _ _ ↦ one_pos⟩

/-- The frame fields of `euclidean` are the coordinate vectors. -/
theorem euclidean_vec (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.vec i x = (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
  one_smul ℝ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The connection of `euclidean` is the derivative of the field as a map. -/
theorem euclidean_conn (X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace (𝓡 3) x) :
    euclidean.conn X x v = fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x v :=
  (christoffelConn_apply 0 X x v).trans
    (add_zero (fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x v))

set_option backward.isDefEq.respectTransparency false in
/-- The inner product of a tangent vector of flat `ℝ³` with a frame vector is a coordinate. -/
theorem euclidean_inner_vec (x w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x w (euclidean.vec k x) = w k := by
  rw [flatMetric_inner_apply, euclidean_vec]
  exact (EuclideanSpace.inner_single_right k (1 : ℝ) w).trans (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- In flat space all Levi-Civita coefficients of the standard frame vanish. -/
theorem euclidean_coeff (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.coeff i j k x = 0 := by
  have h : (fun y ↦ (euclidean.vec j y : EuclideanSpace ℝ (Fin 3))) =
      fun _ ↦ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
    funext fun y ↦ euclidean_vec j y
  rw [coeff, euclidean_inner_vec, euclidean_conn, h, fderiv_fun_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On `ℝ³` the frame formula is the classical divergence `∂₀X₀ + ∂₁X₁ + ∂₂X₂`. -/
theorem euclidean_div (X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3))
    (hX : DifferentiableAt ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x) :
    euclidean.div X x = ∑ i : Fin 3,
      fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x
        (EuclideanSpace.single i (1 : ℝ)) i := by
  rw [euclidean.div_of_mdifferentiableAt (mdifferentiableAt_section_iff.mpr hX)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [euclidean_inner_vec, euclidean_conn, euclidean_vec]

set_option backward.isDefEq.respectTransparency false in
/-- On `ℝ³` the frame formula is the classical curl
`(∂₁X₂ - ∂₂X₁, ∂₂X₀ - ∂₀X₂, ∂₀X₁ - ∂₁X₀)`. -/
theorem euclidean_curl (X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3))
    (hX : DifferentiableAt ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x) :
    (euclidean.curl X x : EuclideanSpace ℝ (Fin 3)) =
      !₂[fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single 1 (1 : ℝ)) 2
          - fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single 2 1) 1,
        fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single 2 (1 : ℝ)) 0
          - fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single 0 1) 2,
        fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single 0 (1 : ℝ)) 1
          - fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x
            (EuclideanSpace.single 1 (1 : ℝ)) 0] := by
  rw [euclidean.curl_of_mdifferentiableAt (mdifferentiableAt_section_iff.mpr hX)]
  simp only [euclidean_inner_vec]
  simp only [euclidean_conn, euclidean_vec]
  exact sum_smul_single_add_two fun i ↦
    fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (EuclideanSpace.single i (1 : ℝ)) (i + 1)
      - fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x
        (EuclideanSpace.single (i + 1) (1 : ℝ)) i

/-- The radial field `X(y) = y` of `ℝ³` has divergence `3`, the dimension. -/
theorem euclidean_div_radial (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.div radialField x = 3 := by
  refine (euclidean_div _ x differentiableAt_id).trans ?_
  simp

/-- The radial field `X(y) = y` of `ℝ³` has curl `0`. -/
theorem euclidean_curl_radial (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.curl radialField x = 0 := by
  refine (euclidean_curl _ x differentiableAt_id).trans ?_
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The rotation field about the third axis has curl `(0, 0, 2)`: twice the angular velocity,
along the axis in the direction given by the right-hand rule. -/
theorem euclidean_curl_rotationField (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.curl rotationField x = (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) := by
  refine (euclidean_curl _ x rotationMap.differentiableAt).trans ?_
  rw [show (fun y ↦ rotationMap y) = ⇑rotationMap from rfl, ContinuousLinearMap.fderiv]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · simp [rotationMap]
  · simp [rotationMap]
  · simp [rotationMap]
    norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The rotation field has divergence `0`: a rotation is trace free. -/
theorem euclidean_div_rotationField (x : EuclideanSpace ℝ (Fin 3)) :
    euclidean.div rotationField x = 0 := by
  refine (euclidean_div _ x rotationMap.differentiableAt).trans ?_
  rw [show (fun y ↦ rotationMap y) = ⇑rotationMap from rfl, ContinuousLinearMap.fderiv]
  simp [Fin.sum_univ_three, rotationMap]

end Flat

section Hyperbolic

open Bundle
open scoped Manifold ContDiff

/-- Hyperbolic space `H³` in horospherical coordinates `(t, x₁, x₂)`, with the metric
`dt² + e^{2t} (dx₁² + dx₂²)`, the orientation of the coordinates, its Levi-Civita connection and
the frame `e₀ = ∂_t`, `e₁ = e^{-t} ∂_{x₁}`, `e₂ = e^{-t} ∂_{x₂}` of unit vectors along the
coordinate directions. -/
noncomputable def horospherical :
    LeviCivitaFrame hyperbolicMetric (Manifold.Orientation.euclidean 3) :=
  Subtype.mk (horoConn, horoFrame)
    ⟨⟨horoConn_torsion, horoConn_metric⟩, contMDiff_horoFrame, horoFrame_orthonormal,
      horoFrame_positive⟩

/-- The Levi-Civita connection of hyperbolic space in the horospherical frame, as nine vector
fields: `∇_{e₀} e₀ = ∇_{e₀} e₁ = ∇_{e₀} e₂ = 0`; `∇_{e₁} e₀ = e₁`, `∇_{e₁} e₁ = -e₀`,
`∇_{e₁} e₂ = 0`; `∇_{e₂} e₀ = e₂`, `∇_{e₂} e₂ = -e₀`, `∇_{e₂} e₁ = 0`. -/
theorem horospherical_conn_vec (x : EuclideanSpace ℝ (Fin 3)) :
    (horospherical.conn (horospherical.vec 0) x (horospherical.vec 0 x) = 0 ∧
      horospherical.conn (horospherical.vec 1) x (horospherical.vec 0 x) = 0 ∧
      horospherical.conn (horospherical.vec 2) x (horospherical.vec 0 x) = 0) ∧
    (horospherical.conn (horospherical.vec 0) x (horospherical.vec 1 x) = horospherical.vec 1 x ∧
      horospherical.conn (horospherical.vec 1) x (horospherical.vec 1 x) =
        -horospherical.vec 0 x ∧
      horospherical.conn (horospherical.vec 2) x (horospherical.vec 1 x) = 0) ∧
    (horospherical.conn (horospherical.vec 0) x (horospherical.vec 2 x) = horospherical.vec 2 x ∧
      horospherical.conn (horospherical.vec 2) x (horospherical.vec 2 x) =
        -horospherical.vec 0 x ∧
      horospherical.conn (horospherical.vec 1) x (horospherical.vec 2 x) = 0) := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := horoConn_horoFrame x
  exact ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h22, h21⟩

/-- The Levi-Civita coefficients `∇_{e_i} e_j · e_k` of hyperbolic space in the horospherical
frame: `1` for `(i, j, k) = (1, 0, 1)` and `(2, 0, 2)`, `-1` for `(1, 1, 0)` and `(2, 2, 0)`, and
`0` for the other twenty-three triples. -/
theorem horospherical_coeff (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    horospherical.coeff i j k x =
      (![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]],
          ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ℝ) i j k := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h22, h21⟩ := horospherical_conn_vec x
  have ho := horospherical.orthonormal x
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [coeff, h00, h01, h02, h10, h11, h12, h20, h21, h22, ho]

/-- The unit normal field `e₀ = ∂_t` of the horospheres `t = const` has divergence `2`: the
horospheres have mean curvature `1` in each of their two directions. In flat space a constant
field has divergence `0`. -/
theorem horospherical_div_vec_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horospherical.div (horospherical.vec 0) x = 2 := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h22, h21⟩ := horospherical_conn_vec x
  have ho := horospherical.orthonormal x
  rw [horospherical.div_of_mdifferentiableAt (horospherical.mdifferentiableAt_vec 0 x)]
  simp [Fin.sum_univ_three, h00, h10, h20, ho]
  norm_num

/-- The unit normal field `e₀ = ∂_t` of the horospheres has curl `0`. -/
theorem horospherical_curl_vec_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horospherical.curl (horospherical.vec 0) x = 0 := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h22, h21⟩ := horospherical_conn_vec x
  have ho := horospherical.orthonormal x
  rw [horospherical.curl_of_mdifferentiableAt (horospherical.mdifferentiableAt_vec 0 x)]
  simp [Fin.sum_univ_three, h00, h10, h20, ho]

/-- The derivative of `e^{-3t}` along the horospherical frame: `e₀(e^{-3t}) = -3 e^{-3t}` and
`e₁(e^{-3t}) = e₂(e^{-3t}) = 0`. -/
theorem mvfderiv_exp_horospherical_vec (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-3 * y 0)) x
        (horospherical.vec i x) = if i = 0 then -3 * Real.exp (-3 * x 0) else 0 := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-3 * y 0))
      (Real.exp (-3 * x 0) • ((-3 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul
      (-3)).exp
  rw [mvfderiv_eq_fderiv, h.fderiv]
  fin_cases i <;> simp [horospherical, vec, horoFrame, scaledFrame]
  ring

/-- The worked example of the source: in hyperbolic space, the field `Z = e^{-3t} e₁` has
`curl Z = (∇_{e₀} Z · e₁ - ∇_{e₁} Z · e₀) e₂ = -2 e^{-3t} e₂`. The derivative of the component
gives `-3 e^{-3t}` and the coefficient `∇_{e₁} e₁ · e₀ = -1` gives `+e^{-3t}`. -/
theorem horospherical_curl_exp_smul_vec_one (x : EuclideanSpace ℝ (Fin 3)) :
    horospherical.curl (fun y ↦ Real.exp (-3 * y 0) • horospherical.vec 1 y) x =
      (-2 * Real.exp (-3 * x 0)) • horospherical.vec 2 x := by
  have hZ : (fun y ↦ Real.exp (-3 * y 0) • horospherical.vec 1 y) =
      fun y ↦ ∑ j : Fin 3, (![fun _ ↦ 0, fun y ↦ Real.exp (-3 * y 0), fun _ ↦ 0] :
        Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) j y • horospherical.vec j y := by
    funext y
    simp [Fin.sum_univ_three]
  have hf : ∀ j : Fin 3, MDiffAt ((![fun _ ↦ 0, fun y ↦ Real.exp (-3 * y 0), fun _ ↦ 0] :
      Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) j) x := by
    intro j
    refine mdifferentiableAt_iff_differentiableAt.mpr ?_
    fin_cases j
    · exact differentiableAt_const _
    · exact ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.const_mul (-3)).exp
    · exact differentiableAt_const _
  rw [hZ, horospherical.curl_sum_smul_vec _ hf]
  simp [Fin.sum_univ_three, horospherical_coeff, mvfderiv_exp_horospherical_vec, mvfderiv_const,
    -neg_mul]
  module

end Hyperbolic

section NonExamples

open Bundle
open scoped Manifold ContDiff

/-- Flat `ℝ³` with the reversed orientation, the flat connection and the frame `∂₀, ∂₂, ∂₁`. -/
noncomputable def euclideanSwap : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
    (-Manifold.Orientation.euclidean 3) :=
  Subtype.mk (christoffelConn 0, swapFrame)
    ⟨⟨christoffelConn_torsion fun _ _ _ ↦ rfl, christoffelConn_zero_metric⟩,
      contMDiff_swapFrame, swapFrame_orthonormal, swapFrame_negative⟩

/-- Reversing the orientation of `ℝ³` reverses the curl: computed in the frame `∂₀, ∂₂, ∂₁`,
which is positive for the reversed orientation, the rotation field about the third axis has curl
`(0, 0, -2)`. -/
theorem euclideanSwap_curl_rotationField (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSwap.curl rotationField x = (!₂[0, 0, -2] : EuclideanSpace ℝ (Fin 3)) := by
  rw [euclidean.curl_eq_neg_curl euclideanSwap, euclidean_curl_rotationField]
  change -(!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, -2]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp

/-- The divergence does not see the orientation: in the frame `∂₀, ∂₂, ∂₁` the radial field
still has divergence `3`. -/
theorem euclideanSwap_div_radial (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSwap.div radialField x = 3 := by
  rw [euclidean.div_eq_div euclideanSwap]
  exact euclidean_div_radial x

/-- In flat `ℝ³` the divergence of the radial field is `3` whatever the Levi-Civita connection
and the orthonormal frame that the formula is given: a connection that is not compatible with the
flat metric, or a frame that is not of unit length, would give another number. -/
theorem flat_div_radialField
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    F.div radialField x = 3 := by
  rw [euclidean.div_eq_div F]
  exact euclidean_div_radial x

/-- In flat `ℝ³` with its standard orientation the curl of the rotation field about the third
axis is `(0, 0, 2)` whatever the Levi-Civita connection and the positively oriented orthonormal
frame that the formula is given: a connection with torsion, or a frame of the other orientation,
would give another vector. -/
theorem flat_curl_rotationField
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    F.curl rotationField x = (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) := by
  rw [euclidean.curl_eq_curl F]
  exact euclidean_curl_rotationField x

/-- Non-example: the frame `∂₀, ∂₂, ∂₁` is not positively oriented for the standard orientation
of `ℝ³`, so no frame of the oriented manifold `ℝ³` has these fields. -/
theorem vec_ne_swapFrame
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) : F.vec ≠ swapFrame := by
  intro h
  refine swap_not_positive 0 (F.basis 0) ?_ ?_ ?_ (F.basis_orientation 0)
  · rw [F.basis_apply, h]
    rfl
  · rw [F.basis_apply, h]
    rfl
  · rw [F.basis_apply, h]
    rfl

/-- Non-example: the fields `2 ∂₀, 2 ∂₁, 2 ∂₂` are orthogonal but not of unit length, so they are
not the frame of any `LeviCivitaFrame` of flat `ℝ³`. -/
theorem vec_ne_scaledFrame_two
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) : F.vec ≠ scaledFrame fun _ _ ↦ 2 := by
  intro h
  have h1 := F.orthonormal 0 0 0
  rw [h, flatMetric_inner_apply] at h1
  change inner ℝ ((2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    ((2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) = 1 at h1
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left] at h1
  simp at h1
  norm_num at h1

/-- Non-example: the connection with the hyperbolic Christoffel symbols has no torsion but is
not compatible with the flat metric, so it is not the connection of any `LeviCivitaFrame` of
flat `ℝ³`. -/
theorem flat_conn_ne_horoConn
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) : F.conn ≠ horoConn := by
  intro h
  have hX : MDiffAt (T% (euclidean.vec 0)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    euclidean.mdifferentiableAt_vec 0 0
  have h1 := euclidean.conn_eq_conn F hX
  rw [h] at h1
  have h2 := congrArg (fun A ↦ A (euclidean.vec 1 0)) h1
  have h3 : euclidean.conn (euclidean.vec 0) 0 (euclidean.vec 1 0) = 0 := by
    have := euclidean.conn_vec_eq_sum_coeff 1 0 0
    simpa [euclidean_coeff] using this
  simp only [h3] at h2
  have h4 : horoConn (euclidean.vec 0) 0 (euclidean.vec 1 0) =
      horoGamma 0 (EuclideanSpace.single 1 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [horoConn, christoffelConn_apply]
    have hc : (fun y ↦ (euclidean.vec 0 y : EuclideanSpace ℝ (Fin 3))) =
        fun _ ↦ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
      funext fun y ↦ euclidean_vec 0 y
    rw [hc, fderiv_fun_const, euclidean_vec, euclidean_vec]
    exact zero_add _
  rw [h4, horoGamma_apply] at h2
  have h5 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h2
  simp at h5
  exact one_ne_zero h5

/-- Non-example: the connection with symbols `twistGamma` is compatible with the flat metric but
has torsion, so it is not the connection of any `LeviCivitaFrame`. -/
theorem flat_conn_ne_twist
    (F : LeviCivitaFrame (flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)) : F.conn ≠ christoffelConn twistGamma := by
  intro h
  exact christoffelConn_twistGamma_torsion (h ▸ F.torsion_free)

/-- Non-example: the coordinate fields `∂_t, ∂_{x₁}, ∂_{x₂}` are not orthonormal for the
hyperbolic metric (at `t = 1` the field `∂_{x₁}` has length `e`), so they are not the frame of
any `LeviCivitaFrame` of hyperbolic space. -/
theorem hyperbolic_vec_ne_scaledFrame_one
    (F : LeviCivitaFrame hyperbolicMetric (Manifold.Orientation.euclidean 3)) :
    F.vec ≠ scaledFrame fun _ _ ↦ 1 := by
  intro h
  have h1 := F.orthonormal (EuclideanSpace.single 0 (1 : ℝ)) 1 1
  rw [h] at h1
  change warpedMetric Real.exp Real.exp (EuclideanSpace.single 0 (1 : ℝ))
    ((1 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    ((1 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) = 1 at h1
  rw [warpedMetric_apply] at h1
  simp at h1

/-- Non-example: the flat connection `∇_v X = dX(v)` is not the Levi-Civita connection of the
hyperbolic metric: it is torsion free but not compatible with the metric. -/
theorem hyperbolic_conn_ne_flat
    (F : LeviCivitaFrame hyperbolicMetric (Manifold.Orientation.euclidean 3)) :
    F.conn ≠ christoffelConn 0 := by
  intro h
  have h1 := horospherical.conn_eq_conn F
    (horospherical.mdifferentiableAt_vec 0 (0 : EuclideanSpace ℝ (Fin 3)))
  rw [h] at h1
  have h2 := congrArg (fun A ↦ A (horospherical.vec 1 0)) h1
  obtain ⟨-, ⟨h10, -, -⟩, -⟩ := horospherical_conn_vec 0
  simp only [h10] at h2
  have h3 : christoffelConn 0 (horospherical.vec 0) 0 (horospherical.vec 1 0) = 0 := by
    rw [christoffelConn_apply]
    have hc : (fun y ↦ (horospherical.vec 0 y : EuclideanSpace ℝ (Fin 3))) =
        fun _ ↦ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
      funext fun y ↦ one_smul ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
    rw [hc, fderiv_fun_const]
    exact add_zero _
  rw [h3] at h2
  have h4 := horospherical.orthonormal 0 1 1
  rw [← h2] at h4
  simp at h4

/-- At a point where the field is not differentiable the frame formulas are not used: the field
`|y₀| ∂₀` has curl `0` and divergence `0` at the origin by convention. -/
theorem euclidean_curl_div_absField :
    euclidean.curl absField 0 = 0 ∧ euclidean.div absField 0 = 0 :=
  ⟨euclidean.curl_of_not_mdifferentiableAt not_mdifferentiableAt_absField,
    euclidean.div_of_not_mdifferentiableAt not_mdifferentiableAt_absField⟩

end NonExamples

end LeviCivitaFrame

end Riemannian
