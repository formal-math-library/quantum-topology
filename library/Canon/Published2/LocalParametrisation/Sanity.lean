/-
Tests for positive local parametrisations.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Published2.LocalParametrisation
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Tests for `Published2.LocalParametrisation`

* Examples: the identity of `ℝⁿ`, and polar coordinates on the slit plane.
* Properties: a positive parametrisation is a local diffeomorphism with open image; in `ℝⁿ` the
  condition on the derivative is that the Jacobian determinant is positive.
* Non-examples: polar coordinates with every angle allowed, the exchange of the two coordinates of
  the plane, and the cube function on the line.
-/

namespace Published2.LocalParametrisationSanity

open LocalParametrisation
open scoped Manifold ContDiff
open Set

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {U V : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → M}

/-- A positive parametrisation can be restricted to a smaller open set. -/
theorem isPositive_mono (h : IsPositive o U φ) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsPositive o V φ :=
  ⟨hV, h.contMDiffOn.mono hVU, h.injOn.mono hVU, fun x hx => h.preservesAt x (hVU hx)⟩

/-- A positive parametrisation is a local diffeomorphism at every point of its domain. -/
theorem isLocalDiffeomorphAt (h : IsPositive o U φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) : IsLocalDiffeomorphAt (𝓡 n) I ∞ φ x := by
  obtain ⟨A, hA, -⟩ := h.preservesAt x hx
  have hn : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hE : FiniteDimensional ℝ E := (A.finiteDimensional : FiniteDimensional ℝ (TangentSpace I (φ x)))
  have hc : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)
  · have h1 : ⇑(mfderiv (𝓡 n) I φ x) = A := funext fun v => (hA v).symm
    rw [h1]
    exact A.bijective

/-- A positive parametrisation has an open image. -/
theorem isOpen_image (h : IsPositive o U φ) : IsOpen (φ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt h hx
  have h1 : Φ '' (U ∩ Φ.source) ∈ nhds (Φ x) :=
    Φ.toOpenPartialHomeomorph.image_mem_nhds hxΦ
      (Filter.inter_mem (h.isOpen.mem_nhds hx) (Φ.open_source.mem_nhds hxΦ))
  rw [hΦ hxΦ]
  refine Filter.mem_of_superset h1 ?_
  rintro - ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, hΦ hy.2⟩

/-- A parametrisation is not positive for both orientations, unless its domain is empty. -/
theorem eq_empty (h : IsPositive o U φ) (h' : IsPositive (-o) U φ) : U = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨A, hA, hA'⟩ := h.preservesAt x hx
  obtain ⟨B, hB, hB'⟩ := h'.preservesAt x hx
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

end General

/-! ### Euclidean space -/

/-- In Euclidean space the condition on the derivative is a positive Jacobian determinant. -/
theorem isPositive_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPositive (Manifold.Orientation.euclidean n) U φ ↔
      IsOpen U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
        ∀ x ∈ U, 0 < LinearMap.det (fderiv ℝ φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  have h1 : ∀ x, (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n)
      φ x ↔ 0 < LinearMap.det (fderiv ℝ φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := fun x => by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      ← Manifold.Orientation.basisFun_det_apply_single]
    rfl
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨ha, contMDiffOn_iff_contDiffOn.1 hb, hc, fun x hx => (h1 x).1 (hd x hx)⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨ha, contMDiffOn_iff_contDiffOn.2 hb, hc, fun x hx => (h1 x).2 (hd x hx)⟩

/-- The identity of an open set is a positive parametrisation. -/
theorem isPositive_id {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsPositive (Manifold.Orientation.euclidean n) U id :=
  isPositive_iff.2 ⟨hU, contDiff_id.contDiffOn, injOn_id U, fun x _ => by
    rw [fderiv_id]
    simp⟩

/-- A coordinate of the plane. -/
private noncomputable def coord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- The derivative of a coordinate of the plane. -/
private theorem hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i) (coord i) x :=
  (coord i).hasFDerivAt

/-- A parametrisation has an open domain. -/
theorem not_isPositive_point : ¬ IsPositive (Manifold.Orientation.euclidean 2) {0} id :=
  fun h => not_isOpen_singleton _ h.isOpen

/-- The Jacobian determinant of a map of the plane given by its two coordinates. -/
private theorem det_fderiv_plane {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    LinearMap.det (fderiv ℝ (fun y => !₂[f y, g y]) x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      f' (EuclideanSpace.single 0 1) * g' (EuclideanSpace.single 1 1) -
        f' (EuclideanSpace.single 1 1) * g' (EuclideanSpace.single 0 1) := by
  have h : DifferentiableAt ℝ (fun y => !₂[f y, g y]) x := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact hf.differentiableAt
    · exact hg.differentiableAt
  have h0 : ∀ v, (fderiv ℝ (fun y => !₂[f y, g y]) x v) 0 = f' v := fun v => by
    have h1 := ((coord 0).hasFDerivAt.comp x
      h.hasFDerivAt)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique hf)
  have h2 : ∀ v, (fderiv ℝ (fun y => !₂[f y, g y]) x v) 1 = g' v := fun v => by
    have h1 := ((coord 1).hasFDerivAt.comp x
      h.hasFDerivAt)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique hg)
  rw [← Manifold.Orientation.basisFun_det_apply_single, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, h0, h2]

/-- Polar coordinates are a positive parametrisation of the slit plane. -/
theorem isPositive_polar : IsPositive (Manifold.Orientation.euclidean 2)
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 ∈ Ioo (-Real.pi) Real.pi}
    fun x => !₂[x 0 * Real.cos (x 1), x 0 * Real.sin (x 1)] := by
  have hc : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (coord i).continuous
  refine isPositive_iff.2 ⟨?_, ContDiff.contDiffOn ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (hc 0)).inter (isOpen_Ioo.preimage (hc 1))
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (coord 0).contDiff.mul (Real.contDiff_cos.comp (coord 1).contDiff)
    · exact (coord 0).contDiff.mul (Real.contDiff_sin.comp (coord 1).contDiff)
  · intro x hx y hy hxy
    have h1 : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1) := by
      refine polarCoord.symm.injOn (show (x 0, x 1) ∈ polarCoord.target from ⟨hx.1, hx.2⟩)
        (show (y 0, y 1) ∈ polarCoord.target from ⟨hy.1, hy.2⟩) (Prod.ext ?_ ?_)
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    ext i
    fin_cases i
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
  · intro x hx
    have h1 := det_fderiv_plane (f := fun y => y 0 * Real.cos (y 1))
      (g := fun y => y 0 * Real.sin (y 1))
      ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x).cos)
      ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x).sin)
    rw [h1]
    have h2 : (0 : ℝ) < x 0 := hx.1
    have h3 : Real.cos (x 1) * (x 0 * Real.cos (x 1)) + x 0 * Real.sin (x 1) * Real.sin (x 1) =
        x 0 := by
      linear_combination x 0 * Real.sin_sq_add_cos_sq (x 1)
    simpa [coord, h3] using h2

/-- Polar coordinates with every angle allowed are not injective, so not a parametrisation. -/
theorem not_isPositive_polar : ¬ IsPositive (Manifold.Orientation.euclidean 2)
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
    fun x => !₂[x 0 * Real.cos (x 1), x 0 * Real.sin (x 1)] := by
  intro h
  have h1 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 2 * Real.pi] :=
    h.injOn (by simp) (by simp) (by simp)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp [Real.pi_ne_zero] at h2

/-- The exchange of the two coordinates of the plane is not positive. -/
theorem not_isPositive_swap : ¬ IsPositive (Manifold.Orientation.euclidean 2) univ
    fun x : EuclideanSpace ℝ (Fin 2) => !₂[x 1, x 0] := by
  intro h
  have h1 := (isPositive_iff.1 h).2.2.2 0 (mem_univ _)
  have h2 := h1.trans_eq (det_fderiv_plane (f := fun y => y 1) (g := fun y => y 0)
    (hasFDerivAt_coord 1 0) (hasFDerivAt_coord 0 0))
  norm_num [coord] at h2

/-- The map sending `(s, t)` to `(s³, t)` is smooth and injective, but its derivative at the origin
is not an isomorphism. -/
theorem not_isPositive_cube : ¬ IsPositive (Manifold.Orientation.euclidean 2) univ
    fun x : EuclideanSpace ℝ (Fin 2) => !₂[x 0 ^ 3, x 1] := by
  intro h
  have h1 := (isPositive_iff.1 h).2.2.2 0 (mem_univ _)
  have h2 := h1.trans_eq (det_fderiv_plane (f := fun y => y 0 ^ 3) (g := fun y => y 1)
    ((hasFDerivAt_coord 0 0).pow 3) (hasFDerivAt_coord 1 0))
  norm_num [coord] at h2

end Published2.LocalParametrisationSanity
