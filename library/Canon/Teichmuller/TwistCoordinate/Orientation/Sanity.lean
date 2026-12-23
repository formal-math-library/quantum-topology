/-
Tests for the orientation of a surface by charts.
-/
import Canon.Teichmuller.TwistCoordinate.Orientation
import Canon.Lemmas.FurtherTheory.PositiveCharts
import Canon.Lemmas.FurtherTheory.TorusChart
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.PlanarLocalDegree
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Tests for the orientation of an ideal triangulation

The plane is oriented by its identity, and not by the identity and the conjugation together; a chart
with a fold may be added to the identity. The holomorphic charts of a Riemann surface orient it, and
charts with differentiable changes of coordinates do so if the Jacobian determinants are positive.
On the once-punctured torus the two angles are positive coordinates of the triangulation in two
triangles; exchanged or mirrored they are not. On every punctured surface the positive charts are an
oriented atlas, and a maximal one; the coverings by the upper half-plane that preserve the order of
the faces are those that preserve this orientation.
-/

noncomputable section

open UpperHalfPlane Topology Filter Set Surface
open scoped Manifold

namespace FurtherTheory.OrientationSanity

/-! ### Oriented atlases -/

/-- **The plane** is oriented by its identity. -/
theorem isOrientedAtlas_refl : IsOrientedAtlas {OpenPartialHomeomorph.refl ℂ} := by
  refine ⟨fun x => ⟨_, rfl, trivial⟩, ?_⟩
  rintro _ rfl _ rfl x -
  exact isOrientationPreservingAt_id _

/-- No charts orient no surface. -/
theorem not_isOrientedAtlas_empty : ¬ IsOrientedAtlas (∅ : Set (OpenPartialHomeomorph ℂ ℂ)) :=
  fun h => by
    obtain ⟨e, he, -⟩ := h.1 0
    exact he

/-- The plane is not oriented by its identity together with the conjugation. -/
theorem not_isOrientedAtlas_conj : ¬ IsOrientedAtlas {OpenPartialHomeomorph.refl ℂ,
    Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph} := fun h =>
  Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id (0 : ℂ))
    (h.2 _ (Or.inl rfl) _ (Or.inr rfl) 0 ⟨trivial, trivial⟩)

/-- **Riemann surfaces** are oriented by their holomorphic charts. -/
theorem isOrientedAtlas_atlas {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] : IsOrientedAtlas (atlas ℂ S) := by
  refine ⟨fun x => ⟨_, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩, fun e he e' he' x hx => ?_⟩
  have hd : ∀ {f g : OpenPartialHomeomorph S ℂ}, f ∈ atlas ℂ S → g ∈ atlas ℂ S →
      x ∈ f.source → x ∈ g.source → ContDiffAt ℂ 1 (g ∘ f.symm) (f x) := fun {f g} hf hg h h' => by
    have h1 : ContDiffOn ℂ 1 _ _ := ((contDiffGroupoid 1 𝓘(ℂ)).compatible hf hg).1
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ] at h1
    exact h1.contDiffAt ((f.symm ≫ₕ g).open_source.mem_nhds (by simp [h, h']))
  have h1 := ((hd he he' hx.1 hx.2).differentiableAt one_ne_zero).hasDerivAt
  have h2 := ((hd he' he hx.2 hx.1).differentiableAt one_ne_zero).hasDerivAt
  refine Complex.isOrientationPreservingAt_of_hasDerivAt h1 (fun h0 => ?_)
    (((hd he he' hx.1 hx.2).eventually (by simp)).mono fun y hy => hy.continuousAt)
  have h3 : e' x = (e' ∘ e.symm) (e x) := by simp [hx.1]
  rw [h3] at h2
  have h4 : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    have := (e.symm ≫ₕ e').open_source.mem_nhds (x := e x) (by simp [hx.1, hx.2])
    filter_upwards [this] with y hy
    simp at hy
    simp [hy.1, hy.2]
  have h5 := (h2.comp _ h1).unique ((hasDerivAt_id _).congr_of_eventuallyEq h4)
  rw [h0, mul_zero] at h5
  exact zero_ne_one h5

/-- **The differentiable case**: charts whose changes of coordinates are differentiable orient the
surface exactly if they cover it and all their Jacobian determinants are positive. -/
theorem isOrientedAtlas_iff_det_pos {S : Type*} [TopologicalSpace S]
    {o : Set (OpenPartialHomeomorph S ℂ)} (hd : ∀ e ∈ o, ∀ e' ∈ o, ∀ x ∈ e.source ∩ e'.source,
      DifferentiableAt ℝ (e' ∘ e.symm) (e x)) :
    IsOrientedAtlas o ↔ (∀ x, ∃ e ∈ o, x ∈ e.source) ∧ ∀ e ∈ o, ∀ e' ∈ o,
      ∀ x ∈ e.source ∩ e'.source, 0 < (fderiv ℝ (e' ∘ e.symm) (e x)).det := by
  refine and_congr_right fun _ => forall₂_congr fun e he => forall₂_congr fun e' he' =>
    forall₂_congr fun x hx => ?_
  have hU : (e.symm ≫ₕ e').source ∈ 𝓝 (e x) :=
    (e.symm ≫ₕ e').open_source.mem_nhds (by simp [hx.1, hx.2])
  have h1 := (hd e he e' he' x hx).hasFDerivAt
  have h2 := (hd e' he' e he x hx.symm).hasFDerivAt
  rw [show e' x = (e' ∘ e.symm) (e x) by simp [hx.1]] at h2
  have h3 : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [hU] with y hy
    simp at hy
    simp [hy.1, hy.2]
  have h4 := (h2.comp _ h1).unique ((hasFDerivAt_id _).congr_of_eventuallyEq h3)
  have h5 : (fderiv ℝ (e' ∘ e.symm) (e x)).det ≠ 0 := right_ne_zero_of_mul_eq_one <|
    (LinearMap.det_comp _ _).symm.trans <|
      (congrArg ContinuousLinearMap.det h4).trans LinearMap.det_id
  refine ⟨fun h => (lt_or_gt_of_ne h5).resolve_left fun h0 =>
    not_isOrientationPreservingAt_of_hasFDerivAt h1 h0 h,
    isOrientationPreservingAt_of_hasFDerivAt h1 ?_⟩
  filter_upwards [hU] with y hy using (e.symm ≫ₕ e').continuousAt hy

/-- **No derivatives**: charts that differ by a homeomorphism with a fold orient the plane. -/
theorem exists_isOrientedAtlas_not_differentiableAt :
    ∃ φ : ℂ ≃ₜ ℂ, ¬ DifferentiableAt ℝ φ 0 ∧
      IsOrientedAtlas {OpenPartialHomeomorph.refl ℂ, φ.toOpenPartialHomeomorph} := by
  let φ : ℂ ≃ₜ ℂ :=
    { toFun z := z + |z.re| * Complex.I
      invFun z := z - |z.re| * Complex.I
      left_inv z := by simp
      right_inv z := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ : ∀ z, φ z = z + |z.re| * Complex.I := fun z => rfl
  have hψ : ∀ z, φ.symm z = z - |z.re| * Complex.I := fun z => rfl
  have key : ∀ (c : ℝ) (z : ℂ),
      IsOrientationPreservingAt (fun z : ℂ => z + (c * |z.re| : ℝ) * Complex.I) z := fun c z => by
    refine isOrientationPreservingAt_of_segment one_pos (by fun_prop) fun t ht y hy h => hy.2 ?_
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have h3 : y.re = z.re := by linear_combination h1
    rw [h3] at h2
    exact Complex.ext h3 (by linear_combination h2)
  refine ⟨φ, fun h => ?_, fun x => ⟨_, Or.inl rfl, trivial⟩, ?_⟩
  · have h1 : DifferentiableAt ℝ (fun t : ℝ => (φ t).im) 0 := by
      have : DifferentiableAt ℝ (fun t : ℝ => φ t) 0 :=
        DifferentiableAt.comp (g := φ) (f := fun t : ℝ => (t : ℂ)) (0 : ℝ) (by simpa using h)
          Complex.ofRealCLM.differentiableAt
      exact Complex.imCLM.differentiableAt.comp _ this
    refine not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp [hφ]
  · rintro e (rfl | rfl) e' (rfl | rfl) x -
    · exact isOrientationPreservingAt_id _
    · exact (key 1 x).congr (.of_forall fun y => by simp [hφ])
    · exact (key (-1) (φ x)).congr (.of_forall fun y => by simp [hψ, sub_eq_add_neg])
    · refine (isOrientationPreservingAt_id _).congr (.of_forall fun y => ?_)
      simp

/-! ### The positive charts of an ideal triangulation -/

/-- **An example**: the angles are positive coordinates of the once-punctured torus, near every
point. -/
theorem angles_mem_positiveCharts :
    (∀ e : OpenPartialHomeomorph puncturedTorus ℂ,
      (∀ w ∈ e.target, (e.symm w : Circle × Circle) =
        (Circle.exp (2 * Real.pi * w.re), Circle.exp (2 * Real.pi * w.im))) →
      e ∈ positiveCharts IdealTriangulation.puncturedTorus) ∧
    ∀ x : puncturedTorus, ∃ e : OpenPartialHomeomorph puncturedTorus ℂ, x ∈ e.source ∧
      ∀ w ∈ e.target, (e.symm w : Circle × Circle) =
        (Circle.exp (2 * Real.pi * w.re), Circle.exp (2 * Real.pi * w.im)) :=
  ⟨fun _ he f _ hσ w h0 h1 h2 hw => (TorusChart.isOrientationPreservingAt_shear f _ w).congr
    (TorusChart.eventuallyEq_faceMap he hσ h0 h1 h2 hw).symm, TorusChart.exists_chart⟩

variable {S F E : Type*} [TopologicalSpace S]

/-- **A mirrored chart is not positive.** -/
theorem mirrored_notMem_positiveCharts (T : IdealTriangulation S F E)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ positiveCharts T) (hne : e.source.Nonempty) :
    e.trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph ∉ positiveCharts T := fun h => by
  obtain ⟨f, w, h0, h1, h2, hw⟩ := exists_faceMap_mem_of_isOpen T e.open_source hne
  have hσ : ∀ x : idealTriangle, T.faceMap f (complexTriangle (x.1 1 + x.1 2 * Complex.I)) =
      T.faceMap f x := fun x => by rw [complexTriangle_coordinate]
  exact Complex.not_isOrientationPreservingAt_conj
    (he f (fun w => T.faceMap f (complexTriangle w)) hσ w h0 h1 h2 hw)
    (h f (fun w => T.faceMap f (complexTriangle w)) hσ w h0 h1 h2 (by simpa using hw))

/-- **Two orientations**: there are positive charts of the once-punctured torus that are not positive
when they are mirrored. -/
theorem exists_mirrored_notMem_positiveCharts :
    ∃ e ∈ positiveCharts IdealTriangulation.puncturedTorus,
      e.trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph ∉
        positiveCharts IdealTriangulation.puncturedTorus := by
  obtain ⟨e, hx, he⟩ := angles_mem_positiveCharts.2 ⟨(-1, 1), fun h => by
    have := congrArg (fun w : Circle => (w : ℂ)) (congrArg Prod.fst h)
    norm_num at this⟩
  exact ⟨e, angles_mem_positiveCharts.1 e he,
    mirrored_notMem_positiveCharts _ (angles_mem_positiveCharts.1 e he) ⟨_, hx⟩⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **The orientation**: on a punctured surface the positive charts orient the surface, and every
chart that agrees with them in orientation is one of them. -/
theorem isOrientedAtlas_positiveCharts (hS : IsPuncturedSurface ι g n)
    (T : IdealTriangulation S F E) :
    IsOrientedAtlas (positiveCharts T) ∧ ∀ e : OpenPartialHomeomorph S ℂ,
      (∀ e' ∈ positiveCharts T, ∀ x ∈ e'.source ∩ e.source,
        IsOrientationPreservingAt (e ∘ e'.symm) (e' x)) → e ∈ positiveCharts T := by
  have hA := FurtherTheory.isOrientedAtlas_positiveCharts hS T
  refine ⟨hA, fun e h f σ hσ w h0 h1 h2 hw => ?_⟩
  obtain ⟨e', he', hw'⟩ := hA.1 (σ w)
  refine ((h e' he' _ ⟨hw', hw⟩).comp (he' f σ hσ w h0 h1 h2 hw')).congr ?_
  have hσ' : ∀ y : ℂ, 0 < y.re → 0 < y.im → y.re + y.im < 1 →
      σ y = T.faceMap f (complexTriangle y) := fun y h0 h1 h2 => by
    rw [← hσ, coe_complexTriangle h0 h1.le h2]
    simp
  have hc := (T.continuous_faceMap f).continuousAt.comp (continuousAt_complexTriangle h0 h1 h2)
  filter_upwards [isOpen_openTriangle.mem_nhds ⟨h0, h1, h2⟩,
    hc.preimage_mem_nhds (e'.open_source.mem_nhds (by simpa [hσ' w h0 h1 h2] using hw'))]
    with y ⟨h0, h1, h2⟩ hy
  exact congrArg e (e'.left_inv (by rw [hσ' y h0 h1 h2]; exact hy))

/-- **Coverings by the upper half-plane** preserve this orientation exactly if they send the corners
of every face to the circle at infinity in counterclockwise order. -/
theorem preservesFaceOrder_iff (hS : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E)
    {p : ℍ → S} (hp : Teichmuller.IsFiniteAreaUniformization p) :
    Teichmuller.PreservesFaceOrder T p ↔ ∀ e ∈ positiveCharts T, ∀ z : ℍ, p z ∈ e.source →
      IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z :=
  FurtherTheory.preservesFaceOrder_iff hS T hp

end FurtherTheory.OrientationSanity

end
