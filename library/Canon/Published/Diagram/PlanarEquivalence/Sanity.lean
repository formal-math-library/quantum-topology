/-
Tests for planar equivalence of link diagrams.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneIsotopyRelabel
import Canon.Lemmas.Links.Diagram.CircleReparam
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Published.Diagram.PlanarEquivalence

/-!
# Tests: planar equivalence of link diagrams

Planar equivalences form a groupoid and keep the crossings with their signs.  Plane isotopic
diagrams are those that are related by a smooth planar equivalence.  A half turn is a planar
equivalence from the figure-eight diagram to its reverse, and no planar equivalence leads to its
mirror image.
-/

namespace Published.Diagram

open _root_.Diagram
open _root_.Diagram.PlaneDiagram hiding crossings_eq_image localWrithe_image
open Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {D D' D'' : PlaneDiagram n}
  {h h' : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}

/-- The determinant of a linear map of the plane is the determinant of the images of the two
vectors of the standard basis. -/
theorem det_eq_planeDet (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDet]
  ring

/-! ### Groupoid laws -/

/-- The identity is a planar equivalence from each diagram to itself. -/
theorem isPlanarEquivalence_refl (D : PlaneDiagram n) :
    IsPlanarEquivalence D D (Homeomorph.refl _) := by
  refine ⟨differentiable_id, fun x => ?_, 1, fun _ => id, fun _ t => ⟨rfl, by simp⟩,
    fun _ _ => ⟨rfl, Iff.rfl⟩⟩
  have h1 : fderiv ℝ (Homeomorph.refl (EuclideanSpace ℝ (Fin 2))) x = .id ℝ _ := fderiv_id
  rw [h1, det_eq_planeDet]
  simp [planeDet]

/-- Planar equivalences can be composed. -/
theorem isPlanarEquivalence_trans (H : IsPlanarEquivalence D D' h)
    (H' : IsPlanarEquivalence D' D'' h') : IsPlanarEquivalence D D'' (h.trans h') := by
  obtain ⟨hd, hpos, σ, φ, hφ, hD⟩ := H
  obtain ⟨hd', hpos', σ', φ', hφ', hD'⟩ := H'
  refine ⟨hd'.comp hd, fun x => ?_, σ'.trans σ, fun i => φ (σ' i) ∘ φ' i, fun i t => ⟨?_, ?_⟩,
    fun i t => ⟨?_, (hD _ _).2.trans (hD' i t).2⟩⟩
  · have h1 : fderiv ℝ (h.trans h') x = (fderiv ℝ h' (h x)).comp (fderiv ℝ h x) :=
      fderiv_comp x (hd' _) (hd x)
    have h2 : (fderiv ℝ (h.trans h') x).det = (fderiv ℝ h' (h x)).det * (fderiv ℝ h x).det := by
      rw [h1]
      exact LinearMap.det_comp _ _
    rw [h2]
    exact mul_pos (hpos' _) (hpos _)
  · exact (congrArg (φ (σ' i)) (hφ' i t).1).trans (hφ (σ' i) _).1
  · rw [((hasDerivAt_of_deriv_pos (fun t => (hφ (σ' i) t).2) _).comp t
      (hasDerivAt_of_deriv_pos (fun t => (hφ' i t).2) t)).deriv]
    exact mul_pos (hφ _ _).2 (hφ' _ _).2
  · rw [← (hD' i t).1, ← (hD (σ' i) (φ' i t)).1]
    rfl

/-- The inverse of a planar equivalence is a planar equivalence. -/
theorem isPlanarEquivalence_symm (H : IsPlanarEquivalence D D' h) :
    IsPlanarEquivalence D' D h.symm := by
  obtain ⟨hd, hpos, σ, φ, hφ, hD⟩ := H
  have hder (y : EuclideanSpace ℝ (Fin 2)) : ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] _,
      HasFDerivAt h.symm A y ∧ A.det * (fderiv ℝ h (h.symm y)).det = 1 := by
    let e := (fderiv ℝ h (h.symm y)).toContinuousLinearEquivOfDetNeZero (hpos _).ne'
    have he : HasFDerivAt h (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) (h.symm y) :=
      (hd _).hasFDerivAt
    refine ⟨e.symm, he.of_local_left_inverse h.symm.continuous.continuousAt
      (Filter.Eventually.of_forall h.apply_symm_apply), ?_⟩
    have h1 : (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp (fderiv ℝ h (h.symm y)) =
        .id ℝ _ := ContinuousLinearMap.ext e.symm_apply_apply
    have h2 : ((e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (fderiv ℝ h (h.symm y))).det = _ := LinearMap.det_comp _ _
    rw [h1] at h2
    exact h2.symm.trans LinearMap.det_id
  choose ψ hψ hψ' using fun i => exists_inverse (fun t => (hφ i t).1) fun t => (hφ i t).2
  refine ⟨fun y => (hder y).choose_spec.1.differentiableAt, fun y => ?_, σ.symm,
    fun i => ψ (σ.symm i), fun i => hψ' _, fun i t => ?_⟩
  · obtain ⟨A, hA, hdet⟩ := hder y
    rw [hA.fderiv]
    exact (pos_iff_pos_of_mul_pos (hdet ▸ one_pos)).mpr (hpos _)
  · have h1 := hD (σ.symm i) (ψ (σ.symm i) t)
    rw [hψ, σ.apply_symm_apply] at h1
    exact ⟨by rw [← h1.1, h.symm_apply_apply], h1.2.symm⟩

/-! ### What planar equivalences keep -/

/-- The family `D'` read through a planar equivalence, with the numbering of the curves of `D`
changed accordingly. -/
theorem exists_reindex (H : IsPlanarEquivalence D D' h) :
    ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ),
      (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t) ∧
      (∀ i t, D' i t = h (D.reindex σ i (φ i t))) ∧
      ∀ i t, D'.IsOver i t ↔ (D.reindex σ).IsOver i (φ i t) := by
  obtain ⟨-, -, σ, φ, hφ, hD⟩ := H
  exact ⟨σ, φ, hφ, fun i t => (hD i t).1.symm, fun i t => (hD i t).2.symm⟩

/-- A planar equivalence carries the crossings onto the crossings. -/
theorem crossings_eq_image_of_isPlanarEquivalence (H : IsPlanarEquivalence D D' h) :
    D'.crossings = h '' D.crossings := by
  obtain ⟨σ, φ, hφ, hD, -⟩ := exists_reindex H
  rw [crossings_eq_image hφ h.injective hD, crossings_reindex]

/-- A planar equivalence keeps the signs of the crossings. -/
theorem localWrithe_of_isPlanarEquivalence (H : IsPlanarEquivalence D D' h)
    (p : EuclideanSpace ℝ (Fin 2)) : D'.localWrithe (h p) = D.localWrithe p := by
  obtain ⟨σ, φ, hφ, hD, ho⟩ := exists_reindex H
  rw [localWrithe_image hφ h.injective H.1 (fun x => det_eq_planeDet _ ▸ H.2.1 x) hD ho,
    localWrithe_reindex]

/-- A planar equivalence keeps the writhe. -/
theorem writhe_of_isPlanarEquivalence (H : IsPlanarEquivalence D D' h) : D'.writhe = D.writhe := by
  rw [writhe, writhe, crossings_eq_image_of_isPlanarEquivalence H,
    finsum_mem_image h.injective.injOn]
  exact finsum_mem_congr rfl fun p _ => localWrithe_of_isPlanarEquivalence H p

/-! ### Plane isotopy -/

/-- An orientation preserving diffeomorphism of the plane moves a bounded family of points as the
end of an ambient isotopy. -/
theorem smoothAmbientIsotopic_comp {X : Type*} {f : X → EuclideanSpace ℝ (Fin 2)}
    (hf : Bornology.IsBounded (range f))
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2)) (hg : 0 < (fderiv ℝ g 0).det) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (g ∘ f) := by
  obtain ⟨R, hR, hfR⟩ := hf.subset_closedBall_lt 0 0
  have hR0 : R ≠ 0 := hR.ne'
  -- the map `g` in the scale in which the points lie in the unit disc
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => R⁻¹ • g (R • x)
  have hder (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ ψ x = fderiv ℝ g (R • x) := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => R • x)
        (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := (hasFDerivAt_id x).const_smul R
    have h2 := (((g.contDiff.differentiable (by simp)) (R • x)).hasFDerivAt.comp x h1).const_smul R⁻¹
    refine h2.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [smul_smul, hR0]
  have hψ : ContDiff ℝ ∞ ψ := (g.contDiff.comp (contDiff_id.const_smul R)).const_smul R⁻¹
  have hinj : Function.Injective ψ :=
    (smul_right_injective _ (inv_ne_zero hR0)).comp
      (g.injective.comp (smul_right_injective _ hR0))
  have hbij (x : EuclideanSpace ℝ (Fin 2)) : Function.Bijective (fderiv ℝ ψ x) := by
    rw [hder]
    have h1 := injective_fderiv_diffeomorph g (R • x)
    exact ⟨h1, LinearMap.surjective_of_injective (f := (fderiv ℝ g (R • x)).toLinearMap) h1⟩
  obtain ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', hinv⟩, -⟩, hag⟩ :=
    Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _) hψ.contDiffOn
      hinj.injOn (fun x _ => hbij x) (by rwa [hder, smul_zero])
  have hscale {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
      ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => R • F p.1 (R⁻¹ • p.2) :=
    (hF.comp (contDiff_fst.prodMk (contDiff_snd.const_smul R⁻¹))).const_smul R
  refine ⟨inferInstance, inferInstance, fun t =>
    { toFun := fun x => R • Θ t (R⁻¹ • x)
      invFun := fun x => R • Θ' t (R⁻¹ • x)
      left_inv := fun x => by simp [smul_smul, hR0, (hinv t _).1]
      right_inv := fun x => by simp [smul_smul, hR0, (hinv t _).2]
      contMDiff_toFun := ((hscale hΘ).comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := ((hscale hΘ').comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    contMDiff_line_prod_of_contDiff (hscale hΘ), Diffeomorph.ext fun x => ?_, funext fun x => ?_⟩
  · change R • Θ 0 (R⁻¹ • x) = x
    rw [hΘ0, smul_inv_smul₀ hR0]
  · change R • Θ 1 (R⁻¹ • f x) = g (f x)
    have h1 : R⁻¹ • f x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      have h2 := mem_closedBall_zero_iff.mp (hfR (mem_range_self x))
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      exact inv_mul_le_one_of_le₀ h2 hR.le
    rw [hag.self_of_nhdsSet _ h1]
    simp [ψ, smul_smul, hR0]

/-- The curves of a diagram lie in a disc. -/
theorem isBounded_range (D : PlaneDiagram n) (φ : Fin n → ℝ → ℝ) :
    Bornology.IsBounded (range fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) := by
  have h1 (i : Fin n) : Bornology.IsBounded (range (D i)) :=
    ((D.periodic i).compact_of_continuous Real.two_pi_pos.ne' (D.contDiff i).continuous).isBounded
  refine (Bornology.isBounded_iUnion.mpr h1).subset ?_
  rintro _ ⟨x, rfl⟩
  exact mem_iUnion.mpr ⟨x.1, mem_range_self _⟩

/-- Two diagrams are plane isotopic exactly when some diffeomorphism of the plane is a planar
equivalence from one to the other. -/
theorem planeIsotopic_iff_exists_isPlanarEquivalence :
    D.PlaneIsotopic D' ↔ ∃ g : EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsPlanarEquivalence D D' g.toHomeomorph := by
  constructor
  · rintro ⟨σ, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, ho⟩
    exact ⟨ψ 1, (ψ 1).contDiff.differentiable (by simp), fun x =>
      det_eq_planeDet _ ▸ planeDet_fderiv_isotopy_pos ψ hψ hψ0 1 x, σ, φ, fun i t =>
      ⟨(hφ i).2.1 t, (hφ i).2.2 t⟩, fun i t => ⟨congrFun hψ1 (i, t), (ho i t).symm⟩⟩
  · rintro ⟨g, -, hpos, σ, φ, hφ, hD⟩
    have hsmooth (i : Fin n) : ContDiff ℝ ∞ (φ i) :=
      contDiff_of_comp_eq (D.contDiff (σ i)) (D.deriv_ne_zero (σ i))
        (g.symm.contDiff.comp (D'.contDiff i)) (continuous_iff_continuousAt.2 fun t =>
          (hasDerivAt_of_deriv_pos (fun t => (hφ i t).2) t).continuousAt)
        fun t => (g.symm_apply_eq.2 (hD i t).1.symm).symm
    refine ⟨σ, φ, fun i => ⟨hsmooth i, fun t => (hφ i t).1, fun t => (hφ i t).2⟩, ?_,
      fun i t => (hD i t).2.symm⟩
    have h1 := smoothAmbientIsotopic_comp (isBounded_range (D.reindex σ) φ) g (hpos 0)
    have h2 : (g ∘ fun x : Fin n × ℝ => D.reindex σ x.1 (φ x.1 x.2)) = fun x => D' x.1 x.2 :=
      funext fun x => (hD x.1 x.2).1
    rwa [h2] at h1

/-! ### Examples -/

/-- The half turn about the crossing is a planar equivalence from the figure-eight diagram to its
reverse. -/
theorem isPlanarEquivalence_kinkPlane_reverse :
    IsPlanarEquivalence Example.kinkPlane Example.kinkPlane.reverse
      (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) := by
  have hder (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) (-.id ℝ _) x := (hasFDerivAt_id x).neg
  refine ⟨fun x => (hder x).differentiableAt, fun x => ?_, 1, fun _ => id,
    fun _ t => ⟨rfl, by simp⟩, fun i t => ⟨?_, ?_⟩⟩
  · rw [(hder x).fderiv, det_eq_planeDet]
    simp [planeDet]
  · change -kinkCurve t = kinkCurve (-t)
    ext k
    fin_cases k <;> simp [kinkCurve]
  · change Real.cos t = 1 ↔ Real.cos (-t) = 1
    rw [Real.cos_neg]

/-- No planar equivalence leads from the figure-eight diagram to the round circle. -/
theorem not_isPlanarEquivalence_kinkPlane_roundPlane :
    ¬ IsPlanarEquivalence Example.kinkPlane Example.roundPlane h := fun H => by
  have h1 := crossings_eq_image_of_isPlanarEquivalence H
  rw [Example.kinkPlane_crossings, Example.roundPlane_crossings, image_singleton] at h1
  exact (singleton_ne_empty _) h1.symm

/-- No planar equivalence leads from the figure-eight diagram to its mirror image, which has the
same curve: the overcrossings have to correspond. -/
theorem not_isPlanarEquivalence_kinkPlane_mirror :
    ¬ IsPlanarEquivalence Example.kinkPlane Example.kinkPlane.mirror h := fun H => by
  have h1 := writhe_of_isPlanarEquivalence H
  rw [writhe_mirror, Example.kinkPlane_writhe] at h1
  norm_num at h1

/-- No planar equivalence leads from the circle that runs counterclockwise to the circle that runs
clockwise. -/
theorem not_isPlanarEquivalence_roundPlane_reverse :
    ¬ IsPlanarEquivalence Example.roundPlane Example.roundPlane.reverse h := by
  rintro ⟨hd, hpos, σ, φ, hφ, hD⟩
  exact not_apply_roundCurve_eq_roundCurve_neg h hd (fun x => det_eq_planeDet _ ▸ hpos x)
    (fun t => (hφ 0 t).1) (fun t => (hφ 0 t).2) fun t => (hD 0 t).1

end Published.Diagram
