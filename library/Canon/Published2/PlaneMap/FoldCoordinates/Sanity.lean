import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Canon.Lemmas.Manifold.Morse
import Canon.Published2.PlaneMap.FoldCoordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests of fold coordinates

Examples are the standard fold of the plane over the graph of a function, and the round sphere,
which its projection to a plane folds along the equator.

In fold coordinates the critical points of the map are the points with `x₀ = 0`, and their images
form the graph of the profile. The point itself is a fold point. The sign of the fold and the germ
of the profile do not depend on the coordinates. A change of coordinates in the plane turns the map
into `(x₀², x₁)`.

A cusp has no fold coordinates, and neither has a critical point of the second function of the map.
-/

namespace Published2.PlaneMap.FoldCoordinatesSanity

open Set Filter Metric
open scoped Manifold ContDiff Topology

/-! ### The standard fold -/

/-- The map `(x₀, x₁) ↦ (σ x₀² + γ(x₁), x₁)` of the plane. -/
def fold (σ : ℤˣ) (γ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((σ : ℤ) : ℝ) * p.1 ^ 2 + γ p.2, p.2)

/-- Example. The standard coordinates of the plane are fold coordinates of the map `fold σ γ` at
every point of the line `x₀ = 0`. -/
theorem isFoldCoordinates_fold (σ : ℤˣ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) (fold σ γ) (0, t) σ γ (OpenPartialHomeomorph.refl _) where
  isLocalDiffeomorphOn :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _
  mem_source := mem_univ _
  fst_eq_zero := rfl
  contDiffOn := hγ.contDiffOn
  eq_normalForm _ _ := rfl

variable {σ σ' : ℤˣ} {γ γ' : ℝ → ℝ}

private theorem contDiffAt_fold {p : ℝ × ℝ} (hγ : ContDiffAt ℝ ∞ γ p.2) :
    ContDiffAt ℝ ∞ (fold σ γ) p :=
  ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).add (hγ.comp p contDiffAt_snd)).prodMk
    contDiffAt_snd

private theorem hasFDerivAt_fold {p : ℝ × ℝ} (hγ : DifferentiableAt ℝ γ p.2) :
    HasFDerivAt (fold σ γ) (((2 * ((σ : ℤ) : ℝ) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv γ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  refine HasFDerivAt.prodMk (HasFDerivAt.add ?_ ?_) hasFDerivAt_snd
  · have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).const_mul ((σ : ℤ) : ℝ)
    exact h.congr_fderiv (by ext <;> simp; ring)
  · exact hγ.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd

private theorem cast_sign_ne_zero (σ : ℤˣ) : ((σ : ℤ) : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr σ.ne_zero

private theorem surjective_fderiv_fold {p : ℝ × ℝ} (hγ : DifferentiableAt ℝ γ p.2) :
    Function.Surjective (fderiv ℝ (fold σ γ) p) ↔ p.1 ≠ 0 := by
  rw [(hasFDerivAt_fold hγ).fderiv]
  constructor
  · rintro h hp
    obtain ⟨w, hw⟩ := h (1, 0)
    have h₂ : w.2 = 0 := congrArg Prod.snd hw
    simpa [hp, h₂] using congrArg Prod.fst hw
  · rintro hp ⟨a, b⟩
    have hσ := cast_sign_ne_zero σ
    refine ⟨((a - deriv γ p.2 * b) / (2 * ((σ : ℤ) : ℝ) * p.1), b), Prod.ext ?_ rfl⟩
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp
    ring

/-! ### The fold line -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ × ℝ} {x z : M} {φ φ' : OpenPartialHomeomorph M (ℝ × ℝ)}

private theorem contDiffAt_profile (h : IsFoldCoordinates I f x σ γ φ) (hz : z ∈ φ.source) :
    ContDiffAt ℝ ∞ γ (φ z).2 :=
  h.contDiffOn.contDiffAt ((isOpenMap_snd _ φ.open_target).mem_nhds
    (mem_image_of_mem _ (φ.map_source hz)))

private theorem eventuallyEq_fold (h : IsFoldCoordinates I f x σ γ φ) (hz : z ∈ φ.source) :
    f =ᶠ[𝓝 z] fold σ γ ∘ φ := by
  filter_upwards [φ.open_source.mem_nhds hz] with w hw using h.eq_normalForm w hw

private theorem mfderiv_eq (h : IsFoldCoordinates I f x σ γ φ) (hz : z ∈ φ.source) :
    mfderiv I 𝓘(ℝ, ℝ × ℝ) f z =
      (fderiv ℝ (fold σ γ) (φ z)).comp (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ z) := by
  rw [(eventuallyEq_fold h hz).mfderiv_eq, ← mfderiv_eq_fderiv]
  exact mfderiv_comp z (hasFDerivAt_fold ((contDiffAt_profile h hz).differentiableAt
    (by simp))).differentiableAt.mdifferentiableAt
      ((h.isLocalDiffeomorphOn ⟨z, hz⟩).mdifferentiableAt (by simp))

/-- Property. A map with fold coordinates is smooth where they are defined. -/
theorem contMDiffOn (h : IsFoldCoordinates I f x σ γ φ) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ f φ.source := fun z hz =>
  (((contDiffAt_fold (contDiffAt_profile h hz)).contMDiffAt.comp z
    (h.isLocalDiffeomorphOn ⟨z, hz⟩).contMDiffAt).congr_of_eventuallyEq
      (eventuallyEq_fold h hz)).contMDiffWithinAt

/-- Property. The critical points of the map are the points of the line `x₀ = 0`. -/
theorem mem_criticalSet_iff (h : IsFoldCoordinates I f x σ γ φ) (hz : z ∈ φ.source) :
    z ∈ Manifold.criticalSet I 𝓘(ℝ, ℝ × ℝ) f ↔ (φ z).1 = 0 := by
  have hφ : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × ℝ) ∞ φ z := h.isLocalDiffeomorphOn ⟨z, hz⟩
  have hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ z) :=
    (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective
  rw [← not_iff_not, ← ne_eq, ← surjective_fderiv_fold (σ := σ)
    ((contDiffAt_profile h hz).differentiableAt (by simp))]
  simp only [Manifold.criticalSet, mem_ofPred_eq, not_not, mfderiv_eq h hz]
  exact hsurj.of_comp_iff (fderiv ℝ (fold σ γ) (φ z))

/-- Property. The point at which the coordinates are centred is critical. -/
theorem mem_criticalSet (h : IsFoldCoordinates I f x σ γ φ) :
    x ∈ Manifold.criticalSet I 𝓘(ℝ, ℝ × ℝ) f :=
  (mem_criticalSet_iff h h.mem_source).mpr h.fst_eq_zero

/-- Property. The critical values form the graph of the profile. -/
theorem image_criticalSet (h : IsFoldCoordinates I f x σ γ φ) :
    f '' (Manifold.criticalSet I 𝓘(ℝ, ℝ × ℝ) f ∩ φ.source) =
      {p | (0, p.2) ∈ φ.target ∧ p.1 = γ p.2} := by
  ext p
  constructor
  · rintro ⟨z, ⟨hz, hzφ⟩, rfl⟩
    have hz₀ := (mem_criticalSet_iff h hzφ).mp hz
    have hφz : φ z = (0, (φ z).2) := Prod.ext hz₀ rfl
    simp only [mem_ofPred_eq, h.eq_normalForm z hzφ, hz₀]
    exact ⟨hφz ▸ φ.map_source hzφ, by simp⟩
  · rintro ⟨hp, hpγ⟩
    refine ⟨φ.symm (0, p.2), ⟨(mem_criticalSet_iff h (φ.map_target hp)).mpr ?_,
      φ.map_target hp⟩, ?_⟩
    · rw [φ.right_inv hp]
    · rw [h.eq_normalForm _ (φ.map_target hp), φ.right_inv hp]
      exact Prod.ext (by simp [hpγ]) rfl

/-- Property. The second function of the map is injective on the critical points. -/
theorem injOn_criticalSet (h : IsFoldCoordinates I f x σ γ φ) :
    InjOn (fun z => (f z).2) (Manifold.criticalSet I 𝓘(ℝ, ℝ × ℝ) f ∩ φ.source) := by
  rintro z ⟨hz, hzφ⟩ w ⟨hw, hwφ⟩ (hzw : (f z).2 = (f w).2)
  rw [h.eq_normalForm z hzφ, h.eq_normalForm w hwφ] at hzw
  exact φ.injOn hzφ hwφ (Prod.ext
    (((mem_criticalSet_iff h hzφ).mp hz).trans ((mem_criticalSet_iff h hwφ).mp hw).symm) hzw)

/-! ### Independence of the coordinates -/

private theorem eventually_mem_target (h : IsFoldCoordinates I f x σ γ φ) {s : Set M}
    (hs : s ∈ 𝓝 x) : ∀ᶠ p in 𝓝 ((0 : ℝ), (f x).2), p ∈ φ.target ∧ φ.symm p ∈ s := by
  have hφx : φ x = (0, (f x).2) :=
    Prod.ext h.fst_eq_zero (by rw [h.eq_normalForm x h.mem_source])
  have hx := φ.map_source h.mem_source
  rw [← hφx]
  exact inter_mem (φ.open_target.mem_nhds hx)
    ((φ.continuousAt_symm hx).preimage_mem_nhds (by rwa [φ.left_inv h.mem_source]))

/-- Property. Near the point the profile does not depend on the coordinates. -/
theorem eventuallyEq_profile (h : IsFoldCoordinates I f x σ γ φ)
    (h' : IsFoldCoordinates I f x σ' γ' φ') : γ =ᶠ[𝓝 (f x).2] γ' := by
  have ht : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 (f x).2) (𝓝 (0, (f x).2)) :=
    (Continuous.prodMk_right 0).tendsto _
  filter_upwards [ht.eventually (eventually_mem_target h (φ'.open_source.mem_nhds h'.mem_source))]
    with t ⟨ht, ht'⟩
  have hz := φ.map_target ht
  have h₁ := h.eq_normalForm _ hz
  have h₂ := h'.eq_normalForm _ ht'
  have h₃ := (mem_criticalSet_iff h' ht').mp ((mem_criticalSet_iff h hz).mpr
    (by rw [φ.right_inv ht]))
  rw [φ.right_inv ht] at h₁
  rw [h₁, h₃, Prod.mk.injEq] at h₂
  simpa [← h₂.2] using h₂.1

/-- Property. The sign does not depend on the coordinates. -/
theorem sign_eq (h : IsFoldCoordinates I f x σ γ φ) (h' : IsFoldCoordinates I f x σ' γ' φ') :
    σ = σ' := by
  have ht : Tendsto (fun a : ℝ => (a, (f x).2)) (𝓝[≠] 0) (𝓝 (0, (f x).2)) :=
    ((Continuous.prodMk_left _).tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ⟨ha, ha'⟩, ha₀ : a ≠ 0⟩ := ((ht.eventually
    (eventually_mem_target h (φ'.open_source.mem_nhds h'.mem_source))).and
      self_mem_nhdsWithin).exists
  have h₁ := h.eq_normalForm _ (φ.map_target ha)
  rw [φ.right_inv ha, h'.eq_normalForm _ ha', Prod.mk.injEq] at h₁
  have h₂ := h₁.1
  rw [h₁.2, (eventuallyEq_profile h h').eq_of_nhds, add_left_inj] at h₂
  have ha₂ : 0 < a ^ 2 := by positivity
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl
  · rfl
  · norm_num at h₂
    nlinarith [sq_nonneg (φ' (φ.symm (a, (f x).2))).1]
  · norm_num at h₂
    nlinarith [sq_nonneg (φ' (φ.symm (a, (f x).2))).1]
  · rfl

/-- Property. In the coordinates `σ (y₀ - γ(y₁))` and `y₁` of the plane the map has the normal form
`(x₀², x₁)` of Whitney. -/
theorem eq_sq (h : IsFoldCoordinates I f x σ γ φ) (hz : z ∈ φ.source) :
    (((σ : ℤ) : ℝ) * ((f z).1 - γ (f z).2), (f z).2) = ((φ z).1 ^ 2, (φ z).2) := by
  rw [h.eq_normalForm z hz]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-! ### Fold points -/

private theorem fderiv_fderiv_fold_sub {p : ℝ × ℝ} (hγ : ContDiffAt ℝ ∞ γ p.2) (hp : p.1 = 0) :
    fderiv ℝ (fun q => (fold σ γ q).1 - deriv γ p.2 * q.2) p = 0 ∧
      fderiv ℝ (fderiv ℝ fun q => (fold σ γ q).1 - deriv γ p.2 * q.2) p (1, 0) (1, 0) =
        2 * ((σ : ℤ) : ℝ) := by
  have hd : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => (fold σ γ q).1 - deriv γ p.2 * q.2) q =
      (2 * ((σ : ℤ) : ℝ) * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv γ q.2 - deriv γ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 p, ContDiffAt ℝ 1 γ q.2 :=
      continuousAt_snd.eventually ((hγ.of_le (by simp)).eventually (by simp))
    filter_upwards [h₁] with q hq
    exact ((hasFDerivAt_fold (σ := σ) (hq.differentiableAt (by simp))).fst.sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (deriv γ p.2))).fderiv.trans
        (by ext <;> simp)
  refine ⟨by rw [hd.self_of_nhds, hp]; simp, ?_⟩
  have h₁ : DifferentiableAt ℝ (fun t => fderiv ℝ γ t 1) p.2 :=
    ((hγ.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have h₂ := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * ((σ : ℤ) : ℝ))).smul_const
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (((h₁.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd).sub_const (deriv γ p.2)).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [Filter.EventuallyEq.fderiv_eq hd]
  exact (DFunLike.congr_fun (DFunLike.congr_fun h₂.fderiv (1, 0)) (1, 0)).trans (by simp)

/-- Property. A point with fold coordinates is a fold point: the kernel of the differential is a
line, and along this line the second derivative leaves the image of the differential. -/
theorem isFoldPoint [FiniteDimensional ℝ E] (h : IsFoldCoordinates I f x σ γ φ)
    (hE : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ)) :
    Manifold.IsFoldPoint I 𝓘(ℝ, ℝ × ℝ) hE f x := by
  have hφ : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × ℝ) ∞ φ x := h.isLocalDiffeomorphOn ⟨x, h.mem_source⟩
  have hγ := contDiffAt_profile h h.mem_source
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) 2 f x :=
    ((contMDiffOn h).contMDiffAt (φ.open_source.mem_nhds h.mem_source)).of_le (by norm_cast)
  obtain ⟨A, hA⟩ : ∃ A : E ≃L[ℝ] ℝ × ℝ, ∀ u : E, A u = mfderiv I 𝓘(ℝ, ℝ × ℝ) φ x u :=
    ⟨hφ.mfderivToContinuousLinearEquiv (by simp), fun _ => rfl⟩
  obtain ⟨D, hDf, hD⟩ : ∃ D : E →L[ℝ] ℝ × ℝ, mfderiv I 𝓘(ℝ, ℝ × ℝ) f x = D ∧
      ∀ u, D u = (deriv γ (φ x).2 * (A u).2, (A u).2) := by
    refine ⟨(fderiv ℝ (fold σ γ) (φ x)).comp (A : E →L[ℝ] ℝ × ℝ), ?_, fun u => ?_⟩
    · rw [show (A : E →L[ℝ] ℝ × ℝ) = mfderiv I 𝓘(ℝ, ℝ × ℝ) φ x from ContinuousLinearMap.ext hA]
      exact mfderiv_eq h h.mem_source
    · rw [(hasFDerivAt_fold (hγ.differentiableAt (by simp))).fderiv]
      exact Prod.ext (by simp [h.fst_eq_zero]) rfl
  have hA' := A.apply_symm_apply (1, 0)
  have hker : ∀ u : E, D u = 0 ↔ u ∈ Submodule.span ℝ {A.symm (1, 0)} := by
    intro u
    rw [hD, Submodule.mem_span_singleton]
    constructor
    · intro hu
      have hu₂ : (A u).2 = 0 := congrArg Prod.snd hu
      refine ⟨(A u).1, A.injective ?_⟩
      rw [map_smul, hA']
      exact Prod.ext (by simp) (by simp [hu₂])
    · rintro ⟨c, rfl⟩
      rw [map_smul, hA']
      simp
  suffices hnot : ∀ w : E, D w ≠ iteratedFDerivWithin ℝ 2 (f ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) ![A.symm (1, 0), A.symm (1, 0)] from
    ⟨hf, A.symm (1, 0), by simp, hDf ▸ Submodule.ext hker, by
      rw [hDf]
      exact fun ⟨w, hw⟩ => hnot w hw⟩
  intro w hw
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ × ℝ →L[ℝ] ℝ, ∀ p, ℓ p = p.1 - deriv γ (φ x).2 * p.2 :=
    ⟨ContinuousLinearMap.fst ℝ ℝ ℝ - deriv γ (φ x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      fun p => by simp⟩
  have hq := fderiv_fderiv_fold_sub (σ := σ) hγ h.fst_eq_zero
  have h₁ : ℓ (iteratedFDerivWithin ℝ 2 (f ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) ![A.symm (1, 0), A.symm (1, 0)]) =
        Manifold.chartHessianB I (ℓ ∘ f) x (A.symm (1, 0)) (A.symm (1, 0)) :=
    (DFunLike.congr_fun (ℓ.iteratedFDerivWithin_comp_left (contMDiffAt_iff.mp hf).2
      I.uniqueDiffOn (mem_range_self _) le_rfl) _).symm.trans
        (iteratedFDerivWithin_two_apply _ I.uniqueDiffOn (mem_range_self (chartAt H x x)) _)
  have h₂ := Manifold.chartHessian_of_eventuallyEq_comp (f := ℓ ∘ f)
    ((hφ.isInteriorPoint_iff (by simp)).mpr BoundarylessManifold.isInteriorPoint)
    (hφ.contMDiffAt.of_le (by norm_cast)) (g := fun q => (fold σ γ q).1 - deriv γ (φ x).2 * q.2)
    ?_ hq.1 ?_ (A.symm (1, 0)) (A.symm (1, 0))
  · rw [← hA, hA', hq.2, ← h₁] at h₂
    have h₃ : ℓ (D w) = 0 := by
      rw [hD, hℓ]
      simp
    exact mul_ne_zero two_ne_zero (cast_sign_ne_zero σ)
      (h₂.symm.trans ((congrArg ℓ hw).symm.trans h₃))
  · exact ((contDiffAt_fold hγ).fst.sub (contDiffAt_const.mul contDiffAt_snd)).of_le (by norm_cast)
  · filter_upwards [eventuallyEq_fold h h.mem_source] with y hy
    simp only [Function.comp_apply, hℓ, hy]
    rfl

/-- Property. A map with fold coordinates of sign `σ` has at the point a fold of index `σ`. -/
theorem hasIndexAt {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {f : M → ℝ × ℝ} {x : M} {σ : ℤˣ} {γ : ℝ → ℝ}
    {φ : OpenPartialHomeomorph M (ℝ × ℝ)}
    (h : IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) f x σ γ φ) :
    GenericMap.HasIndexAt 𝓘(ℝ, ℝ × ℝ) .fold₂ σ (fun z => ![(f z).1, (f z).2]) x := by
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ M := by
    refine φ.mem_maximalAtlas_of_contMDiffOn h.isLocalDiffeomorphOn.contMDiffOn fun p hp => ?_
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ (φ.symm p) :=
      h.isLocalDiffeomorphOn ⟨φ.symm p, φ.map_target hp⟩
    have h₁ := hd.localInverse_contMDiffAt
    have h₂ := hd.localInverse_eventuallyEq_right
    rw [φ.right_inv hp] at h₁ h₂
    have h₃ : ∀ᶠ q in 𝓝 p, hd.localInverse q ∈ φ.source := by
      have h₄ := hd.localInverse_left_inv hd.localInverse_mem_target
      rw [φ.right_inv hp] at h₄
      exact h₁.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (h₄.symm ▸ φ.map_target hp))
    refine (h₁.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [h₂, h₃] with q hq hq'
    exact (congrArg φ.symm hq).symm.trans (φ.left_inv hq')
  have hx : (φ x).2 = (f x).2 := by rw [h.eq_normalForm x h.mem_source]
  have hγ : ContDiffOn ℝ ∞ γ (Prod.snd '' φ.target) := h.contDiffOn
  have hV : Prod.snd '' φ.target ∈ 𝓝 (f x).2 := hx ▸
    (isOpenMap_snd _ φ.open_target).mem_nhds (mem_image_of_mem _ (φ.map_source h.mem_source))
  have hγx : ContDiffAt ℝ ∞ γ (f x).2 := hγ.contDiffAt hV
  obtain ⟨L, hL⟩ : ∃ L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ), ∀ v,
      L v = ![v 0 - deriv γ (f x).2 * v 1, v 1] :=
    ⟨LinearEquiv.toContinuousLinearEquiv
      { toFun v := ![v 0 - deriv γ (f x).2 * v 1, v 1]
        invFun v := ![v 0 + deriv γ (f x).2 * v 1, v 1]
        map_add' v w := by ext i; fin_cases i <;> simp; ring
        map_smul' c v := by ext i; fin_cases i <;> simp; ring
        left_inv v := by ext i; fin_cases i <;> simp
        right_inv v := by ext i; fin_cases i <;> simp }, fun _ => rfl⟩
  have hψ : HasFDerivAt (fun y : Fin 2 → ℝ => ![y 0 - γ (y 1), y 1 - (f x).2])
      (L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![(f x).1, (f x).2] := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · have h₁ := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) ![(f x).1, (f x).2]).sub
        ((hγx.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt ![(f x).1, (f x).2]
          (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) ![(f x).1, (f x).2]))
      exact h₁.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hL])
    · exact ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) ![(f x).1, (f x).2]).sub_const
        (f x).2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hL])
  refine ⟨φ, hφ, h.mem_source, (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm,
    fun y => ![y 0 - γ (y 1), y 1 - (f x).2], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨{y | y 1 ∈ Prod.snd '' φ.target},
      (continuous_apply (1 : Fin 2)).continuousAt.preimage_mem_nhds hV, ?_⟩
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).contDiffOn.sub
        (hγ.comp (contDiff_apply ℝ ℝ 1).contDiffOn fun y hy => hy)
    · exact (contDiff_apply ℝ ℝ 1).contDiffOn.sub contDiffOn_const
  · exact ⟨L, hψ⟩
  · intro i y y' hy
    fin_cases i
    · simp [hy 0, hy 1]
    · simp [hy 1]
  · intro i
    rw [hψ.fderiv]
    fin_cases i <;> simp [hL]
  · filter_upwards [φ.open_source.mem_nhds h.mem_source] with z hz
    have hz' := h.eq_normalForm z hz
    ext i
    fin_cases i
    · simp [hz', GenericMap.SingularityKind.normalForm, h.fst_eq_zero]
    · simp [hz', GenericMap.SingularityKind.normalForm, hx]

/-! ### Points without fold coordinates -/

private theorem not_isFoldCoordinates_of_curves {g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {u v : ℝ → ℝ × ℝ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (hu₀ : u 0 = p)
    (hv₀ : v 0 = p) (huv : ∀ t ≠ 0, u t ≠ v t)
    (hgu : ∀ t, u t ∈ Manifold.criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g)
    (hgv : ∀ t, v t ∈ Manifold.criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g)
    (hg : ∀ t, (g (u t)).2 = (g (v t)).2) (φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    ¬ IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) g p σ γ φ := by
  intro h
  have hφ := φ.open_source.mem_nhds h.mem_source
  have hu' : ∀ᶠ t in 𝓝[≠] 0, u t ∈ φ.source :=
    nhdsWithin_le_nhds (hu.preimage_mem_nhds (hu₀ ▸ hφ))
  have hv' : ∀ᶠ t in 𝓝[≠] 0, v t ∈ φ.source :=
    nhdsWithin_le_nhds (hv.preimage_mem_nhds (hv₀ ▸ hφ))
  obtain ⟨t, ⟨h₁, h₂⟩, ht : t ≠ 0⟩ := ((hu'.and hv').and self_mem_nhdsWithin).exists
  exact huv t ht (injOn_criticalSet h ⟨hgu t, h₁⟩ ⟨hgv t, h₂⟩ (hg t))

/-- Non-example. The cusp `(x₀³ + x₁ x₀, x₁)` has no fold coordinates at `0`: its critical points
form the parabola `x₁ = -3 x₀²`, on which `x₁` is not injective. -/
theorem not_isFoldCoordinates_cusp (φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    ¬ IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1 ^ 3 + p.2 * p.1, p.2)) 0 σ γ φ := by
  have hcrit : ∀ a : ℝ, (a, -3 * a ^ 2) ∈ Manifold.criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun p : ℝ × ℝ => (p.1 ^ 3 + p.2 * p.1, p.2)) := by
    intro a hsurj
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 ^ 3 + p.2 * p.1, p.2))
        ((a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (a, -3 * a ^ 2) :=
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (a, -3 * a ^ 2))).pow 3).add
        (hasFDerivAt_snd.mul hasFDerivAt_fst)).congr_fderiv
          (by ext <;> simp)).prodMk hasFDerivAt_snd
    rw [mfderiv_eq_fderiv, hd.fderiv] at hsurj
    obtain ⟨w, hw⟩ := hsurj (1, 0)
    have h₁ : a * w.2 = 1 := congrArg Prod.fst hw
    have h₂ : w.2 = 0 := congrArg Prod.snd hw
    simp [h₂] at h₁
  refine not_isFoldCoordinates_of_curves (u := fun t => (t, -3 * t ^ 2))
    (v := fun t => (-t, -3 * (-t) ^ 2)) (by fun_prop) (by fun_prop) (by simp) (by simp)
    (fun t ht h => ht ?_) hcrit (fun t => hcrit (-t)) (by simp) φ
  have h₁ : t = -t := congrArg Prod.fst h
  linarith

/-- Non-example. The map `(x₀, x₀² + x₁²)` has no fold coordinates at `0`, where its second
function has a critical point. -/
theorem not_isFoldCoordinates_morse (φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    ¬ IsFoldCoordinates 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) 0 σ γ φ := by
  have hcrit : ∀ a : ℝ, (a, 0) ∈ Manifold.criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) := by
    intro a hsurj
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 * a) • ContinuousLinearMap.fst ℝ ℝ ℝ))
        (a, 0) :=
      hasFDerivAt_fst.prodMk ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (a, (0 : ℝ)))).pow 2).add
        (hasFDerivAt_snd.pow 2)).congr_fderiv (by ext <;> simp))
    rw [mfderiv_eq_fderiv, hd.fderiv] at hsurj
    obtain ⟨w, hw⟩ := hsurj (0, 1)
    have h₁ : w.1 = 0 := congrArg Prod.fst hw
    have h₂ : 2 * a * w.1 = 1 := congrArg Prod.snd hw
    simp [h₁] at h₂
  refine not_isFoldCoordinates_of_curves (u := fun t => (t, 0)) (v := fun t => (-t, 0))
    (by fun_prop) (by fun_prop) (by simp) (by simp) (fun t ht h => ht ?_) hcrit
    (fun t => hcrit (-t)) (by simp) φ
  have h₁ : t = -t := congrArg Prod.fst h
  linarith

/-! ### The round sphere -/

/-- Space, with its Euclidean norm. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

local instance : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def sphereDomain : Set (ℝ × ℝ) := {p | p.2 ^ 2 < 1 ∧ p.1 ^ 2 < √(1 - p.2 ^ 2)}

private theorem isOpen_sphereDomain : IsOpen sphereDomain :=
  IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

private noncomputable def spherePoint (p : ℝ × ℝ) : Space :=
  !₂[√(1 - p.2 ^ 2) - p.1 ^ 2, p.2, p.1 * √(2 * √(1 - p.2 ^ 2) - p.1 ^ 2)]

private theorem spherePoint_mem {p : ℝ × ℝ} (hp : p ∈ sphereDomain) :
    spherePoint p ∈ sphere (0 : Space) 1 := by
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr hp.1.le)
  have h₂ := Real.sq_sqrt (x := 2 * √(1 - p.2 ^ 2) - p.1 ^ 2)
    (by linarith [hp.2, sq_nonneg p.1])
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [spherePoint, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, Matrix.cons_val, mul_pow, h₂]
  linear_combination h₁

private noncomputable def sphereCoord (q : sphere (0 : Space) 1) : ℝ × ℝ :=
  (q.1 2 / √(q.1 0 + √(1 - q.1 1 ^ 2)), q.1 1)

private theorem sphereCoord_spec {q : sphere (0 : Space) 1} (hq : 0 < q.1 0) :
    sphereCoord q ∈ sphereDomain ∧ spherePoint (sphereCoord q) = q := by
  have h := EuclideanSpace.norm_sq_eq q.1
  rw [mem_sphere_zero_iff_norm.mp q.2, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  have h₁ : q.1 1 ^ 2 < 1 := by nlinarith [sq_nonneg (q.1 2), pow_pos hq 2]
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr h₁.le)
  have h₃ : 0 < q.1 0 + √(1 - q.1 1 ^ 2) := by positivity
  have h₄ : (sphereCoord q).1 ^ 2 = √(1 - q.1 1 ^ 2) - q.1 0 := by
    simp only [sphereCoord, div_pow]
    rw [Real.sq_sqrt h₃.le, div_eq_iff h₃.ne']
    linear_combination -h - h₂
  refine ⟨⟨h₁, by rw [h₄]; exact sub_lt_self _ hq⟩, ?_⟩
  ext i
  fin_cases i
  · change √(1 - q.1 1 ^ 2) - (sphereCoord q).1 ^ 2 = q.1 0
    rw [h₄, sub_sub_cancel]
  · rfl
  · change (sphereCoord q).1 * √(2 * √(1 - q.1 1 ^ 2) - (sphereCoord q).1 ^ 2) = q.1 2
    rw [h₄, show 2 * √(1 - q.1 1 ^ 2) - (√(1 - q.1 1 ^ 2) - q.1 0) =
      q.1 0 + √(1 - q.1 1 ^ 2) by ring]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr h₃).ne'

open Classical in
private noncomputable def sphereEquiv : PartialEquiv (sphere (0 : Space) 1) (ℝ × ℝ) where
  toFun := sphereCoord
  invFun p := if hp : p ∈ sphereDomain then ⟨spherePoint p, spherePoint_mem hp⟩ else
    ⟨EuclideanSpace.single 0 1, by simp⟩
  source := {q | 0 < q.1 0}
  target := sphereDomain
  map_source' _ hq := (sphereCoord_spec hq).1
  map_target' p hp := by
    rw [dif_pos hp]
    exact sub_pos.mpr hp.2
  left_inv' q hq := by
    rw [dif_pos (sphereCoord_spec hq).1]
    exact Subtype.ext (sphereCoord_spec hq).2
  right_inv' p hp := by
    rw [dif_pos hp]
    refine Prod.ext ?_ rfl
    change p.1 * √(2 * √(1 - p.2 ^ 2) - p.1 ^ 2) /
      √(√(1 - p.2 ^ 2) - p.1 ^ 2 + √(1 - p.2 ^ 2)) = p.1
    rw [show √(1 - p.2 ^ 2) - p.1 ^ 2 + √(1 - p.2 ^ 2) = 2 * √(1 - p.2 ^ 2) - p.1 ^ 2 by ring]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by linarith [hp.2, sq_nonneg p.1])).ne'

private theorem contMDiffOn_sphereEquiv :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ sphereEquiv sphereEquiv.source := by
  intro q hq
  have h₁ : q.1 1 ^ 2 < 1 := (sphereCoord_spec hq).1.1
  have h₂ : 0 < q.1 0 + √(1 - q.1 1 ^ 2) := add_pos_of_pos_of_nonneg hq (Real.sqrt_nonneg _)
  have h₃ : ∀ i, ContDiffAt ℝ ∞ (fun v : Space => v i) q.1 := fun i => by fun_prop
  have h₄ : ContDiffAt ℝ ∞ (fun v : Space => (v 2 / √(v 0 + √(1 - v 1 ^ 2)), v 1)) q.1 :=
    ((h₃ 2).div (((h₃ 0).add ((contDiffAt_const.sub ((h₃ 1).pow 2)).sqrt
      (sub_pos.mpr h₁).ne')).sqrt h₂.ne') (Real.sqrt_pos.mpr h₂).ne').prodMk (h₃ 1)
  exact (h₄.contMDiffAt.comp q contMDiff_coe_sphere.contMDiffAt).contMDiffWithinAt

private theorem contMDiffOn_sphereEquiv_symm :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ sphereEquiv.symm sphereEquiv.target := by
  have h₁ : ∀ p ∈ sphereDomain, ContDiffAt ℝ ∞ spherePoint p := by
    intro p hp
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(1 - p.2 ^ 2)) p :=
      (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (sub_pos.mpr hp.1).ne'
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hc.sub (contDiffAt_fst.pow 2)
    · exact contDiffAt_snd
    · exact contDiffAt_fst.mul (((contDiffAt_const.mul hc).sub (contDiffAt_fst.pow 2)).sqrt
        (by linarith [hp.2, sq_nonneg p.1] : (0 : ℝ) < 2 * √(1 - p.2 ^ 2) - p.1 ^ 2).ne')
  let U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨sphereDomain, isOpen_sphereDomain⟩
  have h₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) ∞ fun p : U => spherePoint p := fun p =>
    contMDiffAt_subtype_iff.mpr (h₁ p p.2).contMDiffAt
  intro p hp
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨p, hp⟩).mp ?_).contMDiffWithinAt
  exact ((h₂.codRestrict_sphere (n := 2) fun p => spherePoint_mem p.2)
    ⟨p, hp⟩).congr_of_eventuallyEq (Eventually.of_forall fun p => dif_pos p.2)

/-- Coordinates on the half `v₀ > 0` of the round sphere: `v₁`, and the square root of
`√(1 - v₁²) - v₀` with the sign of `v₂`. -/
noncomputable def sphereChart : OpenPartialHomeomorph (sphere (0 : Space) 1) (ℝ × ℝ) where
  toPartialEquiv := sphereEquiv
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_sphereDomain
  continuousOn_toFun := contMDiffOn_sphereEquiv.continuousOn
  continuousOn_invFun := contMDiffOn_sphereEquiv_symm.continuousOn

/-- Example. The projection `(v₀, v₁)` of the round sphere to the plane folds it along the equator
`v₂ = 0`. The fold has the sign `-1`, and its profile is the half circle `√(1 - t²)`. -/
theorem isFoldCoordinates_sphere {q : sphere (0 : Space) 1} (hq : 0 < q.1 0) (hq' : q.1 2 = 0) :
    IsFoldCoordinates (𝓡 2) (fun p : sphere (0 : Space) 1 => (p.1 0, p.1 1)) q (-1)
      (fun t => √(1 - t ^ 2)) sphereChart where
  isLocalDiffeomorphOn p :=
    ⟨{ toPartialEquiv := sphereEquiv
       open_source := sphereChart.open_source
       open_target := sphereChart.open_target
       contMDiffOn_toFun := contMDiffOn_sphereEquiv
       contMDiffOn_invFun := contMDiffOn_sphereEquiv_symm }, p.2, fun _ _ => rfl⟩
  mem_source := hq
  fst_eq_zero := by
    change q.1 2 / _ = 0
    rw [hq', zero_div]
  contDiffOn := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (sub_pos.mpr hp.1).ne').contDiffWithinAt
  eq_normalForm p hp := by
    refine Prod.ext ((congrArg (fun v : Space => v 0) (sphereCoord_spec hp).2).symm.trans ?_) rfl
    change √(1 - (sphereCoord p).2 ^ 2) - (sphereCoord p).1 ^ 2 =
      (((-1 : ℤˣ) : ℤ) : ℝ) * (sphereCoord p).1 ^ 2 + √(1 - (sphereCoord p).2 ^ 2)
    push_cast
    ring

end Published2.PlaneMap.FoldCoordinatesSanity
