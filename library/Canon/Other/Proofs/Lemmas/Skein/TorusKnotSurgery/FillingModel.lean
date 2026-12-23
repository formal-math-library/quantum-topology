import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.FillingCoordinates
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PantsEnds
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.Spanning

/-!
# The fillings of the model torus knot are finitely generated

In a filling of the model of `T(2, 2n + 1)` the circle fibration gives the product of the circle
and the plane without two points off the cores of three tubes: the thin tubes about the two axes
and the new solid torus, with an end in each. The slopes of the ends add up to minus the
numerator of the surgery coefficient, so away from the slopes `0` and `4n + 2` the skein module
is finitely generated.

## Main results

* `Canon.TwoStrandTorusKnot.isPantsEnds_fillingTubes`
* `Canon.TwoStrandTorusKnot.moduleFinite_skeinModule_filling`
-/

noncomputable section

open Real Set Function Filter
open Canon.LensGluing (phase)
open Canon.Skein (IsTubeEnd endPoint)
open Canon.Skein.PantsCircle (ambient punctureChart)
open scoped Manifold ContDiff Topology

namespace Canon

namespace IsRationalSurgeryGluing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {K : Set SphereThree} {p q : ℤ}
  {τ : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N} {ψ : SphereThree → N}

/-- The new solid torus is positively oriented. -/
theorem isOrientationPreserving_newTube (h : IsRationalSurgeryGluing o K p q τ σ ψ) :
    IsOrientationPreserving SolidTorus.orientation o σ := by
  obtain ⟨e, f, hef, hσ⟩ := h.exists_forall_eq_linearExchange
  obtain ⟨hτ, -⟩ := id h.tube
  refine isOrientationPreserving_of_dense (s := {x : Circle × ℂ | x.2 ≠ 0}) ?_
    (h.newTube_isLocalDiffeomorph.contMDiff.of_le (by simp))
    (fun x => bijective_differential (h.newTube_isLocalDiffeomorph x) (by simp)) fun x hx => ?_
  · exact (dense_univ.prod (dense_compl_singleton (0 : ℂ))).mono fun x hx => hx.2
  have hK := hτ.notMem (linearExchange_snd_ne_zero (e := e) (f := f) (p := p) (q := q) hx)
  have hs := (contMDiffOn_linearExchange e f p q).contMDiffAt (offCore.isOpen.mem_nhds hx)
  have ht := hτ.isLocalDiffeomorph.contMDiff (linearExchange e f p q x)
  have hψ := h.contMDiffOn.contMDiffAt (h.isClosed_knot.isOpen_compl.mem_nhds hK)
  refine (PreservesOrientationAt.comp (g := ψ) (f := τ ∘ linearExchange e f p q)
    (h.orientation _ hK) (PreservesOrientationAt.comp (g := τ) (f := linearExchange e f p q)
      (SolidTorus.isOrientationPreserving_of_isOrientedTube hτ _)
      (preservesOrientationAt_linearExchange hef hx)
        (ht.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)))
    (hψ.mdifferentiableAt (by simp)) ((ht.comp x hs).mdifferentiableAt (by simp))).congr ?_
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy using hσ y hy

end IsRationalSurgeryGluing

namespace TwoStrandTorusKnot

open SphereThree

/-- The exchange of the planes exchanges the coordinates. -/
lemma coords_planeExchange (x : SphereThree) :
    firstCoord (GreatCircle.planeExchange x) = secondCoord x ∧
      secondCoord (GreatCircle.planeExchange x) = firstCoord x := by
  constructor <;>
    simp [GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
      GreatCircle.planeExchangeIsometry_apply, firstCoord, secondCoord]

/-- The ratio of the coordinates of a point of the standard tube is the distance from the core. -/
lemma norm_coords_standardTubeMap (s : Circle × ℂ) :
    0 < ‖firstCoord (standardTubeMap s)‖ ∧
      ‖secondCoord (standardTubeMap s)‖ = ‖s.2‖ * ‖firstCoord (standardTubeMap s)‖ := by
  have h : 0 < √(1 + Complex.normSq s.2) :=
    Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg s.2])
  rw [firstCoord_standardTubeMap, secondCoord_standardTubeMap, norm_div, norm_div,
    Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h.le]
  exact ⟨by positivity, by ring⟩

/-- The radius of the torus of the knot lies between `1 / 2` and `3 / 4`. -/
lemma radius_mem_Ioo : radius ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  rw [radius, mem_Ioo, div_lt_div_iff₀ (by norm_num) (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> nlinarith

/-- The coordinates on the three tubes. -/
lemma coords_tubes (n : ℕ) (x : Circle × ℂ) :
    ‖secondCoord (axisTube x)‖ < 1 / 4 * ‖firstCoord (axisTube x)‖ ∧
      ‖firstCoord (otherAxisTube x)‖ < 1 / 4 * ‖secondCoord (otherAxisTube x)‖ ∧
      (1 / 4 * ‖firstCoord (modelTubeMap n x)‖ ≤ ‖secondCoord (modelTubeMap n x)‖ ∧
        1 / 4 * ‖secondCoord (modelTubeMap n x)‖ ≤ ‖firstCoord (modelTubeMap n x)‖) := by
  obtain ⟨h0, h1⟩ := norm_coords_standardTubeMap (shrink x)
  have ha : ‖secondCoord (axisTube x)‖ < 1 / 4 * ‖firstCoord (axisTube x)‖ := by
    rw [axisTube, comp_apply, h1]
    exact mul_lt_mul_of_pos_right (norm_shrink_snd_lt x) h0
  refine ⟨ha, ?_, ?_⟩
  · rw [otherAxisTube, comp_apply, (coords_planeExchange _).1, (coords_planeExchange _).2]
    exact ha
  obtain ⟨h0, h1⟩ := norm_coords_standardTubeMap
    (twoStrandTubeMap radius (2 * n + 1) (orbitShear n x))
  obtain ⟨r₁, r₂⟩ := radius_mem_Ioo
  have hb := norm_univBall_lt (orbitShear n x).2
  set t := (twoStrandTubeMap radius (2 * n + 1) (orbitShear n x)).2 with ht
  have hm : ‖(radius : ℂ) * ((orbitShear n x).1 : ℂ) ^ (2 * n + 1)‖ = radius := by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg radius_pos.le]
  have hlo := norm_sub_le_norm_add ((radius : ℂ) * ((orbitShear n x).1 : ℂ) ^ (2 * n + 1))
    (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) (orbitShear n x).2)
  have hhi := norm_add_le ((radius : ℂ) * ((orbitShear n x).1 : ℂ) ^ (2 * n + 1))
    (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) (orbitShear n x).2)
  rw [hm, show (radius : ℂ) * ((orbitShear n x).1 : ℂ) ^ (2 * n + 1) +
    OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) (orbitShear n x).2 = t from rfl] at hlo hhi
  rw [show modelTubeMap n x = standardTubeMap (twoStrandTubeMap radius (2 * n + 1)
    (orbitShear n x)) from rfl, h1]
  constructor <;> nlinarith

/-- The tube about the first axis misses the model knot. -/
lemma axisTube_notMem_knot (n : ℕ) (x : Circle × ℂ) : axisTube x ∉ knot n := by
  rw [← (isOrientedTube_modelTubeMap n).range_core]
  rintro ⟨v, hv : modelTubeMap n (v, 0) = axisTube x⟩
  have h₁ := (coords_tubes n x).1
  have h₂ := (coords_tubes n (v, 0)).2.2.1
  rw [hv] at h₂
  linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {p q : ℤ} {n : ℕ}
  {σ : Circle × ℂ → M} {ψ : SphereThree → M}

omit [T2Space M] in
/-- The two axes and the new solid torus are three disjoint tubes in a filling. -/
lemma isDisjointTriple_fillingTubes
    (g : IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ) :
    Skein.IsDisjointTriple SolidTorus.orientation o (fillingTubes ψ σ) := by
  have hU := g.isClosed_knot.isOpen_compl
  have hax : ∀ {α : Circle × ℂ → SphereThree}, (∀ x, α x ∉ knot n) →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ α ∧ Injective α ∧
        IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) α →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ψ ∘ α) ∧ Injective (ψ ∘ α) ∧
        IsOrientationPreserving SolidTorus.orientation o (ψ ∘ α) := fun {α} hK ⟨hs, hi, ho⟩ =>
    have hψ := fun x => g.contMDiffOn.contMDiffAt (hU.mem_nhds (hK x))
    ⟨fun x => (hψ x).comp x (hs x), fun x y e => hi (g.injOn (hK x) (hK y) e), fun x =>
      PreservesOrientationAt.comp (g.orientation _ (hK x)) (ho x)
        ((hψ x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp))⟩
  have h₀ := hax (axisTube_notMem_knot n) axisTube_spec
  have h₁ := hax (otherAxisTube_notMem_knot n) otherAxisTube_spec
  have hd : ∀ {α : Circle × ℂ → SphereThree}, (∀ x, α x ∉ knot n) →
      (∀ x y, α x ≠ modelTubeMap n y) → Disjoint (range (ψ ∘ α)) (range σ) := by
    intro α hK hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨e, f, -, hσ⟩ := g.exists_forall_eq_linearExchange
    by_cases h0 : y.2 = 0
    · exact g.image_compl.subset (mem_image_of_mem ψ (hK x))
        ⟨y.1, (congrArg σ (Prod.ext rfl h0.symm : (y.1, (0 : ℂ)) = y)).trans hy⟩
    · rw [hσ y h0] at hy
      exact hne x _ (g.injOn (hK x)
        ((isOrientedTube_modelTubeMap n).notMem (linearExchange_snd_ne_zero h0)) hy.symm)
  have d01 : Disjoint (range (ψ ∘ axisTube)) (range (ψ ∘ otherAxisTube)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have e := g.injOn (otherAxisTube_notMem_knot n y) (axisTube_notMem_knot n x) hy
    have h := (coords_tubes n y).2.1
    rw [e] at h
    linarith [(coords_tubes n x).1, norm_nonneg (secondCoord (axisTube x))]
  have d02 := hd (axisTube_notMem_knot n) fun x y e => by
    have h := (coords_tubes n x).1
    rw [e] at h
    linarith [(coords_tubes n y).2.2.1]
  have d12 := hd (otherAxisTube_notMem_knot n) fun x y e => by
    have h := (coords_tubes n x).2.1
    rw [e] at h
    linarith [(coords_tubes n y).2.2.2]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> [exact h₀.1; exact h₁.1; exact g.newTube_isLocalDiffeomorph.contMDiff]
  · fin_cases i <;> [exact h₀.2.1; exact h₁.2.1; exact g.newTube_isOpenEmbedding.injective]
  · fin_cases i <;> [exact h₀.2.2; exact h₁.2.2; exact g.isOrientationPreserving_newTube]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact d01 | exact d02 | exact d12
      | exact d01.symm | exact d02.symm | exact d12.symm

/-- A radius that the profile of a tube sends to a multiple of the distance from the puncture. -/
lemma exists_radiusProfile {D : ℂ → ℂ} (hD : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ D w) (hD0 : D 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ D 0).toLinearMap) {b : ℝ} (hb : 0 < b) {c : ℝ}
    (hc : 0 < c) : ∃ ρ : ℂ → ℝ, ∀ᶠ w in 𝓝[≠] 0,
      ContDiffAt ℝ ∞ ρ w ∧ 0 < ρ w ∧ D w ≠ 0 ∧ ρ w / √(ρ w ^ 2 + b) = c * ‖D w‖ := by
  refine ⟨fun w => √b * (c * ‖D w‖) / √(1 - (c * ‖D w‖) ^ 2), ?_⟩
  have ht := IsTubeEnd.tendsto_punctured (hD.self_of_nhds.differentiableAt (by simp)) hD0 hdet
  filter_upwards [hD.filter_mono nhdsWithin_le_nhds, ht.eventually self_mem_nhdsWithin,
    ht.eventually (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hc)))]
    with w hw h0 hball
  have hn : 0 < ‖D w‖ := norm_pos_iff.2 h0
  have hlt : c * ‖D w‖ < 1 := by
    rw [dist_zero_right, ← one_div, lt_div_iff₀ hc] at hball
    linarith
  have hpos : 0 < 1 - (c * ‖D w‖) ^ 2 := by nlinarith [mul_pos hc hn]
  have hcn : ContDiffAt ℝ ∞ (fun w => c * ‖D w‖) w := contDiffAt_const.mul (hw.norm ℝ h0)
  refine ⟨(contDiffAt_const.mul hcn).div ((contDiffAt_const.sub (hcn.pow 2)).sqrt hpos.ne')
    (Real.sqrt_ne_zero'.2 hpos), by positivity, h0, ?_⟩
  have e : (√b * (c * ‖D w‖) / √(1 - (c * ‖D w‖) ^ 2)) ^ 2 + b =
      b / (1 - (c * ‖D w‖) ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hpos.le, div_add' _ _ _ hpos.ne']
    congr 1
    ring
  rw [e, Real.sqrt_div hb.le, div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.2 hpos),
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.2 hb)]

/-- The thin tube about the first axis in polar coordinates. -/
lemma axisTube_polar (a b : Circle) (r : ℝ) :
    axisTube (a, (r : ℂ) * b) =
      standardTubeMap (a, ((1 / 4 * (r / √(r ^ 2 + 2)) : ℝ) : ℂ) * b) := by
  simp only [axisTube, comp_apply, shrink, SolidTorus.tube, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul]
  push_cast
  ring_nf

/-- The exchange of the planes turns a distance from one axis into its inverse. -/
lemma planeExchange_standardTubeMap (a b : Circle) {t : ℝ} (ht : 0 < t) :
    GreatCircle.planeExchange (standardTubeMap (a, (t : ℂ) * b)) =
      standardTubeMap (b, ((t⁻¹ : ℝ) : ℂ) * a) := by
  have hs : √(1 + t⁻¹ ^ 2) = √(1 + t ^ 2) / t := by
    rw [show 1 + t⁻¹ ^ 2 = (1 + t ^ 2) / t ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hc : ((√(1 + t ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  refine SphereThree.ext_coord ?_ ?_ <;>
    simp only [(coords_planeExchange _).1, (coords_planeExchange _).2, firstCoord_standardTubeMap,
      secondCoord_standardTubeMap, Complex.normSq_eq_norm_sq, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (inv_pos.2 ht).le, hs] <;>
    push_cast <;> field_simp

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The end of the fibration at the first puncture is in the tube about the first axis. -/
lemma isTubeEnd_axisTube (ψ : SphereThree → M) (n : ℕ) :
    IsTubeEnd (ψ ∘ axisTube) (ψ ∘ fibreMap n) (punctureChart 0) 2 (-1) (2 * n + 1) (-n) := by
  refine ⟨by ring, ?_⟩
  set D : ℂ → ℂ := fun h => fibreCoordinate (-2 + h)
  have hz : (-2 : ℂ) + 0 - 2 ≠ 0 := by norm_num
  have hD : ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ D h := by
    filter_upwards [((continuous_const.add continuous_id).sub
      continuous_const).continuousAt.eventually_ne hz] with h hh
    exact (contDiffAt_fibreCoordinate hh).comp h (contDiffAt_const.add contDiffAt_id)
  have hdet : 0 < LinearMap.det (fderiv ℝ D 0).toLinearMap :=
    Skein.PantsCircle.det_fderiv_pos_of_hasDerivAt
      ((hasDerivAt_fibreCoordinate hz).comp (0 : ℂ) ((hasDerivAt_id 0).const_add (-2)))
      (by simp [radius_pos.ne']; norm_num)
  have hD0 : D 0 = 0 := by simp [D, fibreCoordinate]
  obtain ⟨ρ, hρ⟩ := exists_radiusProfile hD hD0 hdet two_pos (c := 4) four_pos
  refine ⟨D, fun _ => 0, fun _ => 0, ρ, hD, hD0, hdet, .of_forall fun _ => contDiffAt_const,
    .of_forall fun _ => contDiffAt_const, hρ.mono fun h ⟨hs, hp, _, he⟩ => ⟨hs, hp, fun u => ?_⟩⟩
  simp only [comp_apply, endPoint, fibreMap, punctureChart, Matrix.cons_val_zero, Circle.exp_zero,
    mul_one, axisTube_polar, fibreChange_apply]
  rw [show 1 / 4 * (ρ h / √(ρ h ^ 2 + 2)) = ‖D h‖ by rw [he]; ring]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The end of the fibration at the second puncture is in the tube about the second axis. -/
lemma isTubeEnd_otherAxisTube (ψ : SphereThree → M) (n : ℕ) :
    IsTubeEnd (ψ ∘ otherAxisTube) (ψ ∘ fibreMap n) (punctureChart 1) (2 * n + 1) n 2 1 := by
  refine ⟨by ring, ?_⟩
  set D : ℂ → ℂ := fun h => h / (radius * (4 + h))
  have hr : (radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 radius_pos.ne'
  have hz : (radius : ℂ) * (4 + 0) ≠ 0 := by simp [hr]
  have hev : ∀ᶠ h in 𝓝 (0 : ℂ), (radius : ℂ) * (4 + h) ≠ 0 :=
    (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.eventually_ne hz
  have hD : ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ D h := hev.mono fun h hh =>
    contDiffAt_id.mul ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).inv hh)
  have hdet : 0 < LinearMap.det (fderiv ℝ D 0).toLinearMap :=
    Skein.PantsCircle.det_fderiv_pos_of_hasDerivAt ((hasDerivAt_id (0 : ℂ)).fun_div
      (((hasDerivAt_id (0 : ℂ)).const_add 4).const_mul (radius : ℂ)) hz) (by simp [hr])
  have hD0 : D 0 = 0 := by simp [D]
  obtain ⟨ρ, hρ⟩ := exists_radiusProfile hD hD0 hdet two_pos (c := 4) four_pos
  refine ⟨D, fun _ => 0, fun _ => 0, ρ, hD, hD0, hdet, .of_forall fun _ => contDiffAt_const,
    .of_forall fun _ => contDiffAt_const, ?_⟩
  filter_upwards [hρ] with h ⟨hs, hp, hne, he⟩
  refine ⟨hs, hp, fun u => ?_⟩
  have hw : fibreCoordinate (2 + h) = (D h)⁻¹ := by
    simp only [D, fibreCoordinate, inv_div, show 2 + h + 2 = 4 + h by ring, add_sub_cancel_left]
  simp only [comp_apply, endPoint, fibreMap, punctureChart, Matrix.cons_val_one,
    Matrix.cons_val_zero, Circle.exp_zero, mul_one, otherAxisTube, axisTube_polar]
  rw [show 1 / 4 * (ρ h / √(ρ h ^ 2 + 2)) = ‖D h‖ by rw [he]; ring,
    planeExchange_standardTubeMap _ _ (norm_pos_iff.2 hne), fibreChange_apply, hw, norm_inv,
    LensGluing.phase_inv hne]
  simp

omit [T2Space M] in
/-- The end of the fibration at infinity is in the new solid torus, with the slope of the
surgery. -/
lemma exists_isTubeEnd_newTube
    (g : IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ) :
    ∃ γ δ : ℤ, IsTubeEnd σ (ψ ∘ fibreMap n) (punctureChart 2) (p - (4 * n + 2) * q) (-q) γ δ := by
  obtain ⟨e, f, hef, hσ⟩ := g.exists_forall_eq_linearExchange
  refine ⟨-f + (4 * n + 2) * e, e, by linear_combination hef, ?_⟩
  set halfTurn : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM +
    (Complex.I / 2) • Complex.ofRealCLM.comp Complex.imCLM with hhalf
  set w : ℂ → ℂ := fun h => radius * (1 + 2 * h) / (1 - 2 * h)
  set D : ℂ → ℂ := fun h => -Complex.I * (Complex.exp (halfTurn (Complex.log (w h))) - radius)
  have hr : (radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 radius_pos.ne'
  have h1 : (1 : ℂ) - 2 * 0 ≠ 0 := by norm_num
  have hw0 : w 0 = radius := by simp [w]
  have hws : ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ w h ∧ w h ∈ Complex.slitPlane ∧ 1 - 2 * h ≠ 0 := by
    have hwc : ContinuousAt w 0 :=
      ((continuous_const.mul (continuous_const.add (continuous_const.mul
        continuous_id))).continuousAt.div
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt h1)
    filter_upwards [(continuous_const.sub (continuous_const.mul
        continuous_id)).continuousAt.eventually_ne h1,
      hwc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds
        (hw0.symm ▸ Complex.ofReal_mem_slitPlane.2 radius_pos))] with h ha hb
    exact ⟨(contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).mul
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv ha), hb, ha⟩
  have hlog : ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ (fun h => Complex.log (w h)) h := hws.mono fun h hh =>
    ((Complex.contDiffAt_log hh.2.1).restrict_scalars ℝ (n := ∞)).comp h hh.1
  have hD : ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ D h := hlog.mono fun h hh => contDiffAt_const.mul
    ((((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp h
      (halfTurn.contDiff.contDiffAt.comp h hh)).sub contDiffAt_const)
  have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (halfTurn (Complex.log z)) =
      (‖z‖ : ℂ) * (Circle.exp (z.arg / 2) : ℂ) := fun z hz => by
    rw [Circle.coe_exp, ← Complex.exp_log (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
      ← Complex.exp_add, ← Complex.ofReal_log (norm_nonneg z)]
    congr 1
    simp [hhalf, Complex.log_re, Complex.log_im]
    ring
  have hD0 : D 0 = 0 := by
    simp [D, hw0, hexp _ hr, Complex.arg_ofReal_of_nonneg radius_pos.le, abs_of_pos radius_pos]
  have hdet : 0 < LinearMap.det (fderiv ℝ D 0).toLinearMap := by
    have hw' : HasDerivAt w (4 * radius : ℂ) 0 := by
      refine (((((hasDerivAt_id (0 : ℂ)).const_mul 2).const_add 1).const_mul (radius : ℂ)).fun_div
        (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 1) h1).congr_deriv ?_
      simp
      ring
    have hl := ((Complex.hasStrictDerivAt_log (hw0.symm ▸
      Complex.ofReal_mem_slitPlane.2 radius_pos)).hasDerivAt.comp (0 : ℂ) hw').hasFDerivAt
    have hL : halfTurn (Complex.log (w 0)) = Complex.log (radius : ℂ) := by
      rw [hw0, ← Complex.ofReal_log radius_pos.le]
      simp [hhalf]
    have he := ((Complex.hasDerivAt_exp (halfTurn (Complex.log (w 0)))).hasFDerivAt
      |>.restrictScalars ℝ).comp (0 : ℂ) (halfTurn.hasFDerivAt.comp (0 : ℂ)
        (hl.restrictScalars ℝ))
    have hd : HasFDerivAt D _ 0 := (he.sub_const (radius : ℂ)).const_smul (-Complex.I)
    rw [hd.fderiv, hL, Complex.exp_log hr, hw0, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hhalf]
    have := radius_pos
    positivity
  obtain ⟨ρ, hρ⟩ := exists_radiusProfile hD hD0 hdet one_pos (c := 8) (by norm_num)
  have hθ : ∀ c : ℝ, ∀ᶠ h in 𝓝 0, ContDiffAt ℝ ∞ (fun h => c * (w h).arg) h := fun c =>
    hlog.mono fun h hh => contDiffAt_const.mul <| by
      simpa [comp_def, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp h hh
  refine ⟨D, fun h => (-p / 2 + q * (2 * n + 1)) * (w h).arg,
    fun h => (f / 2 - e * (2 * n + 1)) * (w h).arg, ρ, hD, hD0, hdet, hθ _, hθ _, ?_⟩
  filter_upwards [hρ, hws.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with h ⟨hs, hp, hne, he⟩ ⟨_, hwm, hden⟩ h0
  change h ≠ 0 at h0
  refine ⟨hs, hp, fun u => ?_⟩
  have hwc : fibreCoordinate (punctureChart 2 h) = w h := by
    simp only [fibreCoordinate, punctureChart, w, Matrix.cons_val]
    rw [show h⁻¹ + 2 = h⁻¹ * (1 + 2 * h) by field_simp,
      show h⁻¹ - 2 = h⁻¹ * (1 - 2 * h) by field_simp]
    field_simp
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = u := ⟨_, Circle.exp_arg u⟩
  set θ := (w h).arg with hθdef
  set b := (D h).arg
  set v : Circle := Circle.exp (a - θ / 2)
  set Y : Circle := Circle.exp ((4 * n + 2) * a + b - (2 * n + 1) * θ)
  have hxy : endPoint (p - (4 * n + 2) * q) (-q) (-f + (4 * n + 2) * e) e D
      (fun h => (-p / 2 + q * (2 * n + 1)) * (w h).arg)
      (fun h => (f / 2 - e * (2 * n + 1)) * (w h).arg) ρ (Circle.exp a) h =
      linearExchange p (-f) e (-q) (v, (ρ h : ℂ) * Y) := by
    rw [linearExchange_mul_coe _ _ _ _ _ _ hp]
    simp only [endPoint, phase, v, Y, b, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul,
      ← hθdef]
    refine Prod.ext (congrArg Circle.exp ?_)
      (congrArg (fun x : ℝ => (ρ h : ℂ) * (Circle.exp x : ℂ)) ?_)
    · push_cast; ring
    · push_cast; ring
  have hy : (v, (ρ h : ℂ) * Y).2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hp.ne') (Circle.coe_ne_zero _)
  rw [hxy, hσ _ (linearExchange_snd_ne_zero hy)]
  have hinv : linearExchange e f p q (linearExchange p (-f) e (-q) (v, (ρ h : ℂ) * Y)) =
      (v, (ρ h : ℂ) * Y) := by
    simpa using linearExchange_linearExchange (e := p) (f := -f) (p := e) (q := -q)
      (by linear_combination hef) hy
  rw [hinv]
  refine congrArg ψ ?_
  show standardTubeMap _ = standardTubeMap _
  refine congrArg standardTubeMap ?_
  rw [hwc, fibreChange_apply]
  have hk : 1 / 8 * (√(1 + ρ h ^ 2))⁻¹ * ρ h = ‖D h‖ := by
    rw [add_comm (1 : ℝ), mul_assoc, inv_mul_eq_div, he]
    ring
  have hG : (‖D h‖ : ℂ) * (Complex.I * (phase (D h) : ℂ)) =
      (‖w h‖ : ℂ) * (Circle.exp (θ / 2) : ℂ) - radius := by
    rw [mul_left_comm, mul_comm (‖D h‖ : ℂ), LensGluing.phase_mul_norm, ← hexp _
      (Complex.slitPlane_ne_zero hwm)]
    linear_combination (-(Complex.exp (halfTurn (Complex.log (w h))) - radius)) * Complex.I_mul_I
  simp only [twoStrandTubeMap, orbitShear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
    comp_apply, KnotExample.univBall_apply, norm_mul, Circle.norm_coe, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hp.le, mul_one]
  refine Prod.ext ?_ ?_
  · simp only [v, phase, ← Circle.exp_zsmul, ← Circle.exp_nsmul, ← Circle.exp_add, zsmul_eq_mul,
      nsmul_eq_mul, ← hθdef]
    congr 1
    push_cast
    ring
  · have hc : Circle.exp a ^ (2 * (n : ℤ) + 1) * phase (w h) ^ (-(n : ℤ)) =
        v ^ (2 * n + 1) * Circle.exp (θ / 2) := by
      simp only [v, phase, ← Circle.exp_zsmul, ← Circle.exp_nsmul, ← Circle.exp_add, zsmul_eq_mul,
        nsmul_eq_mul, ← hθdef]
      congr 1
      push_cast
      ring
    have hY : (v ^ (2 * n + 1))⁻¹ * Y = v ^ (2 * n + 1) * phase (D h) := by
      simp only [v, Y, phase, b, ← Circle.exp_nsmul, ← Circle.exp_neg, ← Circle.exp_add,
        nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [hc]
    have hY' := congrArg (fun c : Circle => (c : ℂ)) hY
    simp only [Circle.coe_mul, Circle.coe_pow] at hY' ⊢
    have hk' := congrArg (fun x : ℝ => (x : ℂ)) hk
    push_cast at hk' hY' hG ⊢
    linear_combination -(v : ℂ) ^ (2 * n + 1) * hG -
      (1 / 8 * ((√(1 + ρ h ^ 2) : ℝ) : ℂ)⁻¹ * (ρ h : ℂ) * Complex.I) * hY' -
      Complex.I * ((v : ℂ) ^ (2 * n + 1) * (phase (D h) : ℂ)) * hk'

/-- The three ends of the fibration in a filling. -/
theorem isPantsEnds_fillingTubes
    (g : IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ) :
    ∃ γ δ : ℤ, Skein.IsPantsEnds o (fillingTubes ψ σ) (ψ ∘ fibreMap n)
      ![2, 2 * n + 1, p - (4 * n + 2) * q] ![-1, n, -q] ![2 * n + 1, 2, γ] ![-n, 1, δ] := by
  obtain ⟨γ, δ, h₂⟩ := exists_isTubeEnd_newTube g
  have ht := isDisjointTriple_fillingTubes g
  have hψ := fun x (hx : x ∈ ambient) =>
    g.contMDiffOn.contMDiffAt (g.isClosed_knot.isOpen_compl.mem_nhds (fibreMap_spec n hx).2.2)
  refine ⟨γ, δ, ⟨ht, fun x hx => (hψ x hx).comp x (fibreMap_spec n hx).1,
    fun x hx y hy e => fibreMap_injOn n hx hy
      (g.injOn (fibreMap_spec n hx).2.2 (fibreMap_spec n hy).2.2 e),
    fun x hx => PreservesOrientationAt.comp (g := ψ) (f := fibreMap n)
      (g.orientation _ (fibreMap_spec n hx).2.2) (fibreMap_spec n hx).2.1
      ((hψ x hx).mdifferentiableAt (by simp))
      ((fibreMap_spec n hx).1.mdifferentiableAt (by simp)), fun x hx i => ?_, fun k => ?_⟩⟩
  · refine (SolidTorus.mem_coreComplement (ht.smooth i).continuous).2 ?_
    rintro ⟨z, hz⟩
    obtain ⟨hw, -⟩ := fibreCoordinate_spec hx.1 hx.2
    have hc := (fibreChange_spec n (x := (x.1, fibreCoordinate x.2)) hw).2.2
    have hs := shrink_core z
    fin_cases i
    · have e : axisTube (z, 0) = fibreMap n x :=
        g.injOn (axisTube_notMem_knot n _) (fibreMap_spec n hx).2.2 hz
      rw [axisTube, comp_apply, hs] at e
      exact hc (congrArg Prod.snd (isOpenEmbedding_standardTubeMap.injective e)).symm
    · have e : otherAxisTube (z, 0) = fibreMap n x :=
        g.injOn (otherAxisTube_notMem_knot n _) (fibreMap_spec n hx).2.2 hz
      have h' := congrArg firstCoord e
      rw [otherAxisTube, comp_apply, (coords_planeExchange _).1, axisTube, comp_apply, hs,
        secondCoord_standardTubeMap, zero_div] at h'
      exact norm_ne_zero_iff.1 (norm_coords_standardTubeMap _).1.ne' h'.symm
    · exact g.image_compl.subset (mem_image_of_mem ψ (fibreMap_spec n hx).2.2) ⟨z, hz⟩
  · fin_cases k
    exacts [isTubeEnd_axisTube ψ n, isTubeEnd_otherAxisTube ψ n, h₂]

/-- **A filling of the model torus knot has a finitely generated skein module**, the slopes `0`
and `4n + 2` apart. -/
theorem moduleFinite_skeinModule_filling
    (g : IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ) (hp : p ≠ 0)
    (hpq : p ≠ (4 * n + 2) * q) (R : Type*) [CommRing R] (A : Rˣ) :
    Module.Finite R (SkeinModule o R A) := by
  obtain ⟨γ, δ, h⟩ := isPantsEnds_fillingTubes g
  refine h.finite R A (fun i => ?_) ?_ (span_monomialValue_fillingTubes_eq_top g h.triple R A)
  · fin_cases i <;> simp <;> omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    exact fun e => hp (by linear_combination -e)

end TwoStrandTorusKnot

end Canon

end
