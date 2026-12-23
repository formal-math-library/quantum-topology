import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Disc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.Lemmas.Topology.DiscCirclesSum
import Canon.Other.Proofs.Lemmas.Topology.LoopTurnClass

/-!
# The meridians of points of a surface

Finitely many points of a connected closed surface lie on the real axis of a positively embedded
plane. There a circle round all of them is the sum of small circles round each, and it bounds
outside; two of the points give a function turning round each.

## Main results

* `Canon.exists_pointMeridians`: meridians with sum zero, each non-zero if there are two points.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real unitInterval

namespace Canon

open SegmentMeridian

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A complex number as a point of the model plane. -/
private def coord : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

private lemma coord_apply (z : ℂ) : coord z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [coord]

private lemma coord_add_circleVector (x η : ℝ) (w : Circle) :
    coord (x + η * w : ℂ) = !₂[x, 0] + η • circleVector w := by
  ext i
  fin_cases i <;> simp [coord_apply, circleVector]

private lemma mfderiv_const_add (c v : E2) :
    differential (𝓡 2) (𝓡 2) (fun u : E2 => c + u) v = ContinuousLinearMap.id ℝ E2 := by
  show mfderiv (𝓡 2) (𝓡 2) (fun u : E2 => c + u) v = _
  rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]

/-- Finitely many points lie on the first axis of a positively embedded plane, within the unit
disc. -/
private theorem exists_axisPlane {n : ℕ} (p : Fin n → S.carrier) :
    ∃ (E : E2 → S.carrier) (x : Fin n → ℝ), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E ∧ Injective E ∧
      IsOrientationPreserving (standardOrientation 2) S.orientation E ∧
      (∀ i, |x i| < 1) ∧ ∀ i, E !₂[x i, 0] = p i := by
  obtain ⟨D, hD, hi, hsub⟩ := exists_plane_containing_real (finite_range p)
  choose t ht using fun i => hsub (mem_range_self i)
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, |t i| < R := by
    refine ⟨1 + ∑ i, |t i|, by positivity, fun i => ?_⟩
    linarith [Finset.single_le_sum (fun j _ => abs_nonneg (t j)) (Finset.mem_univ i)]
  let scale : E2 ≃L[ℝ] ℂ :=
    coord.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne'))
  set E₀ : E2 → S.carrier := D ∘ scale
  have hE₀ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ E₀ := fun v =>
    (scale.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := S.carrier) (hD _)
  have hi₀ : Injective E₀ := hi.comp scale.injective
  have hp : ∀ i, E₀ !₂[t i / R, 0] = p i := fun i => by
    rw [← ht i]
    refine congrArg D ?_
    show R • coord.symm !₂[t i / R, 0] = (t i : ℂ)
    rw [show (!₂[t i / R, 0] : E2) = coord ((t i / R : ℝ) : ℂ) by simp [coord_apply],
      coord.symm_apply_apply, Complex.real_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hR.ne']
  have hx : ∀ i, |t i / R| < 1 := fun i => by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    exact hR' i
  have hb : ∀ v, Bijective (differential (𝓡 2) (𝓡 2) E₀ v) := fun v =>
    bijective_differential (hE₀ v) (by simp)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := S.orientation)
    (hb 0) with h | h
  · exact ⟨E₀, _, hE₀, hi₀, fun v => h.of_isPreconnected isPreconnected_univ
      (fun y _ => (hE₀ y).contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ 0) (mem_univ v),
      hx, hp⟩
  · refine ⟨E₀ ∘ mirror, _, fun v => (mirror.toDiffeomorph.isLocalDiffeomorph v).comp
      (K := 𝓡 2) (P := S.carrier) (hE₀ _), hi₀.comp mirror.injective, fun v => ?_, hx,
      fun i => (congrArg E₀ (by simp [mirror_apply_o])).trans (hp i)⟩
    have hm : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
        (mirror : E2 → E2) v := by
      show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) (mirror : E2 → E2) v).toLinearMap
        (euclideanOrientation 2) (-euclideanOrientation 2)
      rw [mfderiv_eq_fderiv, mirror.fderiv]
      exact preservesOrientation_mirror
    exact PreservesOrientationAt.comp (o' := -standardOrientation 2)
      ((preservesOrientationAt_neg_left_iff).2 (h.of_isPreconnected isPreconnected_univ
        (fun y _ => (hE₀ y).contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ 0)
        (mem_univ _)))
      hm ((hE₀ _).mdifferentiableAt (by simp))
      ((mirror.toDiffeomorph.isLocalDiffeomorph v).mdifferentiableAt (by simp))

omit [ConnectedSpace S.carrier] in
/-- A function on an embedded plane that is constant outside a disc, spread over the surface. -/
private theorem continuousAt_extend {Z : Type} [TopologicalSpace Z] {e : ℂ → S.carrier}
    (he : IsOpenEmbedding e) {φ : ℂ → Z} {ψ : S.carrier → Z} {R : ℝ}
    (hout : ∀ z, R ≤ ‖z‖ → φ z = ψ (e z)) (hψ : Continuous ψ) {y : S.carrier}
    (hy : ∀ z, e z = y → ContinuousAt φ z) : ContinuousAt (extend e φ ψ) y := by
  by_cases hr : y ∈ range e
  · obtain ⟨z, rfl⟩ := hr
    rw [ContinuousAt, ← he.map_nhds_eq, tendsto_map'_iff,
      show extend e φ ψ ∘ e = φ from funext fun _ => he.injective.extend_apply _ _ _,
      he.injective.extend_apply]
    exact hy z rfl
  · have hK : IsClosed (e '' Metric.closedBall 0 R) :=
      ((isCompact_closedBall _ _).image he.continuous).isClosed
    refine hψ.continuousAt.congr (Filter.eventuallyEq_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)) fun u hu => ?_)
    by_cases hur : u ∈ range e
    · obtain ⟨z, rfl⟩ := hur
      rw [he.injective.extend_apply]
      exact (hout z (not_lt.1 fun h => hu ⟨z, mem_closedBall_zero_iff.2 h.le, rfl⟩)).symm
    · exact (extend_apply' _ _ _ hur).symm

/-- A circle round points inside it is homologically trivial off them. -/
private theorem loopHomologyClass_outer_eq_zero {n : ℕ} {p : Fin n → S.carrier} {e : ℂ → S.carrier}
    (he : IsOpenEmbedding e) {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) (hp : ∀ i, e (x i) = p i)
    (a : C(Circle, ↥(range p)ᶜ)) (ha : ∀ w : Circle, (a w : S.carrier) = e w) :
    loopHomologyClass a = 0 := by
  let h : C(↥({0}ᶜ : Set ℂ), ↥({e 0}ᶜ : Set S.carrier)) :=
    ⟨fun z => ⟨e z, fun h => z.2 (he.injective h)⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let s : C(Circle, ↥({0}ᶜ : Set ℂ)) := ⟨fun w => ⟨(w : ℂ), w.coe_ne_zero⟩, by fun_prop⟩
  have hz : loopHomologyClass (h.comp s) = 0 := by
    have h0 := S.map_round_puncture_eq_zero he h (fun _ => rfl) (s 1)
      (abelianizedClass (curveClass s))
    refine (congrArg (hurewiczHom _) (Eq.trans ?_ h0)).trans (map_zero _)
    simp only [AbelianizedFundamentalGroup.map, abelianizedClass, curveClass]
    induction (FundamentalGroup.fromPath ⟦circlePath⟧) using Quotient.inductionOn
    rfl
  -- the rest of the surface is pushed out of the open disc
  let push : ℂ → S.carrier := fun z => e ((max 1 ‖z‖⁻¹ : ℝ) * z)
  have hpush : ∀ z, 1 ≤ ‖z‖ → push z = e z := fun z hz => by
    simp [push, max_eq_left (inv_le_one_of_one_le₀ hz)]
  have hnorm : ∀ z : ℂ, z ≠ 0 → 1 ≤ ‖((max 1 ‖z‖⁻¹ : ℝ) : ℂ) * z‖ := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
    calc (1 : ℝ) = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)).symm
      _ ≤ max 1 ‖z‖⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
  let G : C(↥({e 0}ᶜ : Set S.carrier), ↥(range p)ᶜ) :=
    ⟨fun y => ⟨extend e push id y, fun ⟨i, hi⟩ => by
      by_cases hr : (y : S.carrier) ∈ range e
      · obtain ⟨z, hz⟩ := hr
        rw [← hz, he.injective.extend_apply, ← hp i] at hi
        have h1 := hnorm z fun h0 => y.2 (by rw [← hz, h0]; rfl)
        rw [← he.injective hi, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith [hx i]
      · rw [extend_apply' _ _ _ hr, id_eq, ← hp i] at hi
        exact hr ⟨_, hi⟩⟩,
    (continuous_iff_continuousAt.2 fun y => (continuousAt_extend he hpush continuous_id
      fun z hz => (he.continuous.continuousAt.comp (((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.max ((continuous_norm.continuousAt).inv₀
          (norm_ne_zero_iff.2 fun h0 => y.2 (by rw [← hz, h0]; rfl))))).mul
        continuousAt_id)))).comp continuous_subtype_val.continuousAt).subtype_mk _⟩
  have := congrArg (singularHomologyMap 1 G) hz
  rw [map_zero, singularHomologyMap_loopHomologyClass] at this
  rw [← this]
  refine congrArg loopHomologyClass (ContinuousMap.ext fun w => Subtype.ext ?_)
  show _ = extend e push id (e w)
  rw [he.injective.extend_apply, hpush _ (Circle.norm_coe w).ge, ha]

omit [ConnectedSpace S.carrier] in
/-- A small circle round one of two points, off all the others, is not homologically trivial. -/
private theorem loopHomologyClass_small_ne_zero {n : ℕ} {p : Fin n → S.carrier} {e : ℂ → S.carrier}
    (he : IsOpenEmbedding e) {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) (hp : ∀ i, e (x i) = p i)
    {i j : Fin n} {η : ℝ} (hη : 0 < η) (hi : |x i| + η < 1) (hij : η < |x i - x j|)
    (b : C(Circle, ↥(range p)ᶜ)) (hb : ∀ w : Circle, (b w : S.carrier) = e (x i + η * w)) :
    loopHomologyClass b ≠ 0 := by
  let χ : ℂ → ℂ := fun z =>
    1 + ((max 0 (min 1 (2 - ‖z‖)) : ℝ) : ℂ) * (((x j : ℂ) - x i) / (z - x j))
  have hout : ∀ z, (2 : ℝ) ≤ ‖z‖ → χ z = (fun _ => (1 : ℂ)) (e z) := fun z hz => by
    simp [χ, max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hz))]
  have hzero : ∀ z, z ≠ (x j : ℂ) → χ z = 0 → z = x i := fun z hzj hz => by
    have hd : z - (x j : ℂ) ≠ 0 := sub_ne_zero.2 hzj
    simp only [χ] at hz
    generalize hc : max 0 (min 1 (2 - ‖z‖)) = c at hz
    field_simp at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp at hre him
    -- the zero is real, so inside the unit disc
    have hzim : z.im = 0 := by linarith
    have hc0 : 0 ≤ c := hc ▸ le_max_left _ _
    have hc1 : c ≤ 1 := hc ▸ max_le zero_le_one (min_le_left _ _)
    have hzn : ‖z‖ ≤ 1 := by
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzim]), Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;>
        nlinarith [(abs_lt.1 (hx i)).1, (abs_lt.1 (hx i)).2, (abs_lt.1 (hx j)).1,
          (abs_lt.1 (hx j)).2]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one] at hc
    subst hc
    exact Complex.ext (by simp; linarith) (by simp [hzim])
  let F : C(↥(range p)ᶜ, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨extend e χ (fun _ => 1) y, fun h => by
      by_cases hr : (y : S.carrier) ∈ range e
      · obtain ⟨z, hz⟩ := hr
        rw [← hz, he.injective.extend_apply] at h
        refine y.2 ⟨i, ?_⟩
        rw [← hp i, ← hz, hzero z (fun h' => y.2 ⟨j, by rw [← hp j, ← hz, h']⟩) h]
      · simp [extend_apply' _ _ _ hr] at h⟩,
    (continuous_iff_continuousAt.2 fun y => (continuousAt_extend he hout continuous_const
      fun z hz => continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.max (continuousAt_const.min
          (continuousAt_const.sub continuous_norm.continuousAt)))).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.2 fun h' => y.2 ⟨j, by rw [← hp j, ← hz]; exact congrArg e h'.symm⟩)))).comp
        continuous_subtype_val.continuousAt).subtype_mk _⟩
  have hd : x i - x j ≠ 0 := fun h => by rw [h, abs_zero] at hij; linarith
  -- the logarithm along the circle
  let u : I → ℂ := fun t => 1 + (η / (x i - x j) : ℝ) * (Circle.exp (2 * π * t) : ℂ)
  have hu : ∀ t, u t ∈ Complex.slitPlane := fun t => Complex.mem_slitPlane_iff.2 (Or.inl (by
    have h1 : |η / (x i - x j)| < 1 := by
      rw [abs_div, abs_of_pos hη, div_lt_one (abs_pos.2 hd)]
      exact hij
    have h2 := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
    have h3 : |η / (x i - x j) * Real.cos (2 * π * t)| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 h2)).trans_lt h1
    simp only [u, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    linarith [(abs_lt.1 h3).1]))
  let L : C(I, ℂ) := ⟨fun t => Complex.log ((η / (x i - x j) : ℝ) : ℂ) +
      (2 * π * t : ℝ) * Complex.I - Complex.log (u t),
    (continuous_const.add (by fun_prop)).sub (Continuous.clog (by fun_prop) hu)⟩
  refine loopCycleClass_ne_zero_of_increase F
    ((circlePath.map b.continuous) : Path (b 1) (b 1)) L (fun t => ?_) ?_
  · show Complex.exp _ = extend e χ (fun _ => (1 : ℂ)) (b (Circle.exp (2 * π * t)))
    have hdc : (x i : ℂ) - x j ≠ 0 :=
      sub_ne_zero.2 fun h => hd (sub_eq_zero.2 (by exact_mod_cast h))
    have hut := Complex.slitPlane_ne_zero (hu t)
    rw [hb, he.injective.extend_apply, ContinuousMap.coe_mk, Complex.exp_sub, Complex.exp_add,
      Complex.exp_log (Complex.ofReal_ne_zero.2 (div_ne_zero hη.ne' hd)), Complex.exp_log hut,
      ← Circle.coe_exp]
    have hn : ‖(x i : ℂ) + η * (Circle.exp (2 * π * t) : ℂ)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hη.le, mul_one]
      linarith
    simp only [χ, u] at hn hut ⊢
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    generalize (Circle.exp (2 * π * t) : ℂ) = w at hn hut ⊢
    push_cast at hut ⊢
    rw [show 1 + (η : ℂ) / (x i - x j) * w = (x i - x j + η * w) / (x i - x j) by
      field_simp] at hut ⊢
    have hne : (x i : ℂ) - x j + η * w ≠ 0 := (div_ne_zero_iff.1 hut).1
    rw [show (x i : ℂ) + η * w - x j = x i - x j + η * w by ring]
    field_simp
    ring
  · have hu01 : u 1 = u 0 := by simp [u]
    show L 1 ≠ L 0
    simp [L, hu01, Real.pi_ne_zero, Complex.I_ne_zero]

/-- Finitely many points of a connected closed surface have meridians with sum zero in the first
homology of their complement, none of them zero if there are at least two points. -/
theorem exists_pointMeridians {n : ℕ} (p : Fin n → S.carrier) (hp : Injective p) :
    ∃ μ : Fin n → C(Circle, ↥(range p)ᶜ), (∀ i, IsPointMeridian S (range p) (p i) (μ i)) ∧
      ∑ i, loopHomologyClass (μ i) = 0 ∧ (2 ≤ n → ∀ i, loopHomologyClass (μ i) ≠ 0) := by
  obtain ⟨E, x, hE, hEi, hEo, hx, hEp⟩ := exists_axisPlane p
  set e : ℂ → S.carrier := E ∘ coord
  have he : IsOpenEmbedding e :=
    (hE.isLocalHomeomorph.isOpenEmbedding_of_injective hEi).comp
      coord.toHomeomorph.isOpenEmbedding
  have hep : ∀ i, e (x i) = p i := fun i => by
    rw [← hEp i]
    exact congrArg E (by simp [coord_apply])
  have hxi : Injective x := fun i j h => hp (by rw [← hep i, ← hep j, h])
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, (∀ i, |x i| + δ < 1) ∧
      ∀ i j, i ≠ j → δ < |x i - x j| := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ (∀ i, |x i| + δ < 1) ∧
        ∀ i j, i ≠ j → δ < |x i - x j| :=
      eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_all.2 fun i => ((eventually_lt_nhds (sub_pos.2 (hx i))).mono
          fun δ h => by linarith)).and (eventually_all.2 fun i => eventually_all.2 fun j => by
            rcases eq_or_ne i j with rfl | hij
            · simp
            · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hxi.ne hij)))).mono
                fun δ h _ => h)))
    obtain ⟨δ, hδ⟩ := h.exists
    exact ⟨δ, hδ⟩
  set η : ℝ := δ * (√2)⁻¹
  have hη : 0 < η := by positivity
  have hηδ : η ≤ δ := mul_le_of_le_one_right hδ.le
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))
  let φ : Fin n → E2 → S.carrier := fun i v => E (!₂[x i, 0] + squeeze δ v)
  have hmem : ∀ i v, φ i v ∈ range p ↔ v = 0 := fun i v => by
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, by simp [φ, h, squeeze_apply, hEp]⟩⟩
    have h1 : !₂[x j, 0] = !₂[x i, 0] + squeeze δ v := hEi ((hEp j).trans hj)
    have h2 : (squeeze δ v) 0 = x j - x i := by
      have := congr($h1 0)
      simp at this
      linarith
    have h3 : (squeeze δ v) 1 = 0 := by
      have := congr($h1 1)
      simpa using this.symm
    rcases eq_or_ne i j with rfl | hij
    · refine (squeeze_eq_zero_iff hδ.ne').1 ?_
      ext k
      fin_cases k <;> simp [h2, h3]
    · have h4 := (PiLp.norm_apply_le (squeeze δ v) 0).trans_lt
        (mem_ball_zero_iff.1 (squeeze_mem_ball hδ v))
      rw [h2, Real.norm_eq_abs, abs_sub_comm] at h4
      exact absurd h4 (not_lt.2 (hδ2 i j hij).le)
  have hcirc : ∀ i (w : Circle), φ i (circleVector w) = e (x i + η * w) := fun i w => by
    show E _ = E (coord _)
    rw [coord_add_circleVector, squeeze_apply, norm_circleVector]
    congr 3
    norm_num [η]
  have hcont : ∀ i, Continuous (φ i) := fun i => hE.contMDiff.continuous.comp
    (continuous_const.add (isLocalDiffeomorph_squeeze hδ.ne').contMDiff.continuous)
  let μ : Fin n → C(Circle, ↥(range p)ᶜ) := fun i =>
    ⟨fun w => ⟨φ i (circleVector w), fun h => circleVector_ne_zero w ((hmem i _).1 h)⟩,
      ((hcont i).comp continuous_circleVector).subtype_mk _⟩
  refine ⟨μ, fun i => ?_, ?_, fun hn i => ?_⟩
  · let T : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 :=
      { toEquiv := Equiv.addLeft (!₂[x i, 0] : E2)
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    have hT : ∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun u : E2 => !₂[x i, 0] + u) v := fun v =>
      T.isLocalDiffeomorph v
    refine ⟨φ i, fun v => ((isLocalDiffeomorph_squeeze hδ.ne' v).comp _ _ (hT _)).comp
      (K := 𝓡 2) (P := S.carrier) (hE _), fun v v' h => ?_, fun v => ?_, hmem i,
      by simp [φ, squeeze_apply, hEp], fun w => rfl⟩
    · exact injective_squeeze hδ.ne' (add_left_cancel (hEi h))
    · refine PreservesOrientationAt.comp (g := E) (f := fun u => !₂[x i, 0] + squeeze δ u)
        (hEo _) ?_ ((hE _).mdifferentiableAt (by simp))
        (((isLocalDiffeomorph_squeeze hδ.ne' v).comp _ _ (hT _)).mdifferentiableAt (by simp))
      refine PreservesOrientationAt.comp (g := fun u : E2 => !₂[x i, 0] + u) (f := squeeze δ)
        ?_ (isOrientationPreserving_squeeze hδ v) ((hT _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_squeeze hδ.ne' v).mdifferentiableAt (by simp))
      show PreservesOrientation (differential (𝓡 2) (𝓡 2) _ _).toLinearMap
        (euclideanOrientation 2) (euclideanOrientation 2)
      rw [mfderiv_const_add]
      exact preservesOrientation_id _
  · obtain ⟨a, ha⟩ : ∃ a : C(Circle, ↥(range p)ᶜ), ∀ w : Circle, (a w : S.carrier) = e w :=
      ⟨⟨fun w => ⟨e w, fun ⟨i, hi⟩ => by
        have h := congrArg (‖·‖) (he.injective ((hep i).trans hi))
        simp only [Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe] at h
        linarith [hx i]⟩, (he.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩
    rw [← loopHomologyClass_outer_eq_zero he hx hep a ha]
    refine (loopHomologyClass_unitCircle_eq_sum x (show (1 : ℝ) ^ 2 = 1 by norm_num) hη
      (fun i => by linarith [hδ1 i]) (fun i j hij => by linarith [hδ2 i j hij])
      (f := e) he.continuous.continuousOn (fun w _ hw => ?_) a (fun t => ?_) μ fun j t => ?_).symm
    · rintro ⟨i, hi⟩
      exact hw i (he.injective (hi.symm.trans (hep i).symm))
    · rw [ha]
      refine congrArg e (Complex.ext ?_ ?_) <;> simp [Circle.coe_exp, Complex.exp_re,
        Complex.exp_im]
    · show φ j (circleVector _) = _
      rw [hcirc]
      refine congrArg e (Complex.ext ?_ ?_) <;> simp [Circle.coe_exp, Complex.exp_re,
        Complex.exp_im]
  · obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
    exact loopHomologyClass_small_ne_zero he hx hep hη (by linarith [hδ1 i])
      (hηδ.trans_lt (hδ2 i j hj.symm)) (μ i) fun w => hcirc i w

end Canon

end
