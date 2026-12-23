import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.DiscreteSubset

open Set Filter Topology
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace VassilievWidening

/-- The point `(p₀, p₁, h)` of `ℝ³` over the plane point `p` at height `h`. -/
noncomputable def spaceMap : (ℝ × ℝ) × ℝ →L[ℝ] ℝ³ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).smulRight
      (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).smulRight
      (EuclideanSpace.single 1 1) +
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (EuclideanSpace.single 2 1)

/-- The first coordinate of `spaceMap`. -/
theorem spaceMap_apply_zero (v : (ℝ × ℝ) × ℝ) : spaceMap v 0 = v.1.1 := by
  simp only [Fin.isValue, spaceMap, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq,
    zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, Fin.reduceEq]

/-- The second coordinate of `spaceMap`. -/
theorem spaceMap_apply_one (v : (ℝ × ℝ) × ℝ) : spaceMap v 1 = v.1.2 := by
  simp only [Fin.isValue, spaceMap, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.add_apply, PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
    smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one, zero_add, Fin.reduceEq, add_zero]

/-- The third coordinate (the height) of `spaceMap`. -/
theorem spaceMap_apply_two (v : (ℝ × ℝ) × ℝ) : spaceMap v 2 = v.2 := by
  simp only [Fin.isValue, spaceMap, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.add_apply, PiLp.smul_apply, ne_eq, Fin.reduceEq, not_false_eq_true, PiLp.single_eq_of_ne,
    smul_eq_mul, mul_zero, add_zero, PiLp.single_eq_same, mul_one, zero_add]

/-- The projection `ℝ³ → ℝ²` forgetting the height. -/
noncomputable def planeMap : ℝ³ →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- `planeMap` undoes `spaceMap` on the plane. -/
theorem planeMap_spaceMap (v : (ℝ × ℝ) × ℝ) : planeMap (spaceMap v) = v.1 := by
  ext
  · simp only [planeMap, Fin.isValue, ContinuousLinearMap.prod_apply, PiLp.proj_apply,
      spaceMap_apply_zero]
  · simp only [planeMap, Fin.isValue, ContinuousLinearMap.prod_apply, PiLp.proj_apply,
      spaceMap_apply_one]

/-- The smoothness order `∞` is not `0`. -/
theorem smoothOrder_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]

/-- The knot `z ↦ (γ z, h z)` over the diagram `D` at the height `h`; `h` tells the two
branches of every crossing apart. -/
noncomputable def liftKnot (D : KnotDiagram) (h : Circle → ℝ)
    (hh : ContDiff ℝ ∞ fun t => h (Circle.exp t))
    (hinj : ∀ z w, z ≠ w → D.toFun z = D.toFun w → h z ≠ h w) : ParametrizedKnot where
  toFun z := spaceMap (D.toFun z, h z)
  injective' z w e := by
    by_contra hne
    have e1 : D.toFun z = D.toFun w := by
      simpa only [planeMap_spaceMap] using congrArg planeMap e
    have e2 : h z = h w := by
      simpa only [spaceMap_apply_two] using congrArg (· 2) e
    exact hinj z w hne e1 e2
  contDiff' := spaceMap.contDiff.comp (D.contDiff'.prodMk hh)
  deriv_ne_zero' t he := by
    have hd : DifferentiableAt ℝ
        (fun t => spaceMap (D.toFun (Circle.exp t), h (Circle.exp t))) t :=
      ((spaceMap.contDiff.comp (D.contDiff'.prodMk hh)).differentiable smoothOrder_ne_zero) t
    have h1 : deriv (fun t => planeMap (spaceMap (D.toFun (Circle.exp t), h (Circle.exp t)))) t =
        planeMap (deriv (fun t => spaceMap (D.toFun (Circle.exp t), h (Circle.exp t))) t) :=
      (planeMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    simp only [planeMap_spaceMap] at h1
    rw [show deriv (fun t => spaceMap (D.toFun (Circle.exp t), h (Circle.exp t))) t = 0 from he,
      map_zero] at h1
    exact D.deriv_ne_zero' t h1

/-- The value of `liftKnot`. -/
theorem liftKnot_apply (D : KnotDiagram) (h : Circle → ℝ)
    (hh : ContDiff ℝ ∞ fun t => h (Circle.exp t))
    (hinj : ∀ z w, z ≠ w → D.toFun z = D.toFun w → h z ≠ h w) (z : Circle) :
    liftKnot D h hh hinj z = spaceMap (D.toFun z, h z) :=
  rfl

/-- A knot whose projection is the curve of `D` is the lift of `D` at its own height. -/
theorem liftKnot_eq (D : KnotDiagram) (h : Circle → ℝ)
    (hh : ContDiff ℝ ∞ fun t => h (Circle.exp t))
    (hinj : ∀ z w, z ≠ w → D.toFun z = D.toFun w → h z ≠ h w) {k : ParametrizedKnot}
    (hk : ∀ z, (k z 0, k z 1) = D.toFun z) (hk2 : ∀ z, h z = k z 2) :
    liftKnot D h hh hinj = k := by
  apply DFunLike.ext
  intro z
  ext i
  rw [liftKnot_apply]
  fin_cases i
  · simp only [Fin.zero_eta, spaceMap_apply_zero, ← hk z]
  · simp only [Fin.mk_one, spaceMap_apply_one, ← hk z]
  · simp only [Fin.reduceFinMk, spaceMap_apply_two, hk2 z]

/-- The lift of `D` at a height that puts each over branch higher is a knot with diagram `D`. -/
theorem isDiagramOf_liftKnot (D : KnotDiagram) (h : Circle → ℝ)
    (hh : ContDiff ℝ ∞ fun t => h (Circle.exp t))
    (hinj : ∀ z w, z ≠ w → D.toFun z = D.toFun w → h z ≠ h w)
    (hover : ∀ z ∈ D.over, ∀ w, w ≠ z → D.toFun w = D.toFun z → h w < h z) :
    D.IsDiagramOf (KnotType.mk (liftKnot D h hh hinj)) := by
  refine ⟨_, rfl, fun z => ?_, fun z hz w hw e => ?_⟩
  · rw [liftKnot_apply, spaceMap_apply_zero, spaceMap_apply_one]
  · rw [liftKnot_apply, liftKnot_apply, spaceMap_apply_two, spaceMap_apply_two]
    exact hover z hz w hw e

/-- The height of a knot is smooth along the circle. -/
theorem contDiff_height (k : ParametrizedKnot) :
    ContDiff ℝ ∞ fun t => k (Circle.exp t) 2 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp k.contDiff'
  exact h

/-- Two knots with diagram `D` have the same knot type: the straight-line family of their
heights is an isotopy. -/
theorem knotType_eq_of_isDiagramOf {D : KnotDiagram} {K₁ K₂ : KnotType}
    (h₁ : D.IsDiagramOf K₁) (h₂ : D.IsDiagramOf K₂) : K₁ = K₂ := by
  obtain ⟨k₁, rfl, hk₁, ho₁⟩ := h₁
  obtain ⟨k₂, rfl, hk₂, ho₂⟩ := h₂
  let c : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hc0 : ∀ u, 0 ≤ c u := fun u => le_max_left _ _
  have hc1 : ∀ u, c u ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  let H : ℝ → Circle → ℝ := fun u z => (1 - c u) * k₁ z 2 + c u * k₂ z 2
  have hH : ∀ u, ContDiff ℝ ∞ fun t => H u (Circle.exp t) := fun u =>
    (contDiff_const.mul (contDiff_height k₁)).add (contDiff_const.mul (contDiff_height k₂))
  have hlt : ∀ u z w, z ∈ D.over → w ≠ z → D.toFun w = D.toFun z → H u w < H u z := by
    intro u z w hz hwz e
    have a1 := sub_pos.2 (ho₁ z hz w hwz e)
    have a2 := sub_pos.2 (ho₂ z hz w hwz e)
    have key : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - c u) * x + c u * y := by
      intro x y hx hy
      rcases le_total x y with hxy | hxy
      · nlinarith [mul_le_mul_of_nonneg_left hxy (hc0 u)]
      · nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 (hc1 u))]
    have hk := key _ _ a1 a2
    have hd : H u z - H u w = (1 - c u) * (k₁ z 2 - k₁ w 2) + c u * (k₂ z 2 - k₂ w 2) := by
      simp only [H]
      ring
    linarith
  have hHinj : ∀ u z w, z ≠ w → D.toFun z = D.toFun w → H u z ≠ H u w := by
    intro u z w hzw e
    by_cases hz : z ∈ D.over
    · exact (hlt u z w hz hzw.symm e.symm).ne'
    · have hw : w ∈ D.over := by
        by_contra hw
        exact hz ((D.over_iff' z w hzw e).2 hw)
      exact (hlt u w z hw hzw e).ne
  let F : ℝ → ParametrizedKnot := fun u => liftKnot D (H u) (hH u) (hHinj u)
  have hF0 : F 0 = k₁ := liftKnot_eq D _ _ _ hk₁ fun z => by
    simp only [Fin.isValue, zero_le_one, inf_of_le_right, max_self, sub_zero, one_mul, zero_mul,
      add_zero, H, c]
  have hF1 : F 1 = k₂ := liftKnot_eq D _ _ _ hk₂ fun z => by
    simp only [Fin.isValue, min_self, zero_le_one, sup_of_le_right, sub_self, zero_mul, one_mul,
      zero_add, H, c]
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => spaceMap (D.toFun (Circle.exp p.2),
      (1 - p.1) * k₁ (Circle.exp p.2) 2 + p.1 * k₂ (Circle.exp p.2) 2) :=
    spaceMap.contDiff.comp ((D.contDiff'.comp contDiff_snd).prodMk
      (((contDiff_const.sub contDiff_fst).mul ((contDiff_height k₁).comp contDiff_snd)).add
        (contDiff_fst.mul ((contDiff_height k₂).comp contDiff_snd))))
  have hiso : k₁.Isotopic k₂ := by
    refine ⟨⟨Icc 0 1, F, ⟨ordConnected_Icc, ?_⟩, 0, ⟨le_rfl, zero_le_one⟩, hF0⟩, 1,
      ⟨zero_le_one, le_rfl⟩, hF1⟩
    refine hG.contDiffOn.congr fun p hp => ?_
    have hcp : c p.1 = p.1 := by
      simp only [c]
      rw [min_eq_right hp.1.2, max_eq_right hp.1.1]
    simp only [F, liftKnot_apply, H, hcp]
  exact Quot.sound ⟨k₁, k₂, rfl, rfl, hiso⟩

/-- An immersion of the circle is injective near every parameter. -/
theorem exists_injOn_ball (D : KnotDiagram) (t₀ : ℝ) :
    ∃ δ > 0, InjOn (fun t => D.toFun (Circle.exp t)) (Metric.ball t₀ δ) := by
  set f : ℝ → ℝ × ℝ := fun t => D.toFun (Circle.exp t) with hf_def
  have hf : ContDiff ℝ ∞ f := D.contDiff'
  have hv : deriv f t₀ ≠ 0 := D.deriv_ne_zero' t₀
  set v := deriv f t₀ with hv_def
  let ℓ : ℝ × ℝ →L[ℝ] ℝ :=
    v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : ∀ x, ℓ x = v.1 * x.1 + v.2 * x.2 := fun x => by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.coe_snd', ℓ]
  have hdiff : Differentiable ℝ f := hf.differentiable smoothOrder_ne_zero
  have hcont : Continuous (deriv f) :=
    hf.continuous_deriv (by simp only [WithTop.one_le_coe, le_top])
  have hderiv : ∀ t, HasDerivAt (fun t => ℓ (f t)) (ℓ (deriv f t)) t :=
    fun t => ℓ.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  have hpos : 0 < ℓ (deriv f t₀) := by
    rw [hℓ, ← hv_def]
    have h2 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    rcases h2 with h | h
    · have := mul_self_pos.2 h
      nlinarith [mul_self_nonneg v.2]
    · have := mul_self_pos.2 h
      nlinarith [mul_self_nonneg v.1]
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < ℓ (deriv f t) :=
    ((ℓ.continuous.comp hcont).tendsto t₀).eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmono : StrictMonoOn (fun t => ℓ (f t)) (Metric.ball t₀ δ) := by
    apply strictMonoOn_of_deriv_pos (convex_ball t₀ δ)
    · exact (ℓ.continuous.comp hf.continuous).continuousOn
    · intro t ht
      rw [Metric.isOpen_ball.interior_eq] at ht
      rw [(hderiv t).deriv]
      exact hball t ht
  refine ⟨δ, hδ, fun s hs t ht e => hmono.injOn hs ht ?_⟩
  simp only [e]

/-- A transversal crossing is isolated: near a crossing pair of parameters `(s₀, t₀)` no other
pair has the same image. -/
theorem eventually_ne_of_crossing (D : KnotDiagram) {s₀ t₀ : ℝ}
    (hne : Circle.exp s₀ ≠ Circle.exp t₀)
    (he : D.toFun (Circle.exp s₀) = D.toFun (Circle.exp t₀)) :
    ∀ᶠ p in 𝓝[≠] (s₀, t₀), D.toFun (Circle.exp p.1) - D.toFun (Circle.exp p.2) ≠ 0 := by
  set f : ℝ → ℝ × ℝ := fun t => D.toFun (Circle.exp t) with hf_def
  have hf : ContDiff ℝ ∞ f := D.contDiff'
  have hdiff : Differentiable ℝ f := hf.differentiable smoothOrder_ne_zero
  have hdet : (deriv f s₀).1 * (deriv f t₀).2 - (deriv f s₀).2 * (deriv f t₀).1 ≠ 0 :=
    D.transversal' s₀ t₀ hne he
  set a := deriv f s₀
  set b := deriv f t₀
  let F' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight a).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      ((1 : ℝ →L[ℝ] ℝ).smulRight b).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hF'apply : ∀ x : ℝ × ℝ, F' x = x.1 • a - x.2 • b := fun x => by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, ContinuousLinearMap.coe_snd', F']
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => f p.1)
      (((1 : ℝ →L[ℝ] ℝ).smulRight a).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s₀, t₀) := by
    have h := (hdiff s₀).hasDerivAt.hasFDerivAt.comp (s₀, t₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (s₀, t₀)))
    exact h
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => f p.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight b).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s₀, t₀) := by
    have h := (hdiff t₀).hasDerivAt.hasFDerivAt.comp (s₀, t₀)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (s₀, t₀)))
    exact h
  have hF : HasFDerivAt (fun p : ℝ × ℝ => f p.1 - f p.2) F' (s₀, t₀) := h1.sub h2
  have hker : ∀ x, F' x = 0 → x = 0 := by
    intro x hx
    rw [hF'apply] at hx
    have e1 : x.1 * a.1 - x.2 * b.1 = 0 := by
      simpa only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] using
        congrArg Prod.fst hx
    have e2 : x.1 * a.2 - x.2 * b.2 = 0 := by
      simpa only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] using
        congrArg Prod.snd hx
    have m1 : x.1 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination b.2 * e1 - b.1 * e2
    have m2 : x.2 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination a.2 * e1 - a.1 * e2
    exact Prod.ext ((mul_eq_zero.1 m1).resolve_right hdet) ((mul_eq_zero.1 m2).resolve_right hdet)
  have hinj : Function.Injective (F' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    intro x y hxy
    have : F' (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (hker _ this)
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz _).1 hinj
  exact hF.eventually_ne ⟨K, hK⟩

/-- The crossing pairs of parameters of `D`: `(z, w)` with `z ≠ w` and the same image. -/
def crossingPairs (D : KnotDiagram) : Set (Circle × Circle) :=
  {p | p.1 ≠ p.2 ∧ D.toFun p.1 = D.toFun p.2}

/-- Neighbourhoods of a pair of points of the circle are images of neighbourhoods in `ℝ²`. -/
theorem map_nhds_exp_prod (s t : ℝ) :
    Filter.map (fun q : ℝ × ℝ => (Circle.exp q.1, Circle.exp q.2)) (𝓝 (s, t)) =
      𝓝 (Circle.exp s, Circle.exp t) := by
  rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq,
    isLocalHomeomorph_circleExp.map_nhds_eq, isLocalHomeomorph_circleExp.map_nhds_eq]

/-- The crossing pairs form a closed set: near the diagonal there are none. -/
theorem isClosed_crossingPairs (D : KnotDiagram) : IsClosed (crossingPairs D) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨z, w⟩ hp
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  by_cases hzw : Circle.exp s = w
  · subst hzw
    rw [← map_nhds_exp_prod s s, Filter.mem_map]
    obtain ⟨δ, hδ, hinj⟩ := exists_injOn_ball D s
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds s hδ) (Metric.ball_mem_nhds s hδ)]
      with q hq hC
    exact hC.1 (congrArg Circle.exp (hinj hq.1 hq.2 hC.2))
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    have he : D.toFun (Circle.exp s) ≠ D.toFun (Circle.exp t) := fun e => hp ⟨hzw, e⟩
    rw [← map_nhds_exp_prod s t, Filter.mem_map]
    have hcont : Continuous fun t => D.toFun (Circle.exp t) := D.contDiff'.continuous
    have hopen : IsOpen {q : ℝ × ℝ | D.toFun (Circle.exp q.1) ≠ D.toFun (Circle.exp q.2)} :=
      isOpen_ne_fun (hcont.comp continuous_fst) (hcont.comp continuous_snd)
    filter_upwards [hopen.mem_nhds he] with q hq hC
    exact hq hC.2

/-- Every crossing pair is isolated among the crossing pairs. -/
theorem isDiscrete_crossingPairs (D : KnotDiagram) : IsDiscrete (crossingPairs D) := by
  rw [isDiscrete_iff_nhdsNE]
  rintro ⟨z, w⟩ ⟨hzw, he⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [Filter.inf_principal_eq_bot, mem_nhdsWithin_iff_eventually, ← map_nhds_exp_prod s t,
    Filter.eventually_map]
  have hiso := eventually_nhdsWithin_iff.1 (eventually_ne_of_crossing D hzw he)
  filter_upwards [hiso] with q hq hne hC
  apply hq (fun hq' => hne ?_) (sub_eq_zero.2 hC.2)
  rw [show q = (s, t) from hq']
  rfl

/-- A knot diagram has finitely many crossing pairs. -/
theorem finite_crossingPairs (D : KnotDiagram) : (crossingPairs D).Finite :=
  (isClosed_crossingPairs D).isCompact.finite (isDiscrete_crossingPairs D)

/-- A smooth height on the circle that puts every over branch above its under branch. -/
theorem exists_height (D : KnotDiagram) : ∃ h : Circle → ℝ,
    ContDiff ℝ ∞ (fun t => h (Circle.exp t)) ∧
      ∀ z ∈ D.over, ∀ w, w ≠ z → D.toFun w = D.toFun z → h w < h z := by
  have hP : {z | ∃ w, w ≠ z ∧ D.toFun w = D.toFun z}.Finite :=
    ((finite_crossingPairs D).image Prod.fst).subset fun z ⟨w, hw, e⟩ =>
      ⟨(z, w), ⟨hw.symm, e.symm⟩, rfl⟩
  have hO : D.over.Finite := hP.subset fun z hz => D.over_subset' z hz
  set U := {w | ∃ z ∈ D.over, z ≠ w ∧ D.toFun z = D.toFun w} with hU_def
  have hU : U.Finite := hP.subset fun w ⟨z, _, hzw, e⟩ => ⟨z, hzw, e⟩
  have hOU : ∀ z ∈ D.over, z ∉ U := by
    rintro z hz ⟨z', hz', hne, e⟩
    exact (D.over_iff' z' z hne e).1 hz' hz
  have hr : ∀ z : Circle, ∃ r > 0, z ∈ D.over → ∀ u ∈ U, r ≤ dist (u : ℂ) (z : ℂ) := by
    intro z
    by_cases hz : z ∈ D.over
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU.isClosed.isOpen_compl z (hOU z hz)
      refine ⟨r, hr, fun _ u hu => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hball (show u ∈ Metric.ball z r from hlt) hu
    · exact ⟨1, one_pos, fun h => absurd h hz⟩
  choose r hrpos hrU using hr
  let b : ∀ z : Circle, ContDiffBump (z : ℂ) := fun z =>
    ⟨r z / 2, r z, half_pos (hrpos z), half_lt_self (hrpos z)⟩
  let h : Circle → ℝ := fun w => ∑ z ∈ hO.toFinset, b z (w : ℂ)
  have hexp : ContDiff ℝ ∞ fun t : ℝ => ((Circle.exp t : Circle) : ℂ) := by
    simp only [Circle.coe_exp]
    have h := Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff (n := ∞)).mul (contDiff_const (c := Complex.I)))
    exact h
  refine ⟨h, ContDiff.sum fun z _ => (b z).contDiff.comp hexp, fun z hz w hwz e => ?_⟩
  have hw : w ∈ U := ⟨z, hz, hwz.symm, e.symm⟩
  have h0 : h w = 0 := Finset.sum_eq_zero fun z' hz' =>
    (b z').zero_of_le_dist (hrU z' (hO.mem_toFinset.1 hz') w hw)
  have h1 : 1 ≤ h z := by
    have hb : b z (z : ℂ) = 1 :=
      (b z).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (hrpos z)).le)
    calc (1 : ℝ) = b z (z : ℂ) := hb.symm
      _ ≤ h z := Finset.single_le_sum (f := fun z' => b z' (z : ℂ)) (fun i _ => (b i).nonneg)
          (hO.mem_toFinset.2 hz)
  rw [h0]
  linarith

/-- Every knot diagram is the diagram of some knot type. -/
theorem exists_isDiagramOf (D : KnotDiagram) : ∃ K : KnotType, D.IsDiagramOf K := by
  obtain ⟨h, hh, hover⟩ := exists_height D
  have hinj : ∀ z w, z ≠ w → D.toFun z = D.toFun w → h z ≠ h w := by
    intro z w hzw e
    by_cases hz : z ∈ D.over
    · exact (hover z hz w hzw.symm e.symm).ne'
    · have hw : w ∈ D.over := by
        by_contra hw
        exact hz ((D.over_iff' z w hzw e).2 hw)
      exact (hover w hw z hzw e).ne
  exact ⟨_, isDiagramOf_liftKnot D h hh hinj hover⟩

end VassilievWidening

/-- Every knot diagram is the diagram of exactly one knot type: a knot whose projection is the
curve of `D` with each over branch higher exists, and any two such knots are isotopic.
Catalogue: qt-def-finite-difference-operator-for-knot-invariants. -/
theorem KnotDiagram.existsUnique_isDiagramOf (D : KnotDiagram) :
    ∃! K : KnotType, D.IsDiagramOf K := by
  obtain ⟨K, hK⟩ := VassilievWidening.exists_isDiagramOf D
  exact ⟨K, hK, fun K' hK' => VassilievWidening.knotType_eq_of_isDiagramOf hK' hK⟩
