import Canon.Lemmas.Links2.ManifoldSpace.Continuous
import Canon.Lemmas.Links2.ManifoldSpace.Gauss
import Canon.Published2.ManifoldSpace.Family
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Tests for continuous families of submanifolds

The continuous families with control of all derivatives are the continuous maps to the library's
space of submanifolds. A constant family is continuous exactly when its member is a submanifold
closed in the open set, and the smooth families of submanifolds, which submerse onto the parameters,
are continuous. The members that meet an open set, and those that miss a compact one, form open sets
of parameters. A point may run off to infinity; it may not vanish, appear, or run into another
point. Graphs that converge with their slopes but not with their curvature are a family of order `1`
and not of order `2`.
-/

namespace Published2.ManifoldSpace

namespace FamilySanity

open Set Filter HigherBord
open scoped ContDiff Topology

section General

variable {P V Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {U : Set V} {M : P → Set V}

/-- A constant family is continuous exactly when its member is a submanifold of `U` closed in
`U`: the points of the space are the library's closed submanifolds. -/
theorem isContinuousFamily_const_iff [Nonempty P] {M : Set V} :
    IsContinuousFamily n d U (fun _ : P => M) ↔
      M ⊆ U ∧ closure M ∩ U ⊆ M ∧ IsSubmanifold d M :=
  ManifoldSpace.isContinuousFamily_const_iff

/-- **The continuous maps to the library's space of submanifolds** of `U` are exactly the continuous
families with control of all derivatives. -/
theorem continuous_iff_isContinuousFamily [FiniteDimensional ℝ V] (hU : IsOpen U)
    {F : P → SubmanifoldSpace U d} : Continuous F ↔ IsContinuousFamily ⊤ d U fun p => (F p).1 :=
  ManifoldSpace.continuous_iff_isContinuousFamily hU

/-- The parameters whose member meets an open set form an open set. -/
theorem isOpen_setOf_inter_nonempty [FiniteDimensional ℝ V] (h : IsContinuousFamily n d U M)
    (hn : 1 ≤ n) {G : Set V} (hG : IsOpen G) : IsOpen {p | (M p ∩ G).Nonempty} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨_, hx, hxG⟩ =>
    h.eventually_inter_nonempty hn hx (hG.mem_nhds hxG)

/-- The parameters whose member misses a compact subset of `U` form an open set. -/
theorem isOpen_setOf_inter_eq_empty (h : IsContinuousFamily n d U M) {K : Set V}
    (hK : IsCompact K) (hKU : K ⊆ U) : IsOpen {p | M p ∩ K = ∅} :=
  isOpen_iff_mem_nhds.2 fun _ hp => h.eventually_inter_eq_empty hK hKU hp

/-- A family controlled to a higher order is a family of each lower order. -/
theorem isContinuousFamily_of_le {m : ℕ∞} (h : IsContinuousFamily n d U M) (hm : m ≤ n) :
    IsContinuousFamily m d U M := by
  refine ⟨h.subset, h.mem_of_mem_closure, fun p x hx => ?_⟩
  obtain ⟨c, f, hc, hf, hs, N, hN, hM, hk⟩ := h.exists_equation p x hx
  exact ⟨c, f, hc, hf, hs, N, hN, hM, fun k hkm => hk k (hkm.trans hm)⟩

/-- The smooth families are continuous of every order: a submanifold `W` of `B × V`, closed in
`B × U`, that submerses onto the space `B` of parameters. -/
theorem isContinuousFamily_of_isSubmersiveOnAt {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] {W : Set (B × V)}
    (hU : ∀ z ∈ W, z.2 ∈ U) (hcl : ∀ z ∈ closure W, z.2 ∈ U → z ∈ W)
    (hW : ∀ z ∈ W, IsSubmersiveOnAt (d + Module.finrank ℝ B) W (LinearMap.fst ℝ B V) ⊤ z) :
    IsContinuousFamily n d U fun p => {x | (p, x) ∈ W} := by
  refine isContinuousFamily_of_isFamilyEquation (fun p x hx => hU _ hx)
    (fun z hz hzU => hcl z hz hzU) fun p x hx => ?_
  obtain ⟨-, c, F, hc, hF, -, hsub⟩ := hW _ hx
  refine ⟨c, fun q y => F (q, y), ?_, isFamilyEquation_of_contDiff hF.1 ?_ ?_⟩
  · rw [Module.finrank_prod] at hc
    omega
  · have hd : fderiv ℝ (fun y => F (p, y)) x =
        (fderiv ℝ F (p, x)).comp (ContinuousLinearMap.inr ℝ B V) :=
      (((hF.1.differentiable (by simp)) (p, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right p x)).fderiv
    intro w
    obtain ⟨e, he⟩ := hF.2.1 w
    obtain ⟨e', he', h1⟩ := hsub e.1 trivial
    refine ⟨e.2 - e'.2, ?_⟩
    have h2 : (0, e.2 - e'.2) = e - e' := Prod.ext (sub_eq_zero.2 h1.symm).symm rfl
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h2, map_sub, he, he',
      sub_zero]
  · obtain ⟨O, hO, hxO, hMO⟩ := hF.2.2
    filter_upwards [hO.mem_nhds hxO] with z hz
    have h : z ∈ W ∩ O ↔ z ∈ F ⁻¹' {0} ∩ O := by rw [hMO]
    simpa [hz] using h

end General

/-! ### Points of the line -/

/-- A point may run off to infinity: `1 / t` vanishes at `t = 0`. -/
theorem isContinuousFamily_escape {n : ℕ∞} :
    IsContinuousFamily n 0 univ fun t : ℝ => {x : ℝ | t * x = 1} := by
  refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _) (fun z hz _ => ?_)
    fun t x hx => ⟨1, fun t x _ => t * x - 1, by simp,
      isFamilyEquation_of_contDiff (F := fun z _ => z.1 * z.2 - 1) (by fun_prop) ?_ ?_⟩
  · exact closure_minimal (fun _ hw => hw)
      (isClosed_eq (f := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) continuous_const) hz
  · have ht : t ≠ 0 := fun h => by simp [h] at hx
    have hd : HasFDerivAt (fun (y : ℝ) (_ : Fin 1) => t * y - 1)
        (ContinuousLinearMap.pi fun _ => t • ContinuousLinearMap.id ℝ ℝ) x :=
      hasFDerivAt_pi.2 fun _ => ((hasFDerivAt_id x).const_mul t).sub_const 1
    intro w
    refine ⟨t⁻¹ * w 0, ?_⟩
    rw [hd.fderiv]
    funext i
    simp [Subsingleton.elim i 0, mul_inv_cancel_left₀ ht]
  · exact Eventually.of_forall fun z => by simp [funext_iff, sub_eq_zero]

/-- A point may not vanish. -/
theorem not_isContinuousFamily_vanish :
    ¬ IsContinuousFamily 1 0 univ fun t : ℝ => {x : ℝ | x = 0 ∧ t ≤ 0} := by
  intro h
  have h1 := isOpen_setOf_inter_nonempty h le_rfl isOpen_univ
  have h2 : {t : ℝ | ({x : ℝ | x = 0 ∧ t ≤ 0} ∩ univ).Nonempty} = Iic 0 := by
    ext t
    exact ⟨fun ⟨_, hx, _⟩ => hx.2, fun ht => ⟨0, ⟨rfl, ht⟩, trivial⟩⟩
  rw [h2] at h1
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 h1 0 (mem_Iic.2 le_rfl)
  have h3 := hsub (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  rw [mem_Iic] at h3
  linarith

/-- A point may not appear. -/
theorem not_isContinuousFamily_appear {n : ℕ∞} :
    ¬ IsContinuousFamily n 0 univ fun t : ℝ => {x : ℝ | x = 0 ∧ 0 < t} := by
  intro h
  refine lt_irrefl (0 : ℝ) (h.mem_of_mem_closure (0, 0) ?_ trivial).2
  refine mem_closure_of_tendsto (f := fun t : ℝ => (t, (0 : ℝ))) (b := 𝓝[>] 0) ?_ ?_
  · exact (show Continuous fun t : ℝ => (t, (0 : ℝ)) by fun_prop).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨rfl, ht⟩

/-- Two points may not run into one another. -/
theorem not_isContinuousFamily_merge :
    ¬ IsContinuousFamily 1 0 univ fun t : ℝ => {x : ℝ | x = 0 ∨ x = t} := by
  intro h
  obtain ⟨c, f, hc, hf⟩ := h.exists_isFamilyEquation 0 0 (Or.inl rfl)
  obtain rfl : c = 1 := by simpa using hc
  have hne : fderiv ℝ (f 0) 0 ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hf.surjective fun _ => 1
    simpa [h0] using congrFun hv 0
  have hev := hf.eventually_mem_iff.and ((hf.continuousAt_fderiv le_rfl).eventually_ne hne)
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ x ∈ Icc (0 : ℝ) (ε / 2), dist (ε / 2, x) ((0 : ℝ), (0 : ℝ)) < ε := by
    intro x hx
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (by positivity),
      abs_of_nonneg hx.1]
    exact max_lt (by linarith) (by linarith [hx.2])
  have h0 : f (ε / 2) 0 = 0 :=
    (hsub (hmem 0 ⟨le_rfl, by positivity⟩)).1.1 (Or.inl rfl)
  have h1 : f (ε / 2) (ε / 2) = 0 :=
    (hsub (hmem (ε / 2) ⟨by positivity, le_rfl⟩)).1.1 (Or.inr rfl)
  have hd : Differentiable ℝ (f (ε / 2)) := (hf.contDiff _).differentiable (by simp)
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero (f := fun x => f (ε / 2) x 0)
    (show (0 : ℝ) < ε / 2 by positivity)
    ((continuous_apply 0).comp hd.continuous).continuousOn (by simp [h0, h1])
  refine (hsub (hmem x ⟨hx.1.le, hx.2.le⟩)).2 ?_
  have hd1 : HasDerivAt (f (ε / 2)) (fderiv ℝ (f (ε / 2)) x 1) x := (hd x).hasFDerivAt.hasDerivAt
  ext i
  rw [Subsingleton.elim i 0]
  simpa [((hasDerivAt_pi.1 hd1) 0).deriv] using hx0

/-! ### Graphs over the line -/

/-- The function `t² x² / (t² + x²)` of `x`, which is zero for `t = 0` and has second derivative `2`
at `0` otherwise. -/
private noncomputable def bend (t x : ℝ) : ℝ := t ^ 2 * x ^ 2 / (t ^ 2 + x ^ 2)

private noncomputable def bendDeriv (t x : ℝ) : ℝ := 2 * t ^ 4 * x / (t ^ 2 + x ^ 2) ^ 2

private theorem contDiff_bend (t : ℝ) : ContDiff ℝ ∞ (bend t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : bend 0 = fun _ => 0 := by
      funext x
      simp [bend]
    rw [h]
    exact contDiff_const
  · exact ContDiff.div (by fun_prop) (by fun_prop) fun x => by positivity

private theorem hasDerivAt_bend (t x : ℝ) : HasDerivAt (bend t) (bendDeriv t x) x := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : bend 0 = fun _ => 0 := by
      funext x
      simp [bend]
    rw [h]
    simpa [bendDeriv] using hasDerivAt_const x (0 : ℝ)
  · have h0 : t ^ 2 + x ^ 2 ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id x).pow 2).const_mul (t ^ 2)).div
      (((hasDerivAt_id x).pow 2).const_add (t ^ 2)) h0
    refine h1.congr_deriv ?_
    simp only [bendDeriv, Pi.pow_apply, id]
    field_simp
    ring

private theorem continuous_bend : Continuous fun z : ℝ × ℝ => bend z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z.1 ^ 2 + z.2 ^ 2 = 0
  · have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h0 : bend z.1 z.2 = 0 := by simp [bend, h2]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun w : ℝ × ℝ => w.2 ^ 2) (fun w => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold bend; positivity)]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      nlinarith [sq_nonneg (w.2 ^ 2)]
    · have : Continuous fun w : ℝ × ℝ => w.2 ^ 2 := by fun_prop
      simpa [h2] using this.tendsto z
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) hz

private theorem continuous_bendDeriv : Continuous fun z : ℝ × ℝ => bendDeriv z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z.1 ^ 2 + z.2 ^ 2 = 0
  · have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h0 : bendDeriv z.1 z.2 = 0 := by simp [bendDeriv, h2]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun w : ℝ × ℝ => 2 * |w.2|) (fun w => ?_) ?_
    · rw [bendDeriv, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * w.1 ^ 4 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 2 by positivity)]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      have h3 : w.1 ^ 4 ≤ (w.1 ^ 2 + w.2 ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (w.1 * w.2), sq_nonneg (w.2 ^ 2)]
      nlinarith [abs_nonneg w.2, mul_le_mul_of_nonneg_right h3 (abs_nonneg w.2)]
    · have : Continuous fun w : ℝ × ℝ => 2 * |w.2| := by fun_prop
      simpa [h2] using this.tendsto z
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hz)

/-- The graphs of the functions `t² x² / (t² + x²)` of `x` are a family of order `1`. -/
theorem isContinuousFamily_bend : IsContinuousFamily 1 1 univ
    fun t : ℝ => {z : ℝ × ℝ | z.2 = t ^ 2 * z.1 ^ 2 / (t ^ 2 + z.1 ^ 2)} := by
  have hc : Continuous fun w : ℝ × ℝ × ℝ => bend w.1 w.2.1 :=
    continuous_bend.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc' : Continuous fun w : ℝ × ℝ × ℝ => bendDeriv w.1 w.2.1 :=
    continuous_bendDeriv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hd : ∀ (t : ℝ) (z : ℝ × ℝ), HasFDerivAt (fun (z : ℝ × ℝ) (_ : Fin 1) => z.2 - bend t z.1)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ -
        bendDeriv t z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := fun t z =>
    hasFDerivAt_pi.2 fun _ => hasFDerivAt_snd.sub
      ((hasDerivAt_bend t z.1).comp_hasFDerivAt z hasFDerivAt_fst)
  refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _) (fun z hz _ => ?_)
    fun t x hx => ⟨1, fun t z _ => z.2 - bend t z.1, by simp,
      isFamilyEquation_one (fun t => ?_) ?_ ?_ ?_ ?_⟩
  · exact closure_minimal (fun _ hw => hw)
      (isClosed_eq (f := fun w : ℝ × ℝ × ℝ => w.2.2) (by fun_prop) hc) hz
  · exact contDiff_pi.2 fun _ => contDiff_snd.sub ((contDiff_bend t).comp contDiff_fst)
  · intro w
    refine ⟨(0, w 0), ?_⟩
    rw [(hd t x).fderiv]
    funext i
    simp [Subsingleton.elim i 0]
  · exact continuous_pi fun _ => (continuous_snd.comp continuous_snd).sub hc
  · refine continuous_clm_apply.2 fun v => continuous_pi fun _ => ?_
    simp_rw [fun w : ℝ × ℝ × ℝ => (hd w.1 w.2).fderiv]
    exact continuous_const.sub (hc'.mul continuous_const)
  · intro t z
    simp [funext_iff, sub_eq_zero, bend]

private theorem hasDerivAt_bendDeriv (t : ℝ) :
    HasDerivAt (bendDeriv t) (if t = 0 then 0 else 2) 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : bendDeriv 0 = fun _ => 0 := by
      funext x
      simp [bendDeriv]
    rw [h, if_pos rfl]
    exact hasDerivAt_const 0 0
  · have h0 : (t ^ 2 + (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by positivity
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * t ^ 4)).div
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add (t ^ 2)).pow 2) h0
    refine h1.congr_deriv ?_
    rw [if_neg ht]
    simp only [Pi.pow_apply, id]
    field_simp
    ring

/-- The first two derivatives, along the graph, of an equation of the graph. -/
private theorem fderiv_along_bend {f : ℝ × ℝ → Fin 1 → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (ht : ∀ᶠ x in 𝓝 (0 : ℝ), f (x, bend t x) = 0) : fderiv ℝ f 0 (1, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ f) 0 (1, 0) (1, 0) + fderiv ℝ f 0 (0, if t = 0 then 0 else 2) = 0 := by
  have hγ (x : ℝ) : HasDerivAt (fun x => (x, bend t x)) (1, bendDeriv t x) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_bend t x)
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), fderiv ℝ f (x, bend t x) (1, bendDeriv t x) = 0 := by
    filter_upwards [ht.eventually_nhds] with x hx
    exact ((hf.differentiable (by simp) (x, bend t x)).hasFDerivAt.comp_hasDerivAt x (hγ x)).unique
      ((hasDerivAt_const x (0 : Fin 1 → ℝ)).congr_of_eventuallyEq hx)
  have h0 : ((0 : ℝ), bend t 0) = 0 := by simp [bend]
  have h0' : bendDeriv t 0 = 0 := by simp [bendDeriv]
  refine ⟨by simpa [h0, h0'] using h1.self_of_nhds, ?_⟩
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) (0, bend t 0) :=
    (contDiff_infty_iff_fderiv.1 hf).2.differentiable (by simp) _
  have hu : HasDerivAt (fun x => ((1 : ℝ), bendDeriv t x)) (0, if t = 0 then 0 else 2) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_bendDeriv t)
  have hv : HasDerivAt (fun x => fderiv ℝ f (x, bend t x))
      (fderiv ℝ (fderiv ℝ f) (0, bend t 0) (1, bendDeriv t 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hdd.hasFDerivAt (hγ 0)
  have h4 := (hv.clm_apply hu).unique
    ((hasDerivAt_const (0 : ℝ) (0 : Fin 1 → ℝ)).congr_of_eventuallyEq h1)
  rwa [h0, h0'] at h4

/-- These graphs are not a family of order `2`: their second derivative at `0` jumps from `2` to
`0`. -/
theorem not_isContinuousFamily_bend : ¬ IsContinuousFamily 2 1 univ
    fun t : ℝ => {z : ℝ × ℝ | z.2 = t ^ 2 * z.1 ^ 2 / (t ^ 2 + z.1 ^ 2)} := by
  intro h
  obtain ⟨c, f, hc, hf⟩ := h.exists_isFamilyEquation 0 0 (by simp)
  obtain rfl : c = 1 := by simpa using hc
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ℝ), f t (x, bend t x) = 0 := by
    have h1 : Continuous fun w : ℝ × ℝ => (w.1, (w.2, bend w.1 w.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_bend)
    have h2 : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), f w.1 (w.2, bend w.1 w.2) = 0 := by
      filter_upwards [(h1.tendsto' (0, 0) (0, 0) (by simp [bend])).eventually
        hf.eventually_mem_iff] with w hw
      exact hw.1 rfl
    exact h2.curry_nhds
  have key := hev.mono fun t ht => fderiv_along_bend (hf.contDiff t) ht
  have hs : Tendsto (fun t : ℝ => (t, (0 : ℝ × ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (show Continuous fun t : ℝ => (t, (0 : ℝ × ℝ)) by fun_prop).tendsto 0
  have h2 : ((2 : ℕ) : ℕ∞) ≤ 2 := by norm_num
  have hS : Tendsto (fun t => fderiv ℝ (fderiv ℝ (f t)) 0 (1, 0) (1, 0)) (𝓝 0)
      (𝓝 (fderiv ℝ (fderiv ℝ (f 0)) 0 (1, 0) (1, 0))) := by
    have h3 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) (Fin 1 → ℝ)
      fun _ => (1, 0)).continuous.tendsto _).comp
        ((hf.continuousAt_iteratedFDeriv h2).tendsto.comp hs)
    exact (h3.congr fun t => iteratedFDeriv_two_apply (f t) 0 fun _ => (1, 0)).trans_eq
      (congrArg 𝓝 (iteratedFDeriv_two_apply (f 0) 0 fun _ => (1, 0)))
  have hL : Tendsto (fun t => fderiv ℝ (f t) 0 (0, 2)) (𝓝 0) (𝓝 (fderiv ℝ (f 0) 0 (0, 2))) :=
    ((ContinuousLinearMap.apply ℝ (Fin 1 → ℝ) ((0 : ℝ), (2 : ℝ))).continuous.tendsto _).comp
      ((hf.continuousAt_fderiv one_le_two).tendsto.comp hs)
  have hlim := tendsto_nhds_unique ((hS.add hL).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (l₁ := 𝓝[≠] 0) (f₁ := fun _ => (0 : Fin 1 → ℝ)) <| by
      filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
      have ht0 : t ≠ 0 := h0
      simpa [ht0] using ht.2.symm)
  obtain ⟨h1, h2⟩ := key.self_of_nhds
  have h3 : fderiv ℝ (f 0) 0 (0, 2) = 0 := by
    simp only [if_pos] at h2
    have h4 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [h4, map_zero, add_zero] at h2
    simpa [h2] using hlim
  obtain ⟨v, hv⟩ := hf.surjective fun _ => 1
  have h5 : v = v.1 • (1, 0) + (v.2 / 2) • (0, 2) := by ext <;> simp
  rw [h5, map_add, map_smul, map_smul, h1, h3] at hv
  simpa using congrFun hv 0

/-! ### Structures -/

/-- Structures with values in the Grassmannian are no structure: each continuous family of
submanifolds has the one given by the Gauss maps of its members. -/
theorem isStructuredFamily_gauss {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ∞} {d : ℕ} {U : Set V} {M : P → Set V}
    (h : IsContinuousFamily n d U M) (hn : 1 ≤ n) :
    IsStructuredFamily n d U (RealGrassmannian.toSubmodule (d := d) (E := V))
      fun p => {z | z.1 ∈ M p ∧ z.2.toSubmodule = tangentSpace (M p) z.1} :=
  h.gauss hn

/-- The lines through the origin of the plane with a nonzero direction `u p` that varies
continuously, each with the constant tangent field `u p`, are a family of lines with a structure:
the kind of structure is a tangent vector, which spans the tangent line. -/
theorem isStructuredFamily_line {P : Type*} [TopologicalSpace P] {n : ℕ∞} {u : P → ℝ × ℝ}
    (hu : Continuous u) (h0 : ∀ p, u p ≠ 0) :
    IsStructuredFamily n 1 univ (fun y : ℝ × ℝ => Submodule.span ℝ {y})
      fun p => {z | (u p).1 * z.1.2 = (u p).2 * z.1.1 ∧ z.2 = u p} := by
  have hM : ∀ p, Prod.fst '' {z : (ℝ × ℝ) × ℝ × ℝ | (u p).1 * z.1.2 = (u p).2 * z.1.1 ∧
      z.2 = u p} = {x | (u p).1 * x.2 = (u p).2 * x.1} := fun p => by
    ext x
    simp
  have hsq : ∀ b : ℝ × ℝ, b ≠ 0 → b.1 ^ 2 + b.2 ^ 2 ≠ 0 := fun b hb h => hb <| by
    ext
    · simpa using (by nlinarith [sq_nonneg b.1, sq_nonneg b.2] : b.1 ^ 2 = 0)
    · simpa using (by nlinarith [sq_nonneg b.1, sq_nonneg b.2] : b.2 ^ 2 = 0)
  refine ⟨fun h h' => h.2.trans h'.2.symm, ?_, fun {p x y} h O hO => ?_, fun {p x y} h => ?_⟩
  · simp_rw [hM]
    refine isContinuousFamily_of_isFamilyEquation (fun _ => subset_univ _) (fun z hz _ => ?_)
      fun p x hx => ⟨1, fun q x _ => (u q).1 * x.2 - (u q).2 * x.1, by simp, ?_⟩
    · exact closure_minimal (fun _ hw => hw) (isClosed_eq
        (f := fun z : P × ℝ × ℝ => (u z.1).1 * z.2.2) (g := fun z => (u z.1).2 * z.2.1)
        (by fun_prop) (by fun_prop)) hz
    · refine IsFamilyEquation.comp (M := fun b : ℝ × ℝ => {x : ℝ × ℝ | b.1 * x.2 = b.2 * x.1})
        (f := fun b x _ => b.1 * x.2 - b.2 * x.1) hu (isFamilyEquation_of_contDiff
          (F := fun (z : (ℝ × ℝ) × ℝ × ℝ) _ => z.1.1 * z.2.2 - z.1.2 * z.2.1) (by fun_prop)
          (fun w => ?_)
          (Eventually.of_forall fun z => by simp [funext_iff, sub_eq_zero]))
      have hd : HasFDerivAt (fun (y : ℝ × ℝ) (_ : Fin 1) => (u p).1 * y.2 - (u p).2 * y.1)
          (ContinuousLinearMap.pi fun _ => (u p).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
            (u p).2 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
        hasFDerivAt_pi.2 fun _ => (hasFDerivAt_snd.const_mul _).sub (hasFDerivAt_fst.const_mul _)
      refine ⟨(w 0 / ((u p).1 ^ 2 + (u p).2 ^ 2)) • (-(u p).2, (u p).1), ?_⟩
      rw [hd.fderiv]
      funext i
      have := hsq _ (h0 p)
      simp only [Subsingleton.elim i 0, ContinuousLinearMap.coe_pi', map_smul, Pi.smul_apply,
        sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp
      ring
  · have h1 : ∀ᶠ z : P × ℝ × ℝ in 𝓝 (p, x), u z.1 ∈ O :=
      (hu.comp continuous_fst).continuousAt.eventually_mem (by simpa [← h.2] using hO)
    filter_upwards [h1] with z hz y' hy'
    rwa [hy'.2]
  · have h1 : {x : ℝ × ℝ | (u p).1 * x.2 = (u p).2 * x.1} = (Submodule.span ℝ {u p} : Set _) := by
      ext x
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      constructor
      · intro hx
        refine ⟨((u p).1 * x.1 + (u p).2 * x.2) / ((u p).1 ^ 2 + (u p).2 ^ 2), ?_⟩
        have := hsq _ (h0 p)
        have hx' : (u p).1 * x.2 = (u p).2 * x.1 := hx
        ext
        · simp only [Prod.smul_fst, smul_eq_mul]
          field_simp
          linear_combination (u p).2 * hx'
        · simp only [Prod.smul_snd, smul_eq_mul]
          field_simp
          linear_combination -(u p).1 * hx'
      · rintro ⟨s, rfl⟩
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hx : x ∈ Submodule.span ℝ {u p} := by
      rw [← SetLike.mem_coe, ← h1]
      exact h.1
    have hy : y = u p := h.2
    rw [hM, h1, hy, tangentSpace_coe_of_closedComplemented
      (Submodule.ClosedComplemented.of_finiteDimensional _) hx]

/-- A structure may not jump: the point `0` of the line with the value `0` for `t ≤ 0` and `1` for
`t > 0`. -/
theorem not_isStructuredFamily_jump {n : ℕ∞} : ¬ IsStructuredFamily n 0 univ (fun _ : ℝ => ⊥)
    fun t : ℝ => {z : ℝ × ℝ | z.1 = 0 ∧ (t ≤ 0 ∧ z.2 = 0 ∨ 0 < t ∧ z.2 = 1)} := by
  intro h
  have h1 := h.eventually_mem (p := 0) (x := 0) (y := 0) ⟨rfl, Or.inl ⟨le_rfl, rfl⟩⟩ (Iio 1)
    (Iio_mem_nhds one_pos)
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : dist (ε / 2, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_self, abs_of_pos (by positivity)]
    exact max_lt (by linarith) hε
  exact lt_irrefl (1 : ℝ) (mem_Iio.1 (hsub h2 1 ⟨rfl, Or.inr ⟨by positivity, rfl⟩⟩))

/-- The submanifolds that carry the structures form a continuous family: a point with a structure
may not vanish. -/
theorem not_isStructuredFamily_vanish : ¬ IsStructuredFamily 1 0 univ (fun _ : ℝ => ⊥)
    fun t : ℝ => {z : ℝ × ℝ | z = 0 ∧ t ≤ 0} := by
  intro h
  refine not_isContinuousFamily_vanish ?_
  have h1 : (fun t : ℝ => Prod.fst '' {z : ℝ × ℝ | z = 0 ∧ t ≤ 0}) =
      fun t => {x | x = 0 ∧ t ≤ 0} := by
    funext t
    ext x
    exact ⟨fun ⟨z, hz, hx⟩ => ⟨hx ▸ congrArg Prod.fst hz.1, hz.2⟩,
      fun hx => ⟨0, ⟨rfl, hx.2⟩, hx.1.symm⟩⟩
  rw [← h1]
  exact h.isContinuousFamily

/-- There is only one value of the structure at a point. -/
theorem not_isStructuredFamily_double {n : ℕ∞} : ¬ IsStructuredFamily n 0 univ
    (fun _ : ℝ => ⊥) fun _ : ℝ => {z : ℝ × ℝ | z.1 = 0 ∧ (z.2 = 0 ∨ z.2 = 1)} := fun h =>
  zero_ne_one (h.eq_of_mem (p := 0) ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩)

/-- The structure lifts the tangent plane: a point has no structure that spans a line. -/
theorem not_isStructuredFamily_tangent {n : ℕ∞} : ¬ IsStructuredFamily n 0 univ
    (fun _ : ℝ => ⊤) fun _ : ℝ => {z : ℝ × ℝ | z = 0} := by
  intro h
  have h1 := h.tangentSpace_eq (p := 0) (x := 0) (y := 0) rfl
  have h2 := finrank_tangentSpace (h.isContinuousFamily.isSubmanifold 0) (x := 0) ⟨0, rfl, rfl⟩
  rw [h1, finrank_top, Module.finrank_self] at h2
  exact one_ne_zero h2

end FamilySanity

end Published2.ManifoldSpace
