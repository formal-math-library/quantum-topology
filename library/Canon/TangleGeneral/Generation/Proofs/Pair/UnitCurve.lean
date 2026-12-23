import Canon.TangleGeneral.Generation.Proofs.Chart
import Canon.TangleGeneral.Generation.Proofs.Classes.Jets
import Canon.TangleGeneral.Generation.Proofs.Pair.Arclength
import Canon.TangleGeneral.Generation.Proofs.Pair.Member

/-!
# Curves with unit horizontal speed about a point of a family

About a point of a marked family of curves with a tangent vector of horizontal length one on
which the mark is positive, the nearby members are traced by a smooth family of curves with unit
horizontal speed and positive marks.  A smooth section of the family through one of these curves
has a smooth time on them.

## Main definitions

* `TangleGeneral.Generation.Graph.horizontalSpeed`: the length of the horizontal velocity.

## Main results

* `TangleGeneral.Generation.exists_unitCurve`: these curves exist.
-/

open Filter Metric Set HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- The length of the horizontal velocity of a graph. -/
def Graph.horizontalSpeed (g : Graph k l) (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  √(∑ i : Fin k, g.velocity q i.castSucc ^ 2)

/-- Where the covector is horizontal the horizontal velocity does not vanish. -/
theorem Graph.horizontalSpeed_pos (g : Graph k l) {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom)
    (hu : g.u q.2 (Fin.last k) = 0) : 0 < g.horizontalSpeed q := by
  refine Real.sqrt_pos.2 ((Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne fun e ↦ ?_)
  have h₁ := g.pairing_velocity hq
  rw [dotProduct, Fin.sum_univ_castSucc, hu, zero_mul, add_zero,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [(sq_eq_zero_iff).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 e.symm i
        hi), mul_zero]] at h₁
  exact zero_ne_one h₁

/-- The horizontal speed is smooth where the covector is horizontal. -/
theorem Graph.contDiffOn_horizontalSpeed (g : Graph k l)
    (hu : ∀ t, g.u t (Fin.last k) = 0) : ContDiffOn ℝ ∞ g.horizontalSpeed g.dom :=
  ContDiffOn.sqrt (ContDiffOn.sum fun i _ ↦
      ((contDiff_apply ℝ ℝ i.castSucc).comp_contDiffOn g.contDiffOn_velocity).pow 2)
    fun _ hq ↦ (Real.sqrt_pos.1 (g.horizontalSpeed_pos hq (hu _))).ne'

/-- Near a point where the mark is positive on the velocity of a chart it is positive on it. -/
theorem exists_markNbhd (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    {g : Graph k l} {δ ε : ℝ} (hg : IsChart σ.M x g δ ε)
    (hpos : 0 < σ.markAt hx ⬝ᵥ g.velocity (g.param (x.2.1, x.2.2.1))) :
    ∃ V : Set (ℝ × (Fin (l + 1) → ℝ)), IsOpen V ∧ g.param (x.2.1, x.2.2.1) ∈ V ∧ V ⊆ g.dom ∧
      ∀ (τ : ℝ) (s : ExtSimplex l), (τ, s.1) ∈ V →
        ∀ h : ((0, g.curve (τ, s.1), s) : Total 0 (k + 1) l) ∈ σ.M,
          0 < σ.markAt h ⬝ᵥ g.velocity (τ, s.1) := by
  have hpar : Continuous fun y : σ.M ↦ g.param (y.1.2.1, y.1.2.2.1) :=
    g.contDiff_param.continuous.comp (by fun_prop)
  have hvel : ContinuousAt (fun y : σ.M ↦ g.velocity (g.param (y.1.2.1, y.1.2.2.1))) ⟨x, hx⟩ :=
    ContinuousAt.comp (f := fun y : σ.M ↦ g.param (y.1.2.1, y.1.2.2.1)) (x := ⟨x, hx⟩)
      (g.continuousOn_velocity.continuousAt (g.isOpen_dom.mem_nhds hg.param_mem))
      hpar.continuousAt
  have hev := ((continuous_fst.dotProduct continuous_snd).continuousAt.comp
    (σ.continuous_markAt.continuousAt.prodMk hvel)).eventually_const_lt hpos
  rw [nhds_subtype, eventually_comap] at hev
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨e', he', hball'⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (g.isOpen_dom.mem_nhds hg.param_mem)
    ((g.smooth_curve.continuousOn.continuousAt
      (g.isOpen_dom.mem_nhds hg.param_mem)).preimage_mem_nhds (ball_mem_nhds _ he)))
  refine ⟨ball (g.param (x.2.1, x.2.2.1)) (min e e'), isOpen_ball, mem_ball_self (lt_min he he'),
    fun q hq ↦ (hball' (ball_subset_ball (min_le_right _ _) hq)).1, fun τ s hq h ↦ ?_⟩
  obtain ⟨hdom, hc⟩ := hball' (ball_subset_ball (min_le_right _ _) hq)
  have hd : dist ((0, g.curve (τ, s.1), s) : Total 0 (k + 1) l) x < e := by
    rw [Prod.dist_eq, Prod.dist_eq, Subsingleton.elim (0 : Fin 0 → ℝ) x.1, dist_self]
    refine max_lt he (max_lt ?_ ?_)
    · simpa [hg.curve_param] using (hc : g.curve (τ, s.1) ∈ ball _ e)
    · have := (mem_ball.1 hq).trans_le (min_le_left e e')
      rw [Prod.dist_eq] at this
      exact (le_max_right _ _).trans_lt this
  have := hball hd ⟨_, h⟩ rfl
  simp only [Function.comp_apply, g.param_curve hdom] at this
  exact this

/-- The horizontal velocity over the horizontal speed has length one. -/
theorem Graph.sum_sq_velocity_div_horizontalSpeed (g : Graph k l) {q : ℝ × (Fin (l + 1) → ℝ)}
    (hq : q ∈ g.dom) (hu : g.u q.2 (Fin.last k) = 0) :
    ∑ i : Fin k, ((g.horizontalSpeed q)⁻¹ * g.velocity q i.castSucc) ^ 2 = 1 := by
  have hpos := Real.sqrt_pos.1 (g.horizontalSpeed_pos hq hu)
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [inv_pow, Graph.horizontalSpeed, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

variable (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l}

/-- **Curves with unit horizontal speed about a point**, with a smooth time for each smooth
section of the family through one of them. -/
theorem exists_unitCurve (hx : x ∈ σ.M) {V : Fin (k + 1) → ℝ}
    (hV : ((0 : Fin 0 → ℝ), V) ∈ verticalSpace σ.M x)
    (hone : ∑ i : Fin k, V i.castSucc ^ 2 = 1) (hpos : 0 < σ.markAt hx ⬝ᵥ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ,
      ContDiffOn ℝ ∞ Φ (Ioo (-ε) ε ×ˢ ball x.2.2.1 ε) ∧ Φ (0, x.2.2.1) = x.2.1 ∧
      (∀ (v : ℝ) (s : ExtSimplex l), v ∈ Ioo (-ε) ε → s.1 ∈ ball x.2.2.1 ε →
        Φ (v, s.1) ∈ memberSet σ s ∧
        ∑ i : Fin k, deriv (fun t ↦ Φ (t, s.1)) v i.castSucc ^ 2 = 1 ∧
        0 < memberMark σ s (Φ (v, s.1)) ⬝ᵥ deriv (fun t ↦ Φ (t, s.1)) v) ∧
      ∀ t₀ ∈ Ioo (-ε) ε, ∀ (O : Set (Fin (l + 1) → ℝ))
        (e : (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ), IsOpen O → x.2.2.1 ∈ O →
        ContDiffOn ℝ ∞ e O → e x.2.2.1 = Φ (t₀, x.2.2.1) →
        (∀ s : ExtSimplex l, s.1 ∈ O → e s.1 ∈ memberSet σ s) →
        ∃ T : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ T ∧ T x.2.2.1 = t₀ ∧
          ∀ᶠ p in 𝓝 x.2.2.1, ∀ s : ExtSimplex l, s.1 = p → Φ (T p, p) = e p := by
  set u : Fin (k + 1) → ℝ := Fin.snoc (fun i : Fin k ↦ V i.castSucc) 0 with hu
  have hulast : u (Fin.last k) = 0 := Fin.snoc_last _ _
  have huV : u ⬝ᵥ V = 1 := by
    rw [dotProduct, Fin.sum_univ_castSucc, hulast, zero_mul, add_zero, ← hone]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hu, Fin.snoc_castSucc, sq]
  obtain ⟨δ, ε₀, g, hg, hgu⟩ := exists_isChart σ.toPBordSimplex hx hV (huV ▸ one_ne_zero)
  set q₀ := g.param (x.2.1, x.2.2.1) with hq₀
  have hgh : ∀ t, g.u t (Fin.last k) = 0 := fun t ↦ by rw [hgu]; exact hulast
  have hvel : g.velocity q₀ = V := by
    have h₁ := hg.velocity_mem (a := q₀.1) (s := x.2.2) hg.param_mem
    have hx' : ((0 : Fin 0 → ℝ), g.curve (q₀.1, x.2.2.1), x.2.2) = x :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext hg.curve_param rfl)
    rw [hx', verticalSpace_eq_span σ.toPBordSimplex hx hV fun e ↦ one_ne_zero (huV.symm.trans
      (by rw [show V = 0 from congrArg Prod.snd e, dotProduct_zero]))] at h₁
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h₁
    have ha' : g.velocity q₀ = a • V := (congrArg Prod.snd ha).symm
    have h₂ := g.pairing_velocity hg.param_mem
    rw [congrFun hgu, ha', dotProduct_smul, huV, smul_eq_mul, mul_one] at h₂
    rw [ha', h₂, one_smul]
  obtain ⟨ρ, b, hρ, hbp, hble, hρe⟩ := exists_boundedBelow_eventuallyEq g.isOpen_dom
    (g.contDiffOn_horizontalSpeed hgh) hg.param_mem (g.horizontalSpeed_pos hg.param_mem (hgh _))
  obtain ⟨Vm, hVm, hqm, hVd, hmark⟩ := exists_markNbhd σ hx hg (hvel.symm ▸ hpos)
  obtain ⟨θ, hθ, hθ₀, hθd, -, -⟩ := exists_arclength hρ hbp hble (c := fun _ ↦ q₀.1) contDiff_const
  set F : ℝ × (Fin (l + 1) → ℝ) → ℝ × (Fin (l + 1) → ℝ) := fun q ↦ (θ q, q.2) with hF
  have hFc : ContDiff ℝ ∞ F := hθ.prodMk contDiff_snd
  have hF₀ : F (0, x.2.2.1) = q₀ := Prod.ext (hθ₀ _) rfl
  obtain ⟨Vρ, hVρ, hρo, hqρ⟩ := _root_.eventually_nhds_iff.1 hρe
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hFc.continuous.continuousAt.preimage_mem_nhds
    ((hVm.inter hρo).mem_nhds (hF₀.symm ▸ (⟨hqm, hqρ⟩ : q₀ ∈ Vm ∩ Vρ))))
  have hR : ∀ q ∈ Ioo (-ε) ε ×ˢ ball x.2.2.1 ε, F q ∈ Vm ∧ F q ∈ g.dom ∧
      ρ (F q) = g.horizontalSpeed (F q) := fun q hq ↦ by
    have h := hball (show q ∈ ball ((0 : ℝ), x.2.2.1) ε by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [dist_zero_right]; exact abs_lt.2 hq.1, hq.2⟩)
    exact ⟨h.1, hVd h.1, hVρ _ h.2⟩
  set Φ : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ := fun q ↦ g.curve (F q) with hΦ
  refine ⟨ε, hε, Φ, g.smooth_curve.comp hFc.contDiffOn fun q hq ↦ (hR q hq).2.1,
    (congrArg g.curve hF₀).trans hg.curve_param, fun v s hv hs ↦ ?_, ?_⟩
  · obtain ⟨hm, hdom, he⟩ := hR (v, s.1) ⟨hv, hs⟩
    have hd : deriv (fun t ↦ Φ (t, s.1)) v = (ρ (F (v, s.1)))⁻¹ • g.velocity (F (v, s.1)) :=
      (HasDerivAt.scomp (g₁ := fun t ↦ g.curve (t, s.1)) v
        (g.hasDerivAt_curve (q := (θ (v, s.1), s.1)) hdom)
        (hθd (v, s.1) ▸ hasDerivAt_timeDeriv hθ v s.1)).deriv
    have hmem : ((0 : Fin 0 → ℝ), Φ (v, s.1), s) ∈ σ.M := hg.curve_mem hdom
    refine ⟨hmem, ?_, ?_⟩
    · rw [hd, he]
      simpa using g.sum_sq_velocity_div_horizontalSpeed hdom (hgh _)
    · rw [hd, memberMark_of_mem hmem, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.2 (hbp.trans_le (hble _))) (hmark (θ (v, s.1)) s hm hmem)
  intro t₀ ht₀ O e hO hxO he he₀ hmem
  obtain ⟨e', he', hee⟩ := exists_contDiff_eventuallyEq he hO hxO
  have hdom₀ := (hR (t₀, x.2.2.1) ⟨ht₀, mem_ball_self hε⟩).2.1
  have hpar₀ : g.param (e' x.2.2.1, x.2.2.1) = F (t₀, x.2.2.1) := by
    rw [hee.self_of_nhds, he₀]
    exact g.param_curve hdom₀
  set G : (Fin (l + 1) → ℝ) → ℝ × (Fin (l + 1) → ℝ) := fun p ↦ g.param (e' p, p)
  have hG : ContDiff ℝ ∞ G := g.contDiff_param.comp (he'.prodMk contDiff_id)
  obtain ⟨T, η, _, hη, -, -, hT, hT₀, hsol⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun z : (Fin (l + 1) → ℝ) × ℝ ↦ θ (z.2, z.1) - (G z.1).1)
    ((hθ.comp (contDiff_snd.prodMk contDiff_fst)).sub
      (contDiff_fst.comp (hG.comp contDiff_fst)))
    (p₀ := x.2.2.1) (y₀ := t₀) (sub_eq_zero.2 (congrArg Prod.fst hpar₀).symm)
    (by rw [((hasDerivAt_timeDeriv hθ t₀ x.2.2.1).sub_const (G x.2.2.1).1).deriv, hθd]
        exact inv_ne_zero (hbp.trans_le (hble _)).ne') one_pos
  refine ⟨T, hT, hT₀, ?_⟩
  have hd₀ : dist (e' x.2.2.1) x.2.1 < δ := by
    rw [hee.self_of_nhds, he₀]
    exact (hg.dist_curve _ hdom₀).trans (half_lt_self (hg.pos.trans_le hg.le))
  filter_upwards [ball_mem_nhds _ hη, hee, hO.mem_nhds hxO,
    hG.continuous.continuousAt.preimage_mem_nhds (g.isOpen_dom.mem_nhds (show G x.2.2.1 ∈ g.dom by
      rw [show G x.2.2.1 = _ from hpar₀]; exact hdom₀)),
    (he'.continuous.dist continuous_const).continuousAt.eventually_lt_const hd₀] with
    p hp hpe hpO hpd hpδ s hs
  subst hs
  have hy := ((hg.mem_iff ((0 : Fin 0 → ℝ), e' s.1, s) hpd hpδ).1
    (show ((0 : Fin 0 → ℝ), e' s.1, s) ∈ σ.M by rw [hpe]; exact hmem s hpO)).2
  rw [← hpe, show e' s.1 = g.curve (G s.1) from hy]
  exact congrArg g.curve (Prod.ext (sub_eq_zero.1 (hsol s.1 hp).2.1) rfl)

end TangleGeneral.Generation
