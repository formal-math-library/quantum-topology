import Canon.TangleGeneral.Generation.Proofs.StepLocal.Isolated
import Canon.TangleGeneral.Generation.Proofs.StepLocal.OverTimes

/-!
# Horizontal points are isolated

At a point of a family of curves at which a derivative of the height of order at most three does
not vanish the other points of the member nearby are not horizontal, and the horizontal points
form a closed part of the family.  So over a compact set of times a member has finitely many
horizontal points.

## Main statements

* `TangleGeneral.Generation.IsCurveAt.eventually_not_isHorizontal`: isolation.
* `TangleGeneral.Generation.eventually_not_isHorizontal`: closedness.
* `TangleGeneral.Generation.finite_horizontal`: finitely many in a member over compact times.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

section Family

variable {σ : PBordSimplex 0 1 (k + 1) kk l} {x : Total 0 (k + 1) l} {c : ℝ → Fin (k + 1) → ℝ}

/-- The velocities of a parameter are vertical tangent vectors at the nearby points of the
member. -/
theorem IsCurveAt.eventually_velocity_mem (hc : IsCurveAt σ.M x c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y : Total 0 (k + 1) l, y.2.2 = x.2.2 → c t = y.2.1 →
      ((0 : Fin 0 → ℝ), deriv c t) ∈ verticalSpace σ.M y ∧ DifferentiableAt ℝ c t := by
  filter_upwards [(hc.contDiffAt.of_le (m := 1) (by simp)).eventually (by simp),
    eventually_eventually_nhds.2 hc.eventually_mem] with t hsm hmem y hs hy
  have hdiff := hsm.differentiableAt (by simp)
  refine ⟨?_, hdiff⟩
  have hd : HasDerivAt (fun r ↦ c (t + r)) (deriv c t) 0 :=
    HasDerivAt.comp_const_add t 0 (by simpa using hdiff.hasDerivAt)
  refine mem_tangentSpace_of_hasDerivAt (γ := fun r ↦ (x.1, c (t + r), x.2.2.1))
    ((hasDerivAt_const (0 : ℝ) x.1).prodMk (hd.prodMk (hasDerivAt_const (0 : ℝ) x.2.2.1))) ?_ ?_
  · simp only [add_zero, hy, hs.symm]
    rw [Subsingleton.elim x.1 y.1]
    rfl
  · have h := ((continuous_const_add t).continuousAt (x := (0 : ℝ))).tendsto.eventually
      (p := fun r ↦ ((x.1, c r, x.2.2) : Total 0 (k + 1) l) ∈ σ.M) (by simpa using hmem)
    exact h.mono fun r hr ↦ ⟨_, hr, rfl⟩

/-- **Isolation.** At a point at which a derivative of the height of order at most three does not
vanish, the other points of the member nearby are not horizontal. -/
theorem IsCurveAt.eventually_not_isHorizontal (hx : x ∈ σ.M) (hc : IsCurveAt σ.M x c)
    (h : deriv (fun t ↦ c t (Fin.last k)) 0 ≠ 0 ∨ heightDeriv c 2 ≠ 0 ∨ heightDeriv c 3 ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ σ.M → y.2.2 = x.2.2 → y ≠ x → ¬ IsHorizontal σ.M y := by
  set f : ℝ → ℝ := fun t ↦ c t (Fin.last k)
  have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_pi.1 hc.contDiffAt _
  have hd1 : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), deriv f t ≠ 0 := by
    by_cases h1 : deriv f 0 = 0
    · have h' := eventually_ne_of_iteratedDeriv hd1 (by
        rcases (h.resolve_left (· h1)) with h2 | h3
        · exact Or.inl (by rwa [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h2)
        · exact Or.inr (Or.inl (by rwa [heightDeriv, iteratedDeriv_succ'] at h3)))
      simpa [h1] using h'
    · exact (hd1.continuousAt.eventually_ne h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc.eventually_exists hx (Filter.inter_mem hc.eventually_velocity_mem
    (eventually_nhdsWithin_iff.1 hslope))] with y hy hyM hs hne hh
  obtain ⟨t, ⟨hsh, hsl⟩, hty⟩ := hy hyM hs
  rcases eq_or_ne t 0 with rfl | ht
  · exact hne (Prod.ext (Subsingleton.elim _ _) (Prod.ext (hty.symm.trans hc.apply_zero) hs))
  · refine hsl ht ?_
    obtain ⟨hv, hdiff⟩ := hsh y hs hty
    rw [show f = fun r ↦ c r (Fin.last k) from rfl,
      (hasDerivAt_pi.1 hdiff.hasDerivAt (Fin.last k)).deriv]
    exact hh _ hv

/-- **Closedness.** Near a point which is not horizontal no point of the family is horizontal. -/
theorem eventually_not_isHorizontal (hx : x ∈ σ.M) (h : ¬ IsHorizontal σ.M x) :
    ∀ᶠ y in 𝓝 x, y ∈ σ.M → ¬ IsHorizontal σ.M y := by
  obtain ⟨c, hc, hd⟩ := exists_isCurveAt_of_not_isHorizontal hx h
  have hv : ((0 : Fin 0 → ℝ), deriv c 0) ∈ verticalSpace σ.M x := hc.mem_verticalSpace
  obtain ⟨δ, ε, g, hg, -⟩ := exists_isChart σ hx (u := deriv c 0) hv
    fun e ↦ hc.deriv_ne_zero (dotProduct_self_eq_zero.1 e)
  have hq : Continuous fun y : Total 0 (k + 1) l ↦ g.param (y.2.1, y.2.2.1) :=
    g.contDiff_param.continuous.comp (by fun_prop)
  have hxc : ((0 : Fin 0 → ℝ), g.curve (g.param (x.2.1, x.2.2.1)), x.2.2) = x :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext hg.curve_param rfl)
  have hvel : g.velocity (g.param (x.2.1, x.2.2.1)) (Fin.last k) ≠ 0 := fun h0 ↦ by
    have h' := (hg.horizontal_iff (a := (g.param (x.2.1, x.2.2.1)).1) (s := x.2.2)
      hg.param_mem).2 h0
    rw [show ((0 : Fin 0 → ℝ), g.curve ((g.param (x.2.1, x.2.2.1)).1, x.2.2.1), x.2.2) = x
      from hxc] at h'
    exact h h'
  have hopen := ((continuous_apply (Fin.last k)).comp_continuousOn
    g.continuousOn_velocity).isOpen_inter_preimage g.isOpen_dom
      (isOpen_compl_singleton (x := (0 : ℝ)))
  filter_upwards [hq.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨hg.param_mem, hvel⟩),
    ((continuous_fst.comp continuous_snd).continuousAt (x := x)).preimage_mem_nhds
      (Metric.ball_mem_nhds x.2.1 (hg.pos.trans_le hg.le))] with y hy hyd hyM hh
  obtain ⟨hdom, hne⟩ := hy
  have hyc : ((0 : Fin 0 → ℝ), g.curve (g.param (y.2.1, y.2.2.1)), y.2.2) = y :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext ((hg.mem_iff y hdom hyd).1 hyM).2.symm rfl)
  refine hne ((hg.horizontal_iff (a := (g.param (y.2.1, y.2.2.1)).1) (s := y.2.2) hdom).1 ?_)
  rw [show ((0 : Fin 0 → ℝ), g.curve ((g.param (y.2.1, y.2.2.1)).1, y.2.2.1), y.2.2) = y from hyc]
  exact hh

end Family

variable (σ : TangSimplex 0 k 1 kk l) {C : Set ((Fin 1 → ℝ) × ExtSimplex l)}

/-- The horizontal points over a compact set of times and parameters form a compact set. -/
theorem isCompact_horizontal (hC : IsCompact C) (hsub : C ⊆ timeBox σ.I) :
    IsCompact {x | x ∈ σ.M ∧ timePoint x ∈ C ∧ IsHorizontal σ.M x} := by
  have hK := isCompact_over σ hC hsub
  refine hK.of_isClosed_subset ?_ fun x (hx : x ∈ {x | x ∈ σ.M ∧ _ ∧ _}) ↦ ⟨hx.1, hx.2.1⟩
  refine closure_subset_iff_isClosed.1 fun x hx ↦ ?_
  have hxK : x ∈ σ.M ∩ timePoint ⁻¹' C :=
    hK.isClosed.closure_subset
      (closure_mono (t := σ.M ∩ timePoint ⁻¹' C) (fun y hy ↦ ⟨hy.1, hy.2.1⟩) hx)
  refine ⟨hxK.1, hxK.2, by_contra fun h ↦ ?_⟩
  obtain ⟨y, hy, hyM, -, hyh⟩ :=
    mem_closure_iff_nhds.1 hx _ (eventually_not_isHorizontal hxK.1 h)
  exact hy hyM hyh

/-- **Finitely many horizontal points** of one member over a compact set of times, when a second
or third derivative of the height at each does not vanish. -/
theorem finite_horizontal {s : ExtSimplex l} {T : Set (Fin 1 → ℝ)} (hT : IsCompact T)
    (hsub : T ×ˢ {s} ⊆ timeBox σ.I)
    (h : ∀ x ∈ σ.M, IsHorizontal σ.M x →
      ∃ c, IsCurveAt σ.M x c ∧ (heightDeriv c 2 ≠ 0 ∨ heightDeriv c 3 ≠ 0)) :
    {x | x ∈ σ.M ∧ timePoint x ∈ T ×ˢ {s} ∧ IsHorizontal σ.M x}.Finite := by
  refine (isCompact_horizontal σ (hT.prod isCompact_singleton) hsub).finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx ↦ ?_)
  obtain ⟨c, hc, hd⟩ := h x hx.1 hx.2.2
  obtain ⟨U, hU, hUo, hxU⟩ :=
    _root_.mem_nhds_iff.1 (hc.eventually_not_isHorizontal hx.1 (Or.inr hd))
  refine ⟨U, hUo, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  exact by_contra fun hne ↦ hU hy.1 hy.2.1 (hy.2.2.1.2.trans hx.2.1.2.symm) hne hy.2.2.2

end TangleGeneral.Generation
