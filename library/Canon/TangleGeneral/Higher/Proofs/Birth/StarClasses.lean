import Canon.TangleGeneral.Higher.Proofs.Birth.StarCover
import Canon.CobordismGeneral.Generation.Proofs.Star.Curve

/-!
# Critical points on the stars of a family

In a family whose members have aligned birth charts the fold of each member with its values is a
fold curve over one parameter.  Where it is a star, it has no critical point as soon as all are
minima, and it descends somewhere exactly when it has critical points and all are nondegenerate.
Critical points of the fold do not escape to the boundary, as their values avoid the intervals of
the last time.  So when all members are stars without degenerate critical points either none has a
critical point or every one descends.

## Main results

* `TangleGeneral.Higher.HasMemberCharts.deriv_ne_zero_of_minima`: no first point, no critical
  point.
* `TangleGeneral.Higher.HasMemberCharts.isClosed_setOf_exists_critical`: critical points persist
  in limits.
* `TangleGeneral.Higher.HasMemberCharts.forall_exists_deriv_neg_iff`: descents in every member.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismLow.Sites (IsStarFold)
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (IsFoldCurve)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
include hn hc

namespace HasMemberCharts

omit hn hc in
/-- The first two derivatives of the value are those of the profile of the member. -/
theorem deriv_eq_of_eventuallyEq {s : ExtSimplex l} {μ : ℝ → ℝ} {X : ℝ}
    (h : ∀ᶠ Y in 𝓝 X, foldValue σ (Y, s) = μ Y) :
    deriv (fun Y ↦ foldValue σ (Y, s)) X = deriv μ X ∧
      iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X = iteratedDeriv 2 μ X :=
  ⟨EventuallyEq.deriv_eq h, EventuallyEq.iteratedDeriv_eq 2 h⟩

/-- A star of the values is one of the profile of the member. -/
theorem exists_isFoldCurve_star (s : ExtSimplex l)
    (hstar : IsStarAt σ s) :
    ∃ μ : ℝ → ℝ, IsFoldCurve (memberFoldGrid σ s) (fun z ↦ μ z.1) {z | z.1 ∈ foldSet σ s} ∧
      IsStarFold (memberFoldGrid σ s) (fun z ↦ μ z.1)
        (fun u ↦ {X | (X, u) ∈ {z : ℝ × Unit | z.1 ∈ foldSet σ s}}) ∧
      ∀ X ∈ foldSet σ s, ∀ᶠ Y in 𝓝 X, foldValue σ (Y, s) = μ Y := by
  obtain ⟨μ, h, hev⟩ := hc.exists_isFoldCurve hn s
  have e : ∀ X ∈ foldSet σ s, foldValue σ (X, s) = μ X := fun X hX ↦ (hev X hX).self_of_nhds
  refine ⟨μ, h, ⟨h.isOpen, fun u X hX ↦ h.subset (X, u) hX, fun u X hX ↦ h.closed (X, u)
    (map_mem_closure (f := fun Y : ℝ ↦ ((Y, u) : ℝ × Unit)) (Continuous.prodMk_left u) hX.1
      fun _ hY ↦ hY) hX.2, fun u X hX ↦ h.avoid (X, u) hX, fun u j v hv ↦ ?_,
    fun u j v hv X hX Y hY eX eY ↦ (hstar j v hv).1.unique ⟨hX, (e X hX).trans eX⟩
      ⟨hY, (e Y hY).trans eY⟩, fun u j v hv X hX eX ↦ ?_⟩, hev⟩
  · obtain ⟨X, hX, eX⟩ := (hstar j v hv).1.exists
    exact ⟨X, hX, (e X hX).symm.trans eX⟩
  · exact ((hstar j v hv).2 X hX ((e X hX).trans eX)).trans_eq
      (EventuallyEq.deriv_eq (hev X hX))

/-- **A star with minima alone has no critical point.** -/
theorem deriv_ne_zero_of_minima {s : ExtSimplex l}
    (hstar : IsStarAt σ s)
    (hmin : ∀ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0 →
      0 < iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X) :
    ∀ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X ≠ 0 := fun X hX ↦ by
  obtain ⟨μ, h, hs, hev⟩ := hc.exists_isFoldCurve_star hn s hstar
  rw [(deriv_eq_of_eventuallyEq (hev X hX)).1]
  exact h.forall_deriv_ne_zero hs (fun z hz hd ↦ by
    obtain ⟨e₁, e₂⟩ := deriv_eq_of_eventuallyEq (hev z.1 hz)
    exact e₂ ▸ hmin z.1 hz (e₁.trans hd)) (X, ()) hX

/-- **A star descends exactly when it has critical points, none degenerate.** -/
theorem exists_deriv_neg_iff {s : ExtSimplex l}
    (hstar : IsStarAt σ s) :
    (∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X < 0) ↔
      (∀ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0 →
        iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X ≠ 0) ∧
      ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0 := by
  obtain ⟨μ, h, hs, hev⟩ := hc.exists_isFoldCurve_star hn s hstar
  have e := fun X hX ↦ deriv_eq_of_eventuallyEq (hev X hX)
  refine ⟨fun ⟨X, hX, hd⟩ ↦ ?_, fun ⟨hnd, X, hX, hd⟩ ↦ ?_⟩
  · rw [(e X hX).1] at hd
    obtain ⟨c, -, -, hc₁, -, hd₁, -⟩ := h.exists_pair_of_neg hs (x := X) (s := ()) hX hd
    refine ⟨fun Y hY hdY ↦ ?_, c, hc₁, (e c hc₁).1.trans hd₁⟩
    rw [(e Y hY).2]
    exact h.iteratedDeriv_two_ne_zero_of_descent (s := ()) hd ((e Y hY).1.symm.trans hdY)
  · obtain ⟨Y, hY, hY'⟩ := h.exists_deriv_neg (x := X) (s := ()) hX ((e X hX).1.symm.trans hd)
      ((e X hX).2 ▸ hnd X hX hd)
    exact ⟨Y, hY, ((e Y hY).1).trans_lt hY'⟩

/-- Along the fold the derivative of the value is continuous in parameters as well. -/
theorem exists_continuous_deriv {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2) :
    ∃ D : ℝ × ExtSimplex l → ℝ, Continuous D ∧
      ∀ᶠ w in 𝓝 z, w.1 ∈ foldSet σ w.2 ∧ deriv (fun Y ↦ foldValue σ (Y, w.2)) w.1 = D w := by
  obtain ⟨g, hg, -, hev, -⟩ := hc.exists_profile hn hz
  refine ⟨fun w ↦ fderiv ℝ g (w.1, w.2.1) (1, 0), ((hg.continuous_fderiv (by simp)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).clm_apply
      continuous_const, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 hev] with w hw
  refine ⟨hw.self_of_nhds.1, ?_⟩
  have hd : HasDerivAt (fun Y ↦ g (Y, w.2.1)) (fderiv ℝ g (w.1, w.2.1) (1, 0)) w.1 :=
    ((hg.differentiable (by simp)) (w.1, w.2.1)).hasFDerivAt.comp_hasDerivAt w.1
      ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2.1))
  exact (EventuallyEq.deriv_eq (((Continuous.prodMk_left w.2).tendsto w.1).eventually hw |>.mono
    fun Y hY ↦ hY.2)).trans hd.deriv

/-- **Critical points do not escape.** The parameters of the members with a critical point on the
fold form a closed set. -/
theorem isClosed_setOf_exists_critical :
    IsClosed {s | ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0} := by
  refine IsSeqClosed.isClosed fun t s ht hts ↦ ?_
  choose X hX hd using ht
  set T := σ.I (Fin.last (k + n))
  set A := σ.I (axisDir k n)
  have hb : ∀ m, X m ∈ Ioo (A.b 0 (t m)) (A.a (Fin.last _) (t m)) ∧
      foldValue σ (X m, t m) ∈ Ioo (T.b 0 (t m)) (T.a (Fin.last _) (t m)) := fun m ↦ by
    obtain ⟨hbox, -⟩ := notMem_interval_of_mem_foldSet hn (z := (X m, t m)) (hX m) 0
    have hne := fun c ↦ (notMem_interval_of_mem_foldSet hn (z := (X m, t m)) (hX m) c).2
    have hv := foldValue_mem_Ioo (z := (X m, t m)) (hX m)
    have hne' := fun c hc' ↦ hc.deriv_foldValue_ne_zero hn (z := (X m, t m)) (hX m) (c := c) hc'
      (hd m)
    exact ⟨⟨not_le.1 fun e ↦ hne 0 ⟨hbox.1.le, e⟩, not_le.1 fun e ↦ hne _ ⟨e, hbox.2.le⟩⟩,
      not_le.1 fun e ↦ hne' 0 ⟨hv.1.le, e⟩, not_le.1 fun e ↦ hne' _ ⟨e, hv.2.le⟩⟩
  have lim : ∀ {f : ExtSimplex l → ℝ}, Continuous f → Tendsto (fun m ↦ f (t m)) atTop (𝓝 (f s)) :=
    fun hf ↦ (hf.tendsto s).comp hts
  have hK : ∀ᶠ m in atTop, (X m, foldValue σ (X m, t m)) ∈
      Icc (A.b 0 s - 1) (A.a (Fin.last _) s + 1) ×ˢ
        Icc (T.b 0 s - 1) (T.a (Fin.last _) s + 1) := by
    filter_upwards [(lim (A.continuous_b 0)).eventually_const_lt (sub_one_lt _),
      (lim (A.continuous_a (Fin.last _))).eventually_lt_const (lt_add_one _),
      (lim (T.continuous_b 0)).eventually_const_lt (sub_one_lt _),
      (lim (T.continuous_a (Fin.last _))).eventually_lt_const (lt_add_one _)] with m h₁ h₂ h₃ h₄
    exact ⟨⟨(h₁.trans (hb m).1.1).le, ((hb m).1.2.trans h₂).le⟩,
      ⟨(h₃.trans (hb m).2.1).le, ((hb m).2.2.trans h₄).le⟩⟩
  obtain ⟨⟨x, v⟩, -, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hK.frequently
  have htφ := hts.comp hφ.tendsto_atTop
  have hzlim : Tendsto (fun m ↦ (X (φ m), t (φ m))) atTop (𝓝 (x, s)) :=
    ((continuous_fst.tendsto _).comp hlim).prodMk_nhds htφ
  have hvlim : Tendsto (fun m ↦ foldValue σ (X (φ m), t (φ m))) atTop (𝓝 v) :=
    (continuous_snd.tendsto _).comp hlim
  have hv : v ∈ Ioo (T.a 0 s) (T.b (Fin.last _) s) :=
    ⟨(T.lt 0 s).trans_le (le_of_tendsto_of_tendsto' ((lim (T.continuous_b 0)).comp
        hφ.tendsto_atTop) hvlim fun m ↦ (hb (φ m)).2.1.le),
      (le_of_tendsto_of_tendsto' hvlim ((lim (T.continuous_a (Fin.last _))).comp
        hφ.tendsto_atTop) fun m ↦ (hb (φ m)).2.2.le).trans_lt (T.lt _ s)⟩
  obtain ⟨y, hy, -⟩ := mem_foldSet_of_mem_closure hn (z := (x, s))
    (mem_closure_of_tendsto (hzlim.prodMk_nhds hvlim) (Eventually.of_forall fun m ↦
      ⟨(X (φ m), t (φ m)), hX (φ m), rfl⟩)) hv
  have hx : x ∈ foldSet σ s := ⟨y, hy⟩
  obtain ⟨D, hD, hev⟩ := hc.exists_continuous_deriv hn (z := (x, s)) hx
  refine ⟨x, hx, hev.self_of_nhds.2.trans ?_⟩
  refine tendsto_nhds_unique ((hD.tendsto _).comp hzlim) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hzlim.eventually hev] with m hm
  exact (hd (φ m)).symm.trans hm.2

/-- The parameters of the members which descend form an open set. -/
theorem isOpen_setOf_exists_deriv_neg :
    IsOpen {s | ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X < 0} :=
  isOpen_iff_mem_nhds.2 fun s ⟨X, hX, hd⟩ ↦ by
    obtain ⟨D, hD, hev⟩ := hc.exists_continuous_deriv hn (z := (X, s)) hX
    filter_upwards [((Continuous.prodMk_right X).tendsto s).eventually
      (hev.and (hD.continuousAt.eventually_lt continuousAt_const
        (hev.self_of_nhds.2 ▸ hd)))] with t ht
    exact ⟨X, ht.1.1, ht.1.2.trans_lt ht.2⟩

/-- **New families of the middle descend in every member.** For stars, no degenerate critical
point and some critical point is the same as a descent in every member. -/
theorem forall_exists_deriv_neg_iff
    (hstar : ∀ s, IsStarAt σ s) :
    ((∀ s, ∀ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0 →
        iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X ≠ 0) ∧
      ¬ ∀ s, ∀ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X ≠ 0) ↔
      ∀ s, ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X < 0 := by
  have hiff := fun s ↦ hc.exists_deriv_neg_iff hn (hstar s)
  refine ⟨fun ⟨hnd, hsome⟩ ↦ ?_, fun hneg ↦ ⟨fun s ↦ ((hiff s).1 (hneg s)).1, fun hno ↦ ?_⟩⟩
  · push Not at hsome
    obtain ⟨s₀, X₀, hX₀, hd₀⟩ := hsome
    have : PathConnectedSpace (ExtSimplex l) := ExtSimplex.pathConnectedSpace l
    have heq : {s | ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X < 0} =
        {s | ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X = 0} :=
      Set.ext fun s ↦ (hiff s).trans (and_iff_right (hnd s))
    have hclopen : IsClopen {s | ∃ X ∈ foldSet σ s, deriv (fun Y ↦ foldValue σ (Y, s)) X < 0} :=
      ⟨heq ▸ hc.isClosed_setOf_exists_critical hn, hc.isOpen_setOf_exists_deriv_neg hn⟩
    exact fun s ↦ (hclopen.eq_univ ⟨s₀, (hiff s₀).2 ⟨hnd s₀, X₀, hX₀, hd₀⟩⟩).ge (mem_univ s)
  · obtain ⟨-, X, hX, hd⟩ := (hiff (ExtSimplex.vertex 0)).1 (hneg _)
    exact hno _ X hX hd

end HasMemberCharts

end TangleGeneral.Higher
