import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Slope
import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint

/-!
# Extrema of continuous families of curves are stable

In a family of members of curves without heights a point is horizontal exactly when the height of
a parameter through it is critical there.  When the second derivative is not zero there, each
nearby member has, near the point, one horizontal point, which tends to the point and is a strict
extremum of the height, of the sign of the second derivative.  So a model has stable extrema when
its families have no heights and nonzero second derivatives at their horizontal points, as they
do where the height is framed for a covector and for its negative.

## Main results

* `TangleGeneral.Generation.isFibrewiseSubmanifold_memberTimes`: the points of such a family.
* `TangleGeneral.Generation.isHorizontalIn_iff`: horizontal points are critical.
* `TangleGeneral.Generation.eventually_existsUnique_horizontal`: stability.
* `TangleGeneral.Excision.CutModel.hasStableExtrema_of_heightDeriv`.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]

/-- The times of the points of the members of a family. -/
def memberTimes (v : P → FamilyMember (k + 1) 1 K) : Set ((Fin (k + 1) → ℝ) × P) :=
  {q | ((0 : ℕ → ℝ), q.1) ∈ (v q.2).part 0}

variable {v : P → FamilyMember (k + 1) 1 K}

/-- **The times of a family of members without heights** form a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_memberTimes {n : ℕ} (hv : IsMemberFamily n v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) :
    IsFibrewiseSubmanifold n (memberTimes v) := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hM⟩ := F.isFamily 0
  refine Continuous.isFibrewiseSubmanifold_of_image
    (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin (k + 1) → ℝ)) (ContinuousLinearMap.snd ℝ _ _)
    (fun _ ↦ rfl) ?_
  have hincl : ∀ (y : Fin (k + 1) → ℝ) (s : P),
      paramIncl N (((0 : Fin N → ℝ), y), s) = (((0 : ℕ → ℝ), y), s) := fun y s ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    simp [paramIncl]
  convert hM.isFibrewiseSubmanifold using 1
  ext ⟨⟨z, y⟩, s⟩
  refine ⟨fun ⟨q, hq, he⟩ ↦ ?_, fun h ↦ ?_⟩
  · change paramIncl N ((z, y), s) ∈ F.part 0
    rw [← he]
    change paramIncl N (((0 : Fin N → ℝ), q.1), q.2) ∈ F.part 0
    rw [hincl]
    exact hq
  · have hz : z = 0 := funext fun j ↦ by
      simpa [paramIncl] using congrFun (h0 s _ h) j
    subst hz
    exact ⟨(y, s), show (((0 : ℕ → ℝ), y), s) ∈ F.part 0 by rw [← hincl]; exact h, rfl⟩

omit [TopologicalSpace P] in
/-- A point of a member without heights is horizontal exactly when all tangent vectors of the
times have last coordinate zero. -/
theorem isHorizontalIn_iff_span (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0) :
    IsHorizontalIn (v s) e ↔ ∀ u ∈ Submodule.span ℝ
      (tangentConeAt ℝ {y | (y, s) ∈ memberTimes v} e.2), u (Fin.last k) = 0 := by
  let ι := ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin (k + 1) → ℝ)
  have hpart : (v s).part 0 = ι '' {y | (y, s) ∈ memberTimes v} := by
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy⟩
    have hz' : z = ((0 : ℕ → ℝ), z.2) := Prod.ext (h0 s z hz) rfl
    exact ⟨z.2, show ((0 : ℕ → ℝ), z.2) ∈ (v s).part 0 from hz' ▸ hz, hz'.symm⟩
  have hspan : Submodule.span ℝ (tangentConeAt ℝ ((v s).part 0) e) = (Submodule.span ℝ
      (tangentConeAt ℝ {y | (y, s) ∈ memberTimes v} e.2)).map ι.toLinearMap := by
    have he' : e = ι e.2 := Prod.ext (h0 s e he) rfl
    conv_lhs => rw [hpart, he']
    rw [tangentConeAt_image ι (ContinuousLinearMap.snd ℝ _ _) fun _ ↦ rfl, Submodule.map_span]
    rfl
  rw [IsHorizontalIn, hspan, and_iff_right he]
  refine ⟨fun h u hu ↦ ?_, fun h hs ↦ ?_⟩
  · by_contra hne
    refine h fun w ↦ ⟨ι ((w (Fin.last k) / u (Fin.last k)) • u),
      Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hu), fun j hj ↦ ?_⟩
    obtain rfl := Fin.last_le_iff.1 hj
    exact div_mul_cancel₀ _ hne
  · obtain ⟨_, ⟨u, hu, rfl⟩, hu1⟩ := hs fun _ ↦ 1
    exact one_ne_zero ((hu1 _ le_rfl).symm.trans (h u hu))

/-- **Horizontal points are critical**: exactly at these the height of a parameter of the member
has derivative zero. -/
theorem isHorizontalIn_iff (hv : IsMemberFamily 1 v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0)
    {s : P} {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0)
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = e.2) (hcd : deriv c 0 ≠ 0)
    (hmem : ∀ᶠ t in 𝓝 0, ((0 : ℕ → ℝ), c t) ∈ (v s).part 0) :
    IsHorizontalIn (v s) e ↔ heightDeriv c 1 = 0 := by
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have hlast : heightDeriv c 1 = deriv c 0 (Fin.last k) := by
    rw [heightDeriv, iteratedDeriv_one]
    exact (hasDerivAt_pi.1 hd (Fin.last k)).deriv
  have hin : deriv c 0 ∈ Submodule.span ℝ
      (tangentConeAt ℝ {y | (y, s) ∈ memberTimes v} e.2) := by
    rw [← hc0]
    refine Submodule.subset_span ?_
    have h := hd.hasFDerivAt.hasFDerivWithinAt (s := {t | c t ∈ {y | (y, s) ∈ memberTimes v}})
      |>.mapsTo_tangent_cone
    have h1 : (1 : ℝ) ∈ tangentConeAt ℝ {t | c t ∈ {y | (y, s) ∈ memberTimes v}} 0 := by
      rw [tangentConeAt_of_mem_nhds
        (show {t | c t ∈ {y | (y, s) ∈ memberTimes v}} ∈ 𝓝 0 from hmem)]
      trivial
    exact tangentConeAt_mono (image_subset_iff.2 fun t ht ↦ ht) (by simpa using h h1)
  rw [isHorizontalIn_iff_span h0 he, hlast]
  refine ⟨fun h ↦ h _ hin, fun h u hu ↦ ?_⟩
  have hmemS : (e.2, s) ∈ memberTimes v :=
    show ((0 : ℕ → ℝ), e.2) ∈ (v s).part 0 from (Prod.ext (h0 s e he) rfl : e = (0, e.2)) ▸ he
  have hfin := (isFibrewiseSubmanifold_memberTimes hv h0).finrank_span_tangentConeAt hmemS
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨_, hin⟩ : Submodule.span ℝ (tangentConeAt ℝ {y | (y, s) ∈ memberTimes v} e.2))
    fun h' ↦ hcd (congrArg Subtype.val h')).1 hfin ⟨u, hu⟩
  rw [show u = a • deriv c 0 from (congrArg Subtype.val ha).symm]
  change a * deriv c 0 (Fin.last k) = 0
  rw [h, mul_zero]

/-- Framed height for a covector and for its negative gives, at a critical point, a nonzero
second derivative. -/
theorem heightDeriv_two_ne_zero_of_framed {c : ℝ → Fin (k + 1) → ℝ} {w : Fin (k + 1) → ℝ}
    (h : heightData c w ∈ framedHeightData) (h' : heightData c (-w) ∈ framedHeightData)
    (h1 : heightDeriv c 1 = 0) : heightDeriv c 2 ≠ 0 := fun h2 ↦ by
  simp [heightData, framedHeightData, h1, h2, neg_dotProduct] at h h'
  linarith

/-- Where its derivative increases strictly, a zero of the derivative is a strict minimum. -/
theorem lt_of_strictMonoOn_deriv {f f' : ℝ → ℝ} {l r z y : ℝ}
    (hd : ∀ t ∈ Icc l r, HasDerivAt f (f' t) t) (hm : StrictMonoOn f' (Icc l r))
    (hz : z ∈ Icc l r) (hy : y ∈ Icc l r) (h0 : f' z = 0) (hne : y ≠ z) : f z < f y := by
  have hc : ContinuousOn f (Icc l r) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine strictAntiOn_of_deriv_neg (convex_Icc l z) (hc.mono (Icc_subset_Icc_right hz.2))
      (fun t ht ↦ ?_) ⟨hy.1, hlt.le⟩ ⟨hz.1, le_rfl⟩ hlt
    rw [interior_Icc] at ht
    have htI : t ∈ Icc l r := ⟨ht.1.le, ht.2.le.trans hz.2⟩
    rw [(hd t htI).deriv]
    exact (hm htI hz ht.2).trans_eq h0
  · refine strictMonoOn_of_deriv_pos (convex_Icc z r) (hc.mono (Icc_subset_Icc_left hz.1))
      (fun t ht ↦ ?_) ⟨le_rfl, hz.2⟩ ⟨hlt.le, hy.2⟩ hlt
    rw [interior_Icc] at ht
    have htI : t ∈ Icc l r := ⟨hz.1.trans ht.1.le, ht.2.le⟩
    rw [(hd t htI).deriv]
    exact h0.symm.trans_lt (hm hz htI ht.1)

/-- **A zero with positive derivative persists**: in a box around it the function increases
strictly in the variable and nearby parameters have zeros near it. -/
theorem exists_strictMonoOn_box {O : Set (ℝ × P)} (hO : IsOpen O) {f f' : ℝ × P → ℝ}
    (hf : ∀ q ∈ O, HasDerivAt (fun a ↦ f (a, q.2)) (f' q) q.1) (hfc : ContinuousOn f O)
    (hf'c : ContinuousOn f' O) {a : ℝ} {x : P} (ha : (a, x) ∈ O) (h0 : f (a, x) = 0)
    (hpos : 0 < f' (a, x)) {S : Set (ℝ × P)} (hS : S ∈ 𝓝 (a, x)) :
    ∃ δ > 0, ∃ N ∈ 𝓝 x, (∀ b ∈ Icc (a - δ) (a + δ), ∀ q ∈ N, (b, q) ∈ O ∩ S) ∧
      (∀ q ∈ N, StrictMonoOn (fun b ↦ f (b, q)) (Icc (a - δ) (a + δ))) ∧
      ∀ r, 0 < r → r ≤ δ → ∀ᶠ q in 𝓝 x, ∃ z ∈ Ioo (a - r) (a + r), f (z, q) = 0 := by
  obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1 (inter_mem (inter_mem (hO.mem_nhds ha) hS)
    ((hf'c.continuousAt (hO.mem_nhds ha)).eventually (lt_mem_nhds hpos)))
  obtain ⟨δ, hδ, hδA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
  have hbox : ∀ b ∈ Icc (a - δ) (a + δ), ∀ q ∈ N, (b, q) ∈ O ∩ S ∧ 0 < f' (b, q) :=
    fun b hb q hq ↦ hAN (mk_mem_prod (hδA (by rwa [Real.closedBall_eq_Icc])) hq)
  have hcont : ∀ q ∈ N, ContinuousOn (fun b ↦ f (b, q)) (Icc (a - δ) (a + δ)) :=
    fun q hq b hb ↦ (hf (b, q) (hbox b hb q hq).1.1).continuousAt.continuousWithinAt
  have hmono : ∀ q ∈ N, StrictMonoOn (fun b ↦ f (b, q)) (Icc (a - δ) (a + δ)) :=
    fun q hq ↦ strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont q hq) fun b hb ↦ by
      rw [(hf (b, q) (hbox b (interior_subset hb) q hq).1.1).deriv]
      exact (hbox b (interior_subset hb) q hq).2
  refine ⟨δ, hδ, N, hN, fun b hb q hq ↦ (hbox b hb q hq).1, hmono, fun r hr hrδ ↦ ?_⟩
  have hxN := mem_of_mem_nhds hN
  have hI : ∀ {b}, b ∈ Icc (a - r) (a + r) → b ∈ Icc (a - δ) (a + δ) :=
    fun hb ↦ ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hneg : f (a - r, x) < 0 := h0 ▸ hmono x hxN (hI ⟨le_rfl, by linarith⟩)
    (hI ⟨by linarith, by linarith⟩) (by linarith : a - r < a)
  have hpos' : 0 < f (a + r, x) := h0 ▸ hmono x hxN (hI ⟨by linarith, by linarith⟩)
    (hI ⟨by linarith, le_rfl⟩) (by linarith : a < a + r)
  have hc : ∀ b ∈ Icc (a - r) (a + r), ContinuousAt (fun q ↦ f (b, q)) x := fun b hb ↦
    ContinuousAt.comp (g := f) (x := x)
      (hfc.continuousAt (hO.mem_nhds (hbox b (hI hb) x hxN).1.1))
      (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hN, (hc _ ⟨le_rfl, by linarith⟩).eventually (gt_mem_nhds hneg),
    (hc _ ⟨by linarith, le_rfl⟩).eventually (lt_mem_nhds hpos')] with q hq hq₁ hq₂
  exact intermediate_value_Ioo (by linarith : a - r ≤ a + r)
    ((hcont q hq).mono fun b hb ↦ hI hb) (show (0 : ℝ) ∈ Ioo _ _ from ⟨hq₁, hq₂⟩)

/-- The translated parameter of a chart: its velocity and the first two derivatives of its
height are those of the chart along the fibre. -/
theorem heightDeriv_translate {O : Set (ℝ × P)} {g : ℝ × P → Fin (k + 1) → ℝ} (hO : IsOpen O)
    (hg : IsSmoothAlongFibres g O) {a : ℝ} {s : P} (ha : (a, s) ∈ O) :
    ContDiffAt ℝ ∞ (fun t ↦ g (a + t, s)) 0 ∧
      deriv (fun t ↦ g (a + t, s)) 0 = fibreDeriv g (a, s) 1 ∧
      heightDeriv (fun t ↦ g (a + t, s)) 1 = fibreDeriv g (a, s) 1 (Fin.last k) ∧
      heightDeriv (fun t ↦ g (a + t, s)) 2 =
        fibreDeriv (fun q ↦ fibreDeriv g q 1 (Fin.last k)) (a, s) 1 := by
  have hh : IsSmoothAlongFibres (fun q ↦ fibreDeriv g q 1 (Fin.last k)) O :=
    ((hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))).comp_left
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (a + t, s) ∈ O :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((a + t, s) : ℝ × P)).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa using ha))
  have hd : ∀ t : ℝ, (a + t, s) ∈ O →
      HasDerivAt (fun t ↦ g (a + t, s)) (fibreDeriv g (a + t, s) 1) t := fun t ht ↦
    ((hg.hasFDerivAt ht).hasDerivAt).comp_const_add a t
  have hd₁ : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun t ↦ g (a + t, s) (Fin.last k)) t =
      fibreDeriv g (a + t, s) 1 (Fin.last k) :=
    hev.mono fun t ht ↦ (hasDerivAt_pi.1 (hd t ht) (Fin.last k)).deriv
  refine ⟨ContDiffAt.comp (g := fun u ↦ g (u, s)) (0 : ℝ) (by rw [add_zero]; exact hg.1 _ ha)
    (contDiffAt_const.add contDiffAt_id), by simpa using (hd 0 (by simpa using ha)).deriv, ?_, ?_⟩
  · rw [heightDeriv, iteratedDeriv_one, hd₁.self_of_nhds, add_zero]
  · rw [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd₁,
      deriv_comp_const_add (fun u ↦ fibreDeriv g (u, s) 1 (Fin.last k)), add_zero]
    exact (hh.hasFDerivAt ha).hasDerivAt.deriv

/-- **Stability of an extremum.** Let a horizontal point of a family of members without heights
have nonzero second derivatives of the height.  Then for a sign, in an open set about it, each
nearby member has one horizontal point, a strict extremum of that sign there, which tends to the
point. -/
theorem eventually_existsUnique_horizontal (hv : IsMemberFamily 1 v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : IsHorizontalIn (v x) e)
    (hnd : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, ((0 : ℕ → ℝ), c t) ∈ (v x).part 0) → heightDeriv c 1 = 0 →
        heightDeriv c 2 ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ U ∈ 𝓝 e,
      (∀ᶠ q in 𝓝 x, ∃ c ∈ U, IsHorizontalIn (v q) c ∧
        ∀ y ∈ U, y ∈ (v q).part 0 → y ≠ c →
          ¬ IsHorizontalIn (v q) y ∧ ε * timeHeight c < ε * timeHeight y) ∧
      ∀ V ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∃ c ∈ V, IsHorizontalIn (v q) c := by
  have he0 : e = ((0 : ℕ → ℝ), e.2) := Prod.ext (h0 x e he.1) rfl
  have hp : (e.2, x) ∈ memberTimes v := show ((0 : ℕ → ℝ), e.2) ∈ (v x).part 0 from he0 ▸ he.1
  obtain ⟨O, W, g, τ, hO, hW, hpW, hg, hτ, hgS, hback, -⟩ :=
    exists_lineChart (isFibrewiseSubmanifold_memberTimes hv h0) hp
  let h₁ : ℝ × P → ℝ := fun q ↦ fibreDeriv g q 1 (Fin.last k)
  have hh₁ : IsSmoothAlongFibres h₁ O :=
    ((hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))).comp_left
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
  let h₂ : ℝ × P → ℝ := fun q ↦ fibreDeriv h₁ q 1
  have hh₂ : ContinuousOn h₂ O :=
    ((hh₁.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).continuousOn
  have hmem : ∀ q ∈ O, ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : ℕ → ℝ), g (q.1 + t, q.2)) ∈ (v q.2).part 0 :=
    fun q hq ↦ by
      have hc : Continuous fun t : ℝ ↦ ((q.1 + t, q.2) : ℝ × P) := by fun_prop
      exact Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by simpa using hq))) fun t ht ↦ (hgS _ ht).1
  -- horizontal points are the zeros of the first derivative of the height
  have hhor : ∀ q ∈ O, (IsHorizontalIn (v q.2) ((0 : ℕ → ℝ), g q) ↔ h₁ q = 0) := fun q hq ↦ by
    obtain ⟨hc, hcd, hc1, -⟩ := heightDeriv_translate hO hg (a := q.1) (s := q.2) hq
    rw [isHorizontalIn_iff hv h0 (hgS q hq).1 hc (by simp) (hcd ▸ (hgS q hq).2) (hmem q hq), hc1]
  set a₀ := τ e.2
  obtain ⟨ha₀, hga₀⟩ : (a₀, x) ∈ O ∧ g (a₀, x) = e.2 := hback _ hpW hp
  have h10 : h₁ (a₀, x) = 0 := (hhor _ ha₀).1 (by rw [hga₀, ← he0]; exact he)
  obtain ⟨ε, hεd, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * h₂ (a₀, x) := by
    obtain ⟨hc, hcd, hc1, hc2⟩ := heightDeriv_translate hO hg ha₀
    have h2 := hnd _ hc (by simpa using hga₀) (hcd ▸ (hgS _ ha₀).2) (hmem _ ha₀) (hc1.trans h10)
    rw [hc2] at h2
    change h₂ (a₀, x) ≠ 0 at h2
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨W₀, hW₀, N₀, hN₀, hWN⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hpW)
  obtain ⟨W₁, hW₁sub, hW₁o, hW₁e⟩ := _root_.mem_nhds_iff.1 hW₀
  have hgc : ContinuousAt g (a₀, x) := hg.continuousOn.continuousAt (hO.mem_nhds ha₀)
  obtain ⟨δ, hδ, N, hN, hbox, hmono, hzero⟩ := exists_strictMonoOn_box hO
    (f := fun q ↦ ε * h₁ q) (fun q hq ↦ (hh₁.hasFDerivAt hq).hasDerivAt.const_mul ε)
    (continuousOn_const.mul hh₁.continuousOn) (continuousOn_const.mul hh₂) ha₀
    (mul_eq_zero_of_right ε h10) hεpos (S := univ) univ_mem
  have hnear : ∀ T ∈ 𝓝 (a₀, x), ∀ᶠ q in 𝓝 x,
      ∃ z ∈ Ioo (a₀ - δ) (a₀ + δ), (z, q) ∈ T ∧ ε * h₁ (z, q) = 0 := fun T hT ↦ by
    obtain ⟨A, hA, N', hN', hAN⟩ := mem_nhds_prod_iff.1 hT
    obtain ⟨r, hr, hrA⟩ := Metric.nhds_basis_ball.mem_iff.1 hA
    rw [Real.ball_eq_Ioo] at hrA
    filter_upwards [hN', hzero _ (lt_min hr hδ) (min_le_right r δ)] with q hq ⟨z, hz, hz0⟩
    have h₁ := min_le_left r δ
    have h₂ := min_le_right r δ
    exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      hAN (mk_mem_prod (hrA ⟨by linarith [hz.1], by linarith [hz.2]⟩) hq), hz0⟩
  have hε0 : ε ≠ 0 := by rcases hεd with h | h <;> norm_num [h]
  have hcpoint : ∀ q ∈ N, ∀ z ∈ Icc (a₀ - δ) (a₀ + δ), ε * h₁ (z, q) = 0 →
      IsHorizontalIn (v q) ((0 : ℕ → ℝ), g (z, q)) := fun q hq z hz hz0 ↦
    (hhor (z, q) (hbox z hz q hq).1).2 ((mul_eq_zero.1 hz0).resolve_left hε0)
  refine ⟨ε, hεd, {y | y.2 ∈ W₁ ∧ τ y.2 ∈ Ioo (a₀ - δ) (a₀ + δ)}, ?_, ?_, fun V hV ↦ ?_⟩
  · exact inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (hW₁o.mem_nhds hW₁e))
      ((hτ.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)))
  · filter_upwards [hN, hN₀, hnear _ (inter_mem (hgc.preimage_mem_nhds (hW₁o.mem_nhds
      (hga₀.symm ▸ hW₁e))) ((hτ.continuousAt.comp hgc).preimage_mem_nhds
        (Ioo_mem_nhds (a := a₀ - δ) (b := a₀ + δ) (by simp [a₀, hga₀, hδ])
          (by simp [a₀, hga₀, hδ]))))]
      with q hq hqN ⟨z, hz, ⟨hzW, hzτ⟩, hz0⟩
    have hzI := Ioo_subset_Icc_self hz
    refine ⟨((0 : ℕ → ℝ), g (z, q)), ⟨hzW, hzτ⟩, hcpoint q hq z hzI hz0, ?_⟩
    rintro y ⟨hyW, hya⟩ hy hne
    have hy0 : y = ((0 : ℕ → ℝ), y.2) := Prod.ext (h0 q y hy) rfl
    have hyS : (y.2, q) ∈ memberTimes v := show ((0 : ℕ → ℝ), y.2) ∈ (v q).part 0 from hy0 ▸ hy
    obtain ⟨hyO, hgy⟩ : (τ y.2, q) ∈ O ∧ g (τ y.2, q) = y.2 :=
      hback (y.2, q) (hWN (mk_mem_prod (hW₁sub hyW) hqN)) hyS
    have hbz : τ y.2 ≠ z := fun h ↦ hne (hy0.trans (by rw [← hgy, h]))
    refine ⟨fun hyh ↦ hbz ?_, ?_⟩
    · have hb0 : h₁ (τ y.2, q) = 0 := (hhor _ hyO).1 (by rw [hgy, ← hy0]; exact hyh)
      exact (hmono q hq).injOn (Ioo_subset_Icc_self hya) hzI
        (show ε * h₁ (τ y.2, q) = ε * h₁ (z, q) by rw [hb0, hz0, mul_zero])
    · change ε * g (z, q) (Fin.last k) < ε * y.2 (Fin.last k)
      rw [← hgy]
      exact lt_of_strictMonoOn_deriv (f := fun a ↦ ε * g (a, q) (Fin.last k))
        (fun a ha ↦ (hasDerivAt_pi.1 (hg.hasFDerivAt (hbox a ha q hq).1).hasDerivAt
          (Fin.last k)).const_mul ε) (hmono q hq) hzI (Ioo_subset_Icc_self hya) hz0 hbz
  · filter_upwards [hN, hnear _ (((continuousAt_const (y := (0 : ℕ → ℝ))).prodMk
      hgc).preimage_mem_nhds (show V ∈ 𝓝 ((0 : ℕ → ℝ), g (a₀, x)) by rw [hga₀, ← he0]; exact hV))]
      with q hq ⟨z, hz, hzV, hz0⟩
    exact ⟨_, hzV, hcpoint q hq z (Ioo_subset_Icc_self hz) hz0⟩

end TangleGeneral.Generation

namespace TangleGeneral.Excision.CutModel

open TangleGeneral.Generation

variable {k : ℕ} (M : CutModel 1 (k + 1))

/-- **A model has stable extrema** when its members have no heights and the height of every
parameter at a horizontal point has nonzero second derivative. -/
theorem hasStableExtrema_of_heightDeriv
    (h0 : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
      M.IsFamily v → ∀ s, ∀ e ∈ (M.base (v s)).part 0, e.1 = 0)
    (hnd : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
      M.IsFamily v → ∀ s e, IsHorizontalIn (M.base (v s)) e →
        ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 → deriv c 0 ≠ 0 →
          (∀ᶠ t in 𝓝 0, ((0 : ℕ → ℝ), c t) ∈ (M.base (v s)).part 0) →
            heightDeriv c 1 = 0 → heightDeriv c 2 ≠ 0) :
    M.HasStableExtrema := fun hv x e he ↦
  eventually_existsUnique_horizontal (M.isMemberFamily hv) (h0 hv) he (hnd hv x e he)

end TangleGeneral.Excision.CutModel
