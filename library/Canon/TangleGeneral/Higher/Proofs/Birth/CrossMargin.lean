import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSet
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins

/-!
# How near the axis the other coordinates follow the rows and the last time

In a chart of a member the horizontal coordinates of a scaled point, measured from the axis over
the scale, are small in a tube about the axis, down to scale `0`.  For small `r` a vector across
the axis whose rows are at most `r` and whose scaled height is at most `r / 2` from the profile
lies in such a tube.  So near the axis in the rows and the last time all horizontal coordinates
are within a given bound of it, uniformly in the scale: how near is a margin, open, natural and
closed downwards.

## Main definitions

* `TangleGeneral.Higher.IsCrossTube`: the horizontal coordinates are small in a tube.
* `TangleGeneral.Higher.IsCrossNarrow p σ Z s lo hi eps r`: some chart around the core has it.
* `TangleGeneral.Higher.SteepSetting.crossMargins`: the margins.

## Main results

* `TangleGeneral.Higher.IsCrossNarrow.exists_chart`: what they give.
* `TangleGeneral.Higher.isOpen_setOf_isCrossNarrow`, `exists_isCrossNarrow`.
-/

open Set Filter Metric HigherBord
open Canon.Bordism (IsSmoothAlongFibres fibreDeriv)
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation (axisBlow blowDom axisBlow_zero axisBlow_of_ne isOpen_blowDom
  axisCross axisCross_single axisCross_eq_self axisScale_apply axisScale_single axisZoom)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- **In the tube of size `δ` about the part of the axis** the horizontal coordinates over the
scale are within `eps` of those of the axis, at all scales. -/
def IsCrossTube (p : Fin (n + 1)) (lo hi δ eps : ℝ)
    (dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) : Prop :=
  ∀ X ∈ uIcc lo hi, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : Fin (n + 1) → ℝ) δ, v p = 0 →
    ((Pi.single p X + v : Fin (n + 1) → ℝ), pointParam, t) ∈ blowDom p dom ∧
      ‖axisBlow p (fun q ↦ horizontal k n (φ q)) (Pi.single p X + v, pointParam, t)‖ < eps

/-- **Rows and last time within `r` keep within `eps`**: some chart around the core has a tube
which holds the vectors across the axis with rows and scaled height this small. -/
def IsCrossNarrow (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)) (s : ExtSimplex l) (lo hi eps r : ℝ) :
    Prop :=
  0 < r ∧ ∃ δ > r, ∃ W₀ dom φ F sh, IsOpen W₀ ∧
    IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh ∧
    (∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ Z → y ∈ W₀) ∧
    IsRowSteep p lo hi r δ 1 (fun u ↦ F (u, pointParam)) ∧
    IsSideSteep p lo hi r δ r 1 (fun u ↦ F (u, pointParam)) ∧
    IsCrossTube p lo hi δ eps dom φ

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {s : ExtSimplex l} {lo hi eps r : ℝ}

/-- **What it gives**: a chart around the core in which the vectors across the axis with rows at
most `r` and twice the scaled height at most `r` have horizontal coordinates over the scale within
`eps` of those of the axis. -/
theorem IsCrossNarrow.exists_chart (h : IsCrossNarrow p σ Z s lo hi eps r) :
    ∃ W₀ dom φ F sh, IsOpen W₀ ∧
      IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh ∧
      (∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ Z → y ∈ W₀) ∧
      ∀ X ∈ uIcc lo hi, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin (n + 1) → ℝ, v p = 0 →
        (∀ i < p, (p : ℕ) + 1 ≤ n + i → |v i| ≤ r) →
        2 * |axisZoom p F (Pi.single p X + v, pointParam, t)| ≤ r →
        ((Pi.single p X + v : Fin (n + 1) → ℝ), pointParam, t) ∈ blowDom p dom ∧
          ‖axisBlow p (fun q ↦ horizontal k n (φ q)) (Pi.single p X + v, pointParam, t)‖ < eps := by
  obtain ⟨hr, δ, hδ, W₀, dom, φ, F, sh, hW₀, hc, hZ, hrows, hsides, htube⟩ := h
  refine ⟨W₀, dom, φ, F, sh, hW₀, hc, hZ, fun X hX t ht v hv hvr hz ↦
    htube X hX t ht v (mem_closedBall_zero_iff.2 ?_) hv⟩
  have hδ₀ : 0 < δ := hr.trans hδ
  set u : Fin (n + 1) → ℝ := Pi.single p X + v with hu
  have hup : u p = X := by simp [u, hv]
  have hne : ∀ i, i ≠ p → u i = v i := fun i hi ↦ by simp [u, hi]
  let f : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ F (u, pointParam)
  have hf : ContDiff ℝ ∞ f := hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  have hsm : IsSmoothAlongFibres
      (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ F (q.1, q.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := F) hc.contDiff_height continuous_id univ
  have hz' : |2 * axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) (u, (), t)| ≤ r := by
    rw [axisZoom_slice hsm (fun s ↦ hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const))
      u pointParam t, abs_mul, abs_two]
    exact hz
  obtain ⟨hlow, hhigh⟩ := abs_le.1 hz'
  have hrow : ∀ i, i < p → |v i| ≤ δ := fun i hi ↦ by
    by_cases hi' : (p : ℕ) + 1 ≤ n + i
    · exact (hvr i hi hi').trans hδ.le
    rw [← hne i hi.ne]
    refine (IsSteepRows.abs_lt (F := fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1)
      (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hc.isAxisFunction pointParam) hrows hδ₀
      (u := u) (t := t) (by rwa [hup]) ht (fun w hw ↦ ?_) (by linarith) hi).le
    rw [show w = 0 from funext fun a ↦ hw a (Fin.le_def.2 (by omega)), map_zero]
  refine (pi_norm_le_iff_of_nonneg hδ₀.le).2 fun i ↦ ?_
  rcases lt_trichotomy i p with hi | rfl | hi
  · exact hrow i hi
  · simp [hv, hδ₀.le]
  · rw [Real.norm_eq_abs, ← hne i hi.ne']
    refine (IsSteepSides.abs_lt (F := fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1)
      (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hc.isAxisFunction pointParam) hsides hδ₀ hr
      hr.le (by norm_num) (u := u) (t := t) (by rwa [hup]) ht (fun a ha ↦ ?_) (by linarith) hi).le
    rw [hne a ha.ne]
    exact hvr a ha (by have := Fin.lt_def.1 hi; omega)

/-- It is kept by smaller positive sizes. -/
theorem IsCrossNarrow.anti (h : IsCrossNarrow p σ Z s lo hi eps r) {r' : ℝ} (hr' : 0 < r')
    (hle : r' ≤ r) : IsCrossNarrow p σ Z s lo hi eps r' := by
  obtain ⟨hr, δ, hδ, W₀, dom, φ, F, sh, hW₀, hc, hZ, hrows, hsides, htube⟩ := h
  refine ⟨hr', δ, hle.trans_lt hδ, W₀, dom, φ, F, sh, hW₀, hc, hZ,
    ⟨hrows.1, fun X hX t ht v hv hv' ↦ ?_⟩, fun X hX t ht v hv hv' w hw hw' ↦ ?_, htube⟩
  · exact (add_le_add_left hle _).trans_lt (hrows.2 X hX t ht v hv hv')
  · exact hle.trans_lt ((IsSteepSides.anti hsides hr'.le hr hle) X hX t ht v hv hv' w hw hw')

/-- It pulls back. -/
theorem isCrossNarrow_preimage_iff {m : ℕ} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) (t : ExtSimplex m) :
    IsCrossNarrow p τ ((fun q ↦ (q.1, ExtSimplex.map f q.2)) ⁻¹' Z) t lo hi eps r ↔
      IsCrossNarrow p σ Z (ExtSimplex.map f t) lo hi eps r := by
  simp only [IsCrossNarrow, memberOverPoint, hτ]
  exact Iff.rfl

/-- **Some size keeps within a positive bound**, where a member with a chart has its axis over the
part. -/
theorem exists_isCrossNarrow (hn : 1 ≤ n) (h : HasMemberCharts σ p)
    (hspan : uIcc lo hi ⊆ foldSet σ s) (heps : 0 < eps) :
    ∃ r, IsCrossNarrow p σ Z s lo hi eps r := by
  obtain ⟨dom, φ, F, sh, hc⟩ := h s
  have hdom : ∀ X ∈ uIcc lo hi, (Pi.single p X, pointParam) ∈ dom := fun X hX ↦
    (mem_foldSet_iff hn hc).1 (hspan hX)
  -- a tube
  let f := fun q ↦ horizontal k n (φ q)
  let Ω := blowDom p dom ∩ axisBlow p f ⁻¹' ball 0 eps
  have hΩ : IsOpen Ω := ((contDiffOn_axisBlow hc.isOpen
    ((horizontal k n).contDiff.comp_contDiffOn hc.contDiffOn)).continuousOn).isOpen_inter_preimage
      (isOpen_blowDom p hc.isOpen) isOpen_ball
  have hK := (isCompact_uIcc (a := lo) (b := hi)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := (0 : Fin (n + 1) → ℝ))
    (P := fun v y ↦ ((Pi.single p y.1 + v : Fin (n + 1) → ℝ), pointParam, y.2) ∈ Ω) fun y hy ↦ by
      have hcy : Continuous fun z : (Fin (n + 1) → ℝ) × ℝ × ℝ ↦
          (((Pi.single p z.2.1 + z.1 : Fin (n + 1) → ℝ), pointParam, z.2.2) :
            (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) × ℝ) :=
        (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp continuous_snd.fst).add
          continuous_fst).prodMk (continuous_const.prodMk continuous_snd.snd)
      refine hcy.continuousAt.eventually_mem (hΩ.mem_nhds (x := ((Pi.single p y.1 + 0 :
        Fin (n + 1) → ℝ), pointParam, y.2)) ⟨?_, ?_⟩)
      · exact ⟨by simpa using hdom y.1 hy.1, by simpa using hdom y.1 hy.1⟩
      · rw [mem_preimage, mem_ball_zero_iff]
        convert heps
        rw [add_zero]
        rcases eq_or_ne y.2 0 with h0 | h0
        · simp [h0]
        · simp [axisBlow_of_ne p h0]
  obtain ⟨δ, hδ, hδΩ⟩ := nhds_basis_closedBall.mem_iff.1 hev
  have htube : IsCrossTube p lo hi δ eps dom φ := fun X hX t ht v hv _ ↦
    ⟨(hδΩ hv (X, t) ⟨hX, ht⟩).1, mem_ball_zero_iff.1 (hδΩ hv (X, t) ⟨hX, ht⟩).2⟩
  -- rows and heights which confine to it
  let g : (Fin (n + 1) → ℝ) × ℝ → ℝ := fun q ↦ F (q.1, pointParam)
  have hg : IsSmoothAlongFibres g univ := IsSmoothAlongFibres.of_contDiff_param
    (g := fun q : (Fin (n + 1) → ℝ) × ℝ ↦ F (q.1, pointParam))
    (hc.contDiff_height.comp (contDiff_fst.prodMk contDiff_const)) continuous_id univ
  have hsl : ∀ w, ContDiff ℝ ∞ fun u ↦ g (u, w) := fun _ ↦
    hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  set F₀ : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ F (u, pointParam)
  have hF₀ : IsSmoothAlongFibres (fun q : (Fin (n + 1) → ℝ) × Unit ↦ F₀ q.1) univ :=
    isSmoothAlongFibres_const_slice (hsl 0)
  obtain ⟨Λ, hΛ⟩ := exists_isSteepRows (p := p) hF₀ (fun _ ↦ hc.isAxisFunction pointParam)
    (lo := fun _ ↦ lo) (hi := fun _ ↦ hi) (W := fun _ ↦ 0) (δ := fun _ ↦ δ) (s := ()) hδ
  obtain ⟨ρ, hρ, hsides⟩ := exists_isSteepSides_zero (p := p) hF₀
    (fun _ ↦ hc.isAxisFunction pointParam) (lo := fun _ ↦ lo) (hi := fun _ ↦ hi)
    (δ := fun _ ↦ δ) (s := ()) hδ
  have hrows₁ : IsRowSteep p lo hi 0 δ 1 F₀ := ⟨one_pos, fun X hX t ht v hv hv' ↦ by
    have := hΛ.2 X hX t ht v hv hv'
    simp only [zero_add] at this ⊢
    exact mul_neg_of_pos_of_neg (by norm_num)
      (neg_of_mul_neg_right this (by linarith [hΛ.1]))⟩
  have hsides₁ : IsSideSteep p lo hi 0 δ ρ 1 F₀ :=
    IsSteepSides.mono hsides le_rfl (by norm_num) zero_le_one
  have hr₁ := ((isOpen_setOf_isRowSteep (p := p) (F := g) hg (lo := fun _ ↦ lo) (hi := fun _ ↦ hi)
    continuous_const continuous_const (W := id) continuous_id (δ := fun _ ↦ δ) continuous_const
    hsl).preimage (Continuous.prodMk_left (1 : ℝ))).mem_nhds hrows₁
  have hr₂ := ((isOpen_setOf_isSideSteep (p := p) (F := g) hg (lo := fun _ ↦ lo)
    (hi := fun _ ↦ hi) continuous_const continuous_const (W := id) continuous_id
    (δ := fun _ ↦ δ) continuous_const hsl).preimage
    (Continuous.prodMk_left (ρ, (1 : ℝ)))).mem_nhds hsides₁
  obtain ⟨r, hr, ⟨h₁, h₂⟩, h₃, h₄⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((((eventually_of_mem hr₁ fun _ h ↦ h).and
      (eventually_of_mem hr₂ fun _ h ↦ h)).and
        ((eventually_lt_nhds hδ).and (eventually_le_nhds hρ))).filter_mono
          nhdsWithin_le_nhds)).exists
  exact ⟨r, hr, δ, h₃, univ, dom, φ, F, sh, isOpen_univ, by simpa using hc, fun _ _ _ ↦ trivial,
    h₁, IsSteepSides.anti h₂ (le_of_lt hr) hρ h₄, htube⟩

/-- **It is open** in the parameter and the size, where the core meets the family compactly. -/
theorem isOpen_setOf_isCrossNarrow {lo hi eps : ExtSimplex l → ℝ} (hlo : Continuous lo)
    (hhi : Continuous hi) (heps : Continuous eps)
    (hZ : ∀ s, ∃ O ∈ 𝓝 s, IsCompact (σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O))) :
    IsOpen {q : ExtSimplex l × ℝ | IsCrossNarrow p σ Z q.1 (lo q.1) (hi q.1) (eps q.1) q.2} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨s₀, r₀⟩ ⟨hr₀, δ, hδ, W₀, dom, φ, F₀, sh₀, hW₀, hc, hZW,
    hrows, hsides, htube⟩ ↦ ?_
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨O₁, hO₁, hcomp⟩ := hZ s₀
  -- the core and the scaled points of the tube at the parameter
  let ι : ℝ × ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y ↦
    Pi.single p (lo s₀ + y.1 * (hi s₀ - lo s₀)) + y.2.1 • y.2.2
  let S : Set (ℝ × ℝ × (Fin (n + 1) → ℝ)) :=
    Icc 0 1 ×ˢ Icc 0 1 ×ˢ (closedBall 0 δ ∩ {v | v p = 0})
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_apply p) continuous_const)))
  have hscale : ∀ (X t : ℝ) {v : Fin (n + 1) → ℝ}, v p = 0 →
      CobordismGeneral.Generation.axisScale p t (Pi.single p X + v) = Pi.single p X + t • v :=
    fun X t v hv ↦ by simp [axisScale_apply, hv, axisCross_single, axisCross_eq_self p hv]
  have hι : Continuous ι := ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
    (continuous_const.add
    (continuous_fst.mul continuous_const))).add (continuous_snd.fst.smul continuous_snd.snd)
  have hιd : ∀ y ∈ S, (ι y, o.1) ∈ dom := fun y ⟨hτ, ht, hv, hv₀⟩ ↦ by
    have := (htube _ (by rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨y.1, hτ, rfl⟩)
      y.2.1 ht y.2.2 hv hv₀).1.2
    rwa [hscale _ _ hv₀] at this
  let C : Set (Fin (k + (n + 1)) → ℝ) := (fun z ↦ z.2.1) ''
    ((σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O₁)) ∩ {z | z.2.2 = s₀}) ∪ (fun y ↦ φ (ι y, o.1)) '' S
  have hC : IsCompact C :=
    ((hcomp.inter_right (isClosed_eq continuous_snd.snd continuous_const)).image
      continuous_snd.fst).union (hS.image_of_continuousOn
        (hc.contDiffOn.continuousOn.comp (hι.prodMk continuous_const).continuousOn hιd))
  have hCmem : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M ∧ y ∈ W₀ := by
    rintro _ (⟨⟨e, y, s⟩, ⟨⟨hy, hyZ, -⟩, rfl : s = s₀⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      exact ⟨hy, hZW y hy hyZ⟩
    · exact (hc.mem_iff _ o).2 ⟨_, hιd y hy, rfl⟩
  obtain ⟨V, dom', φ', F, sh, hV, hCV, hVW, hc', -, hFx, -, hφx⟩ :=
    exists_isBirthChart_near σ hW₀ hc hC (fun y hy ↦ (hCmem y hy).2) fun y hy ↦ (hCmem y hy).1
  obtain ⟨O, hO, hs₀, hcov⟩ := exists_isOpen_covering σ hO₁ hcomp hV fun y hy hyZ ↦
    hCV y (Or.inl ⟨((0 : Fin 0 → ℝ), y, s₀),
      ⟨⟨hy, hyZ, trivial, mem_of_mem_nhds hO₁⟩, rfl⟩, rfl⟩)
  have hιd' : ∀ y ∈ S, (ι y, s₀.1) ∈ dom' := fun y hy ↦ (hc'.mem_dom_of_slice hc hφx (hιd y hy)
    ⟨(hCmem _ (Or.inr ⟨y, hy, rfl⟩)).1, hCV _ (Or.inr ⟨y, hy, rfl⟩)⟩).1
  -- the tube of the chart nearby
  let f' := fun q ↦ horizontal k n (φ' q)
  let Ω : Set (ExtSimplex l × (Fin (n + 1) → ℝ) × ℝ) :=
    (fun z ↦ ((z.2.1, z.1.1, z.2.2) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ)) ⁻¹'
      blowDom p dom' ∩
    {z | (z.2.1, z.1.1, z.2.2) ∈ blowDom p dom' → ‖axisBlow p f' (z.2.1, z.1.1, z.2.2)‖ < eps z.1}
  have hj : Continuous fun z : ExtSimplex l × (Fin (n + 1) → ℝ) × ℝ ↦
      ((z.2.1, z.1.1, z.2.2) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ) := by fun_prop
  have hcont : ContinuousOn (fun z : ExtSimplex l × (Fin (n + 1) → ℝ) × ℝ ↦
      (‖axisBlow p f' (z.2.1, z.1.1, z.2.2)‖, eps z.1))
      ((fun z ↦ ((z.2.1, z.1.1, z.2.2) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ)) ⁻¹'
        blowDom p dom') :=
    ((contDiffOn_axisBlow hc'.isOpen
      ((horizontal k n).contDiff.comp_contDiffOn hc'.contDiffOn)).continuousOn.comp
        hj.continuousOn fun z hz ↦ hz).norm.prodMk (heps.comp continuous_fst).continuousOn
  have hev : ∀ y ∈ S, ∀ᶠ z : ExtSimplex l × ℝ × ℝ × (Fin (n + 1) → ℝ) in 𝓝 (s₀, y),
      (z.1, Pi.single p (lo z.1 + z.2.1 * (hi z.1 - lo z.1)) + z.2.2.2, z.2.2.1) ∈ Ω := by
    intro y hy
    obtain ⟨hτ, ht, hv, hv₀⟩ := hy
    replace hv₀ : y.2.2 p = 0 := hv₀
    set X := lo s₀ + y.1 * (hi s₀ - lo s₀)
    have hX : X ∈ uIcc (lo s₀) (hi s₀) := by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨y.1, hτ, by simp [X]⟩
    have hbd : ((Pi.single p X + y.2.2 : Fin (n + 1) → ℝ), s₀.1, y.2.1) ∈ blowDom p dom' := by
      constructor
      · simpa [hv₀, ι] using hιd' (y.1, 0, y.2.2) ⟨hτ, left_mem_Icc.2 zero_le_one, hv, hv₀⟩
      · rw [hscale X _ hv₀]
        exact hιd' y ⟨hτ, ht, hv, hv₀⟩
    have heq : axisBlow p f' (Pi.single p X + y.2.2, s₀.1, y.2.1) =
        axisBlow p (fun q ↦ horizontal k n (φ q)) (Pi.single p X + y.2.2, o.1, y.2.1) := by
      rcases eq_or_ne y.2.1 0 with h0 | h0
      · have he : (fun u ↦ f' (u, s₀.1)) =ᶠ[𝓝 (Pi.single p X)]
            fun u ↦ horizontal k n (φ (u, o.1)) :=
          (hc'.eventually_mem (by simpa [hv₀] using hbd.1)).mono fun u hu ↦
            congrArg (horizontal k n) (hφx _ hu rfl).2
        simp only [h0, axisBlow_zero, fibreDeriv, Pi.add_apply, Pi.single_eq_same, hv₀, add_zero]
        rw [he.fderiv_eq]
      · simp only [axisBlow_of_ne p h0, hscale X _ hv₀, f']
        rw [(hφx _ (by simpa [hscale X _ hv₀] using hbd.2) rfl).2,
          (hφx _ (by simpa using hbd.1) rfl).2]
    have hlt := (htube X hX y.2.1 ht y.2.2 hv hv₀).2
    rw [← heq] at hlt
    have hopen := hcont.isOpen_inter_preimage
      ((isOpen_blowDom p hc'.isOpen).preimage (by fun_prop))
      (isOpen_lt continuous_fst continuous_snd)
    have hcy : Continuous fun z : ExtSimplex l × ℝ × ℝ × (Fin (n + 1) → ℝ) ↦
        ((z.1, (Pi.single p (lo z.1 + z.2.1 * (hi z.1 - lo z.1)) + z.2.2.2 : Fin (n + 1) → ℝ),
          z.2.2.1) : ExtSimplex l × (Fin (n + 1) → ℝ) × ℝ) :=
      continuous_fst.prodMk ((((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
        ((hlo.comp continuous_fst).add (continuous_snd.fst.mul ((hhi.comp continuous_fst).sub
          (hlo.comp continuous_fst))))).add continuous_snd.snd.snd).prodMk continuous_snd.snd.fst)
    let z₀ : ExtSimplex l × (Fin (n + 1) → ℝ) × ℝ := (s₀, Pi.single p X + y.2.2, y.2.1)
    have hz₀ := hopen.mem_nhds (x := z₀) ⟨hbd, hlt⟩
    filter_upwards [hcy.continuousAt.eventually_mem (x := (s₀, y)) hz₀] with z hz
    exact ⟨hz.1, fun _ ↦ hz.2⟩
  -- steepness nearby
  let g : (Fin (n + 1) → ℝ) × (ExtSimplex l × ℝ) → ℝ := fun q ↦ F (q.1, q.2.1.1)
  have hg : IsSmoothAlongFibres g univ := IsSmoothAlongFibres.of_contDiff_param (g := F)
    hc'.contDiff_height (continuous_subtype_val.comp continuous_fst) univ
  have hsl : ∀ w, ContDiff ℝ ∞ fun u ↦ g (u, w) := fun w ↦
    hc'.contDiff_height.comp (contDiff_id.prodMk (contDiff_const (c := w.1.1)))
  have hr₁ := ((isOpen_setOf_isRowSteep (p := p) (F := g) hg (hlo.comp continuous_fst)
    (hhi.comp continuous_fst) (W := Prod.snd) continuous_snd (δ := fun _ ↦ δ) continuous_const
    hsl).preimage (Continuous.prodMk_left (1 : ℝ))).mem_nhds (x := (s₀, r₀)) (by
      show IsRowSteep p (lo s₀) (hi s₀) r₀ δ 1 fun u ↦ F (u, s₀.1)
      rwa [funext hFx])
  have hr₂ := ((isOpen_setOf_isSideSteep (p := p) (F := g) hg (hlo.comp continuous_fst)
    (hhi.comp continuous_fst) (W := Prod.snd) continuous_snd (δ := fun _ ↦ δ) continuous_const
    hsl).preimage (continuous_id.prodMk (continuous_snd.prodMk (continuous_const (y := (1 : ℝ))))
      : Continuous fun q : ExtSimplex l × ℝ ↦ (q, q.2, (1 : ℝ)))).mem_nhds (x := (s₀, r₀)) (by
      show IsSideSteep p (lo s₀) (hi s₀) r₀ δ r₀ 1 fun u ↦ F (u, s₀.1)
      rwa [funext hFx])
  have hr₃ := continuous_fst.tendsto (s₀, r₀) |>.eventually
    (hS.eventually_forall_of_forall_eventually (P := fun (s : ExtSimplex l) y ↦
      (s, Pi.single p (lo s + y.1 * (hi s - lo s)) + y.2.2, y.2.1) ∈ Ω) hev)
  filter_upwards [hr₁, hr₂, hr₃,
    continuous_snd.continuousAt.eventually (lt_mem_nhds hr₀),
    continuous_snd.continuousAt.eventually (gt_mem_nhds hδ),
    ((hO.preimage continuous_subtype_val).preimage continuous_fst).mem_nhds hs₀]
    with q hq₁ hq₂ hq₃ hq₄ hq₅ hqO
  refine ⟨hq₄, δ, hq₅, {y | (y, q.1.1) ∈ V}, _, _, _, _, hV.preimage (Continuous.prodMk_left _),
    hc'.member q.1, fun y hy hyZ ↦ hcov _ hy hqO hyZ, hq₁, hq₂, ?_⟩
  intro X hX t ht v hv hv₀
  rw [← segment_eq_uIcc, segment_eq_image'] at hX
  obtain ⟨τ, hτ, rfl⟩ := hX
  obtain ⟨hb, hlt⟩ := hq₃ (τ, t, v) ⟨hτ, ht, hv, hv₀⟩
  simp only [smul_eq_mul] at hb ⊢
  refine ⟨hb, lt_of_eq_of_lt (congrArg norm ?_) (hlt hb)⟩
  rcases eq_or_ne t 0 with h0 | h0 <;> simp [f', h0, axisBlow_of_ne p, fibreDeriv]

namespace SteepSetting

variable {X : SSet.{0}} (S : SteepSetting p X K) (eps : NaturalFunction X)

/-- **How near in rows and last time keeps the horizontal coordinates within `eps`, as margins.** -/
def crossMargins (hn : 1 ≤ n)
    (hspan : ∀ ⦃L⦄ (x : X.obj L) s,
      uIcc (S.lo.value x s) (S.hi.value x s) ⊆ foldSet (S.family x) s)
    (heps : ∀ ⦃L⦄ (x : X.obj L) s, 0 < eps.value x s) : SmoothMargins X ℝ where
  Allows _ x s r :=
    IsCrossNarrow p (S.family x) (S.core x) s (S.lo.value x s) (S.hi.value x s) (eps.value x s) r
  map_iff _ _ f x s r := by
    rw [S.core_map, S.lo.value_map, S.hi.value_map, eps.value_map]
    exact isCrossNarrow_preimage_iff _ (S.family_map f x) s
  isOpen _ x := isOpen_setOf_isCrossNarrow (S.lo.value x).continuous (S.hi.value x).continuous
    (eps.value x).continuous (S.isCompact_core x)
  convex _ x s := OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦ hb.anti (ha.1.trans_le hc.1) hc.2⟩
  exists_allows _ x s := exists_isCrossNarrow hn (S.hasMemberCharts x) (hspan x s) (heps x s)

end SteepSetting

end TangleGeneral.Higher
