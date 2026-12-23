import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union

/-!
# A pushed copy of a curve

A curve of a diagram without crossings has a copy that is pushed off it to one side: the copy is
isotopic to the curve by a family that moves this curve alone, and together with the diagram it
forms a diagram without crossings.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-! ### Auxiliary facts -/

/-- A property that is periodic for a loop and holds near each parameter in the unit interval
holds along the whole curve for small times. -/
private lemma eventually_forall_paramDomain {a : Bool} {Q : ℝ → ℝ → Prop}
    (hQ : a = false → ∀ θ t, ∀ k : ℤ, Q θ (t + k) → Q θ t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), z.2 ∈ paramDomain a → Q z.1 z.2) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ paramDomain a, Q θ t := by
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun θ t => t ∈ paramDomain a → Q θ t) h] with θ hθ t ht
  cases a
  · exact hQ rfl θ t (-⌊t⌋) (hθ _ ⟨by push_cast; linarith [Int.floor_le t],
      by push_cast; linarith [Int.lt_floor_add_one t]⟩ trivial)
  · exact hθ t ht ht

/-- Two curves, one of which may move, that are periodic for loops have a property for small
times along all pairs of inner parameters if they have it near each pair in the unit square. -/
private lemma eventually_forall_pairs {a a' : Bool} {Q : ℝ → ℝ → ℝ → Prop}
    (hQ : a = false → ∀ θ t u, ∀ k : ℤ, Q θ (t + k) u → Q θ t u)
    (hQ' : a' = false → ∀ θ t u, ∀ k : ℤ, Q θ t (u + k) → Q θ t u)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, p),
      z.2.1 ∈ innerDomain a → z.2.2 ∈ innerDomain a' → Q z.1 z.2.1 z.2.2) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ innerDomain a, ∀ u ∈ innerDomain a', Q θ t u := by
  filter_upwards [(isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun θ (p : ℝ × ℝ) => p.1 ∈ innerDomain a → p.2 ∈ innerDomain a' → Q θ p.1 p.2) h]
    with θ hθ t ht u hu
  have hk : ∀ (b : Bool) (x : ℝ), x ∈ innerDomain b →
      ∃ k : ℤ, (b = true → k = 0) ∧ x + k ∈ Icc (0 : ℝ) 1 ∧ x + k ∈ innerDomain b := by
    intro b x hx
    cases b
    · exact ⟨-⌊x⌋, fun h => absurd h (by decide), ⟨by push_cast; linarith [Int.floor_le x],
        by push_cast; linarith [Int.lt_floor_add_one x]⟩, trivial⟩
    · exact ⟨0, fun _ => rfl, by simpa using Ioo_subset_Icc_self hx, by simpa using hx⟩
  obtain ⟨k, hk₀, hk₁, hk₂⟩ := hk a t ht
  obtain ⟨l, hl₀, hl₁, hl₂⟩ := hk a' u hu
  have h1 := hθ (t + k, u + l) ⟨hk₁, hl₁⟩ hk₂ hl₂
  have h2 : Q θ t (u + l) := by
    rcases ha : a with _ | _
    · exact hQ ha θ t _ k h1
    · simpa [hk₀ ha] using h1
  rcases ha : a' with _ | _
  · exact hQ' ha θ t u l h2
  · simpa [hl₀ ha] using h2

/-- Vectors close to multiples of two directions, which do not point the same way, differ. -/
private lemma exists_slope_margin {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ r : ℝ, 0 < r → v ≠ r • w) :
    ∃ ε > (0 : ℝ), ∀ (X : EuclideanSpace ℝ (Fin 2)) (τ σ : ℝ), 0 < τ → 0 ≤ σ →
      ‖X - τ • v‖ ≤ ε * τ → ‖X - σ • w‖ ≤ ε * σ → False := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, r • v - (1 - r) • w ≠ 0 := by
    intro r hr he
    rcases eq_or_lt_of_le hr.1 with rfl | h0
    · simp at he; exact hw he
    rcases eq_or_lt_of_le hr.2 with rfl | h1
    · simp at he; exact hv he
    refine h ((1 - r) / r) (div_pos (sub_pos.2 h1) h0) ?_
    rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 he, inv_smul_smul₀ h0.ne']
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun r : ℝ => ‖r • v - (1 - r) • w‖) (by fun_prop)
  refine ⟨‖r₀ • v - (1 - r₀) • w‖ / 2, half_pos (norm_pos_iff.2 (hpos r₀ hr₀)),
    fun X τ σ hτ hσ hX hX' => ?_⟩
  have hsum : 0 < τ + σ := by linarith
  have h1 := norm_sub_le_norm_sub_add_norm_sub (τ • v) X (σ • w)
  rw [norm_sub_rev] at hX
  have h2 := hmin (show τ / (τ + σ) ∈ Icc (0 : ℝ) 1 from
    ⟨by positivity, (div_le_one hsum).2 (by linarith)⟩)
  have h3 : τ • v - σ • w = (τ + σ) • ((τ / (τ + σ)) • v - (1 - τ / (τ + σ)) • w) := by
    rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_sub,
      mul_div_cancel₀ _ hsum.ne', mul_one, add_sub_cancel_left]
  rw [h3, norm_smul, Real.norm_of_nonneg hsum.le] at h1
  have h4 : ‖r₀ • v - (1 - r₀) • w‖ ≤ ‖(τ / (τ + σ)) • v - (1 - τ / (τ + σ)) • w‖ := h2
  nlinarith [norm_pos_iff.2 (hpos r₀ hr₀)]

/-- The end velocity of an arc in the chart at the end. -/
private lemma hasDerivWithinAt_chart_end {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) (b : Bool) :
    HasDerivWithinAt (chartCoords (c (endParam b)) ∘ c)
      ((bif b then (-1 : ℝ) else 1) • endVelocity S c b) (Icc 0 1) (endParam b) := by
  have h := PlaneCoords.hasDerivWithinAt_comp (κ := chartCoords (c (endParam b))) hc
    (endParam_mem_paramDomain b) (mem_chartCoords_source _)
  rw [chartCoords_differential_self] at h
  cases b <;> simpa [endVelocity, paramDomain] using h

/-- Near its end an arc is linear to first order. -/
private lemma eventually_linear {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] endParam b,
      c t ∈ (chartCoords (c (endParam b))).source ∧
      ‖chartCoords (c (endParam b)) (c t) - chartCoords (c (endParam b)) (c (endParam b)) -
          |t - endParam b| • endVelocity S c b‖ ≤ ε * |t - endParam b| := by
  filter_upwards [(hasDerivWithinAt_iff_isLittleO.1 (hasDerivWithinAt_chart_end hc b)).bound hε,
    (hc.continuousOn _ (endParam_mem_paramDomain b)).eventually
      ((chartCoords (c (endParam b))).open_source.mem_nhds (mem_chartCoords_source _)),
    self_mem_nhdsWithin] with t ht hs hI
  refine ⟨hs, ?_⟩
  have e : |t - endParam b| • endVelocity S c b =
      (t - endParam b) • (bif b then (-1 : ℝ) else 1) • endVelocity S c b := by
    rw [smul_smul]
    congr 1
    cases b
    · simp [endParam, abs_of_nonneg hI.1]
    · simp [endParam, abs_of_nonpos (sub_nonpos.2 hI.2)]
  rw [e]
  simpa [Real.norm_eq_abs] using ht

namespace CurveDiagram

/-- Diagrams without crossings and without common inner points or common end directions form a
diagram without crossings. -/
lemma IsCrossingless.exists_union {A B : CurveDiagram S} (hA : A.IsCrossingless)
    (hB : B.IsCrossingless)
    (hdisj : ∀ i j, ∀ s ∈ innerDomain (A.isArc i), ∀ t ∈ innerDomain (B.isArc j),
      A.curve i s ≠ B.curve j t)
    (hends : ∀ i j, A.isArc i = true → B.isArc j = true → ∀ a b,
      A.curve i (endParam a) = B.curve j (endParam b) →
      ∀ r : ℝ, 0 < r → endVelocity S (A.curve i) a ≠ r • endVelocity S (B.curve j) b) :
    ∃ h : A.IsInGeneralPosition B, h.union.IsCrossingless := by
  set arc := Fin.append A.isArc B.isArc
  set c := Fin.append A.curve B.curve
  have key : ∀ i j, ∀ s ∈ innerDomain (arc i), ∀ t ∈ innerDomain (arc j),
      c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k := by
    intro i j s hs t ht e
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [arc, c, Fin.append_left] at hs ht e
        exact (hA i j s hs t ht e).imp_left (congrArg _)
      | right j =>
        simp only [arc, c, Fin.append_left, Fin.append_right] at hs ht e
        exact absurd e (hdisj i j s hs t ht)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [arc, c, Fin.append_left, Fin.append_right] at hs ht e
        exact absurd e.symm (hdisj j i t ht s hs)
      | right j =>
        simp only [arc, c, Fin.append_right] at hs ht e
        exact (hB i j s hs t ht e).imp_left (congrArg _)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -, -, a₈⟩ := A.isTransverse
  obtain ⟨b₁, b₂, b₃, b₄, b₅, -, -, b₈⟩ := B.isTransverse
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun i j s hs t ht e hne => absurd (key i j s hs t ht e) hne,
    fun i j k r hr s hs t _ e _ => .inl (key i j r hr s hs e), ?_⟩, key⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using a₁ i
    | right i => simpa [arc, c] using b₁ i
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using a₂ i
    | right i => simpa [arc, c] using b₂ i
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using a₃ i
    | right i => simpa [arc, c] using b₃ i
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using a₄ i
    | right i => simpa [arc, c] using b₄ i
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using a₅ i
    | right i => simpa [arc, c] using b₅ i
  · intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact fun hi hj a b e hne => a₈ i j hi hj a b e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact fun hi hj a b e _ => hends i j hi hj a b e
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        intro hi hj a b e _ r hr h
        refine hends j i hj hi b a e.symm r⁻¹ (inv_pos.2 hr) ?_
        rw [h, inv_smul_smul₀ hr.ne']
      | right j =>
        simp only [Fin.append_right]
        exact fun hi hj a b e hne => b₈ i j hi hj a b e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩

variable {G : CurveDiagram S} {i : Fin G.numCurves} {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier}

/-- An inner parameter has a neighbourhood on which the family is a regular embedding into the
interior away from the marked points. -/
private lemma exists_nhds_inner (h : IsPushFamily (G.isArc i) (G.curve i) ρ Φ)
    (hli : ∀ t ∈ innerDomain (G.isArc i), LinearIndependent ℝ
      ![curveVelocityWithin S (G.isArc i) (G.curve i) t, sideVelocity S Φ t])
    {t₀ : ℝ} (ht₀ : t₀ ∈ innerDomain (G.isArc i)) :
    ∃ U ∈ 𝓝 ((0 : ℝ), t₀), (InjOn (fun z : ℝ × ℝ => Φ z.1 z.2) U) ∧ ∀ z ∈ U,
      z.1 ∈ Ioo (-ρ) ρ ∧ z.2 ∈ innerDomain (G.isArc i) ∧
      (𝓡∂ 2).IsInteriorPoint (Φ z.1 z.2) ∧ Φ z.1 z.2 ∉ S.marked ∧
      curveVelocityWithin S (G.isArc i) (Φ z.1) z.2 ≠ 0 := by
  set a := G.isArc i
  set c := G.curve i
  set κ := chartCoords (c t₀)
  have htP := innerDomain_subset _ ht₀
  set O : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ innerDomain a
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_innerDomain a)
  have hmemO : ((0 : ℝ), t₀) ∈ O := ⟨h.zero_mem, ht₀⟩
  have hOD : O ⊆ Ioo (-ρ) ρ ×ˢ paramDomain a := prod_mono subset_rfl (innerDomain_subset a)
  have hΦ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Φ z.1 z.2) (0, t₀) :=
    h.contMDiffOn.contMDiffAt (mem_of_superset (hO.mem_nhds hmemO) hOD)
  have e0 : Φ 0 t₀ = c t₀ := h.zero htP
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => κ (Φ z.1 z.2)
  have hF : ContDiffAt ℝ ∞ F (0, t₀) := by
    have := ((κ.contMDiffOn_toFun _ (mem_chartCoords_source _)).contMDiffAt
      (κ.open_source.mem_nhds (mem_chartCoords_source _))).comp_of_eq hΦ e0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiffAt
  have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀), z ∈ O ∧ Φ z.1 z.2 ∈ κ.source ∧ DifferentiableAt ℝ F z := by
    filter_upwards [hO.mem_nhds hmemO, hΦ.continuousAt.eventually
      (κ.open_source.mem_nhds (show Φ 0 t₀ ∈ κ.source by rw [e0]; exact mem_chartCoords_source _)),
      (hF.of_le (m := 1) (by simp)).eventually (by simp)] with z h1 h2 h3
    exact ⟨h1, h2, h3.differentiableAt one_ne_zero⟩
  have hcurve : ∀ θ ∈ Ioo (-ρ) ρ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Φ θ) (paramDomain a) :=
    fun θ hθ => h.contMDiffOn.comp (f := fun t => (θ, t))
      (contMDiffOn_const.prodMk contMDiffOn_id) fun t ht => ⟨hθ, ht⟩
  have hvel : ∀ z ∈ O, Φ z.1 z.2 ∈ κ.source → DifferentiableAt ℝ F z →
      κ.differential (Φ z.1 z.2) (curveVelocityWithin S a (Φ z.1) z.2) = fderiv ℝ F z (0, 1) := by
    intro z hz hs hd
    refine PlaneCoords.differential_velocity_eq (hcurve _ hz.1) (innerDomain_subset _ hz.2) hs ?_
    exact (hd.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk
      (hasDerivAt_id z.2))).hasDerivWithinAt
  have h01 : fderiv ℝ F (0, t₀) (0, 1) = curveVelocityWithin S a c t₀ := by
    have := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ (0 : ℝ)).prodMk (hasDerivAt_id t₀))
    rw [← chartCoords_differential_self (c t₀) (curveVelocityWithin S a c t₀)]
    refine (PlaneCoords.differential_velocity_eq (G.isTransverse.contMDiffOn i) htP
      (mem_chartCoords_source _) (this.hasDerivWithinAt.congr (fun t ht => ?_) ?_)).symm
    · simp [F, Function.comp_apply, h.zero ht, c, κ]
    · simp [F, Function.comp_apply, e0, c, κ]
  have h10 : fderiv ℝ F (0, t₀) (1, 0) = sideVelocity S Φ t₀ := by
    have := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t₀))
    rw [← chartCoords_differential_self (c t₀) (sideVelocity S Φ t₀)]
    exact this.unique (h.hasDerivAt_sideVelocity htP (mem_chartCoords_source _))
  have hinj : Function.Injective (fderiv ℝ F (0, t₀)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hz' : fderiv ℝ F (0, t₀) z = 0 := hz
    rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul, h01, h10, add_comm] at hz'
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hli t₀ ht₀) _ _ hz'
    exact Prod.ext h2 h1
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ F (0, t₀)).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
      ).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt F (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (0, t₀) :=
    hF.hasStrictFDerivAt' (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  obtain ⟨V, hV, hVeq⟩ : ∃ V ∈ 𝓝 ((0 : ℝ), t₀), ∀ z ∈ V, hL.localInverse F L (0, t₀) (F z) = z :=
    ⟨_, hL.eventually_left_inverse, fun _ hz => hz⟩
  have hne : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀), fderiv ℝ F z (0, 1) ≠ 0 := by
    refine (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ((0 : ℝ), (1 : ℝ))).continuous
      ).continuousAt.comp (hF.fderiv_right (m := 0) (by simp)).continuousAt).eventually_ne ?_
    show fderiv ℝ F (0, t₀) (0, 1) ≠ 0
    rw [h01]
    exact G.isTransverse.2.2.1 i t₀ htP
  have hint : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀), (𝓡∂ 2).IsInteriorPoint (Φ z.1 z.2) ∧
      Φ z.1 z.2 ∉ S.marked := by
    refine hΦ.continuousAt.eventually ((IsOpen.mem_nhds (((𝓡∂ 2).isOpen_interior (n := ∞)
      (by simp)).inter S.marked.finite_toSet.isClosed.isOpen_compl) ?_))
    show Φ 0 t₀ ∈ _
    rw [e0]
    exact ⟨G.isTransverse.isInteriorPoint ht₀, G.isTransverse.notMem_marked ht₀⟩
  refine ⟨V ∩ {z | (z ∈ O ∧ Φ z.1 z.2 ∈ κ.source ∧ DifferentiableAt ℝ F z) ∧
      fderiv ℝ F z (0, 1) ≠ 0 ∧ (𝓡∂ 2).IsInteriorPoint (Φ z.1 z.2) ∧ Φ z.1 z.2 ∉ S.marked},
    inter_mem hV (hev.and (hne.and hint)), fun z hz w hw e => ?_, fun z hz => ?_⟩
  · exact (hVeq z hz.1).symm.trans ((congrArg _ (congrArg κ e)).trans (hVeq w hw.1))
  · obtain ⟨-, ⟨hzO, hs, hd⟩, hne, hi, hm⟩ := hz
    exact ⟨hzO.1, hzO.2, hi, hm, fun h0 => hne (by rw [← hvel z hzO hs hd, h0, map_zero])⟩

/-- The end of an arc has a neighbourhood on which each member of the family is a regular
embedding that meets neither the marked points nor the arc away from the end. -/
private lemma exists_nhds_end (h : IsPushFamily (G.isArc i) (G.curve i) ρ Φ)
    (ha : G.isArc i = true) (b : Bool) {ν : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hν : LinearIndependent ℝ ![endVelocity S (G.curve i) b, ν])
    (hνb : (𝓡∂ 2).IsBoundaryPoint (G.curve i (endParam b)) → ν 0 = 0)
    (hform : ∀ θ ∈ Ioo (-ρ) ρ, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ r →
      G.curve i t ∈ (chartCoords (G.curve i (endParam b))).source ∧
      Φ θ t ∈ (chartCoords (G.curve i (endParam b))).source ∧
      chartCoords (G.curve i (endParam b)) (Φ θ t) =
        chartCoords (G.curve i (endParam b)) (G.curve i t) + (θ * |t - endParam b|) • ν) :
    ∃ δ > (0 : ℝ), ∀ θ, |θ| < δ → θ ∈ Ioo (-ρ) ρ ∧
      endVelocity S (Φ θ) b = endVelocity S (G.curve i) b + θ • ν ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| < δ →
        curveVelocityWithin S true (Φ θ) t ≠ 0 ∧
        (t ≠ endParam b → (𝓡∂ 2).IsInteriorPoint (Φ θ t) ∧ Φ θ t ∉ S.marked) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - endParam b| < δ →
          (Φ θ t = Φ θ u → t = u) ∧ (θ ≠ 0 → t ≠ endParam b → Φ θ t ≠ G.curve i u) := by
  set c := G.curve i
  set e := endParam b
  set κ := chartCoords (c e)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true) := ha ▸ G.isTransverse.contMDiffOn i
  have heI : e ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain b
  set v := endVelocity S c b
  set sg : ℝ := bif b then -1 else 1
  have hsg : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| = sg * (t - e) := fun t ht => by
    cases b
    · simp [sg, e, endParam, abs_of_nonneg ht.1]
    · simp [sg, e, endParam, abs_of_nonpos (sub_nonpos.2 ht.2)]
  have hvν : frameDet v ν ≠ 0 := fun h0 => by
    have := LinearIndependent.pair_iff.1 hν (ν 1) (-(v 1)) ?_
    · have hν0 : ν ≠ 0 := hν.ne_zero 1
      have := LinearIndependent.pair_iff.1 hν (ν 0) (-(v 0)) ?_
      · exact hν0 (by ext k; fin_cases k <;> simp_all)
      · ext k
        fin_cases k <;> simp [frameDet] at h0 ⊢ <;> linarith
    · ext k
      fin_cases k <;> simp [frameDet] at h0 ⊢ <;> linarith
  set g : ℝ → ℝ := fun t => frameDet (κ (c t)) ν
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun z => frameDet z ν
      map_add' := fun x y => by simp [frameDet]; ring
      map_smul' := fun m x => by simp [frameDet]; ring }
  have hℓ : ∀ z, ℓ z = frameDet z ν := fun z => rfl
  have hℓν : ℓ ν = 0 := by rw [hℓ, frameDet]; ring
  -- a short interval on which the coordinate across `ν` is regular
  have hcont := continuousWithinAt_differential_velocity hc κ
    (endParam_mem_paramDomain b) (mem_chartCoords_source _)
  have hne : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] e,
      ℓ (κ.differential (c t) (curveVelocityWithin S true c t)) ≠ 0 := by
    refine (ℓ.continuous.continuousAt.comp_continuousWithinAt hcont).eventually_ne ?_
    show ℓ (κ.differential (c e) (curveVelocityWithin S true c e)) ≠ 0
    rw [chartCoords_differential_self, hℓ]
    intro h0
    apply hvν
    simp only [frameDet, v, endVelocity, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination (bif b then (-1 : ℝ) else 1) * h0
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hne
  -- the marked points other than the end stay away
  have hfar : ∀ᶠ z in 𝓝 ((0 : ℝ), e), z.1 ∈ Ioo (-ρ) ρ → z.2 ∈ Icc (0 : ℝ) 1 →
      Φ z.1 z.2 ∉ (S.marked : Set S.carrier) \ {c e} ∧
      (¬(𝓡∂ 2).IsBoundaryPoint (c e) → (𝓡∂ 2).IsInteriorPoint (Φ z.1 z.2)) := by
    have hc0 := h.contMDiffOn.continuousOn (0, e) ⟨h.zero_mem, by rw [ha]; exact heI⟩
    have e0 : Φ 0 e = c e := h.zero (by rw [ha]; exact heI)
    have h1 : ∀ᶠ y in 𝓝 (Φ 0 e), y ∉ (S.marked : Set S.carrier) \ {c e} := by
      rw [e0]
      exact (S.marked.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    have h2 : ∀ᶠ y in 𝓝 (Φ 0 e), ¬(𝓡∂ 2).IsBoundaryPoint (c e) → (𝓡∂ 2).IsInteriorPoint y := by
      by_cases hb : (𝓡∂ 2).IsBoundaryPoint (c e)
      · exact .of_forall fun _ h => absurd hb h
      · rw [e0]
        exact mem_of_superset (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds
          (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right hb)) fun _ h _ => h
    refine (eventually_nhdsWithin_iff.1 (hc0.eventually (h1.and h2))).mono fun z hz h₁ h₂ =>
      hz ⟨h₁, by rw [ha]; exact h₂⟩
  obtain ⟨δ₁, hδ₁, hfar⟩ := Metric.eventually_nhds_iff_ball.1 hfar
  set δ := min (min ρ r) (min δ₀ (min δ₁ (1 / 2)))
  have hδ : 0 < δ := lt_min (lt_min h.pos hr) (lt_min hδ₀ (lt_min hδ₁ (by norm_num)))
  have hδ₁' : δ ≤ δ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hJ : ∀ t, |t - e| < δ → |t - e| ≤ r ∧ t ∈ Metric.ball e δ₀ := fun t ht =>
    ⟨(ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le, by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  -- the coordinate across `ν` is injective on the interval
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < δ → ∀ u ∈ Icc (0 : ℝ) 1, |u - e| < δ →
      g t = g u → t = u := by
    intro t ht htd u hu hud heq
    by_contra hne'
    wlog hlt : t < u generalizing t u
    · exact this u hu hud t ht htd heq.symm (Ne.symm hne') ((not_lt.1 hlt).lt_of_ne (Ne.symm hne'))
    have hsub : ∀ x ∈ Icc t u, x ∈ Icc (0 : ℝ) 1 ∧ |x - e| < δ := fun x hx =>
      ⟨⟨ht.1.trans hx.1, hx.2.trans hu.2⟩, abs_lt.2
        ⟨by linarith [(abs_lt.1 htd).1, hx.1], by linarith [(abs_lt.1 hud).2, hx.2]⟩⟩
    have hd : ∀ x ∈ Icc t u, HasDerivWithinAt g
        (ℓ (κ.differential (c x) (curveVelocityWithin S true c x))) (Icc 0 1) x := fun x hx => by
      obtain ⟨hxI, hxd⟩ := hsub x hx
      exact ℓ.hasFDerivAt.comp_hasDerivWithinAt x (PlaneCoords.hasDerivWithinAt_comp hc hxI
        (hform 0 h.zero_mem x hxI (hJ x hxd).1).1)
    obtain ⟨z, hz, h0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun x hx => (hd x hx).continuousWithinAt.mono fun y hy => (hsub y hy).1) heq
      fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds (ht.1.trans_lt hx.1) (hx.2.trans_le hu.2))
    obtain ⟨hzI, hzd⟩ := hsub z (Ioo_subset_Icc_self hz)
    exact hball ⟨(hJ z hzd).2, hzI⟩ h0
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  have hθρ : θ ∈ Ioo (-ρ) ρ := abs_lt.1 (hθ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Φ θ) (paramDomain true) :=
    h.contMDiffOn.comp (f := fun t => (θ, t)) (contMDiffOn_const.prodMk contMDiffOn_id)
      fun t ht => ⟨hθρ, by rw [ha]; exact ht⟩
  have hend : Φ θ e = c e := h.ends ha θ b
  have hgΦ : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < δ → ℓ (κ (Φ θ t)) = g t := fun t ht htd => by
    rw [(hform θ hθρ t ht (hJ t htd).1).2.2, map_add, map_smul, hℓν, smul_zero, add_zero]
    rfl
  -- the velocities in coordinates
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < δ → HasDerivWithinAt (κ ∘ Φ θ)
      (κ.differential (c t) (curveVelocityWithin S true c t) + (θ * sg) • ν) (Icc 0 1) t := by
    intro t ht htd
    have hl : HasDerivWithinAt (fun u => θ * (sg * (u - e))) (θ * sg) (Icc 0 1) t := by
      simpa using (((hasDerivWithinAt_id t _).sub_const e).const_mul sg).const_mul θ
    refine ((PlaneCoords.hasDerivWithinAt_comp hc ht
      (hform 0 h.zero_mem t ht (hJ t htd).1).1).add (hl.smul_const ν)).congr_of_eventuallyEq
      ?_ ?_
    · have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, |u - e| < δ :=
        mem_nhdsWithin_of_mem_nhds ((Continuous.continuousAt (f := fun u : ℝ => |u - e|)
          (by fun_prop)).eventually (gt_mem_nhds htd))
      filter_upwards [hev, self_mem_nhdsWithin] with u hu huI
      simp only [Pi.add_apply, Function.comp_apply, (hform θ hθρ u huI (hJ u hu).1).2.2,
        hsg u huI]
    · simp only [Pi.add_apply, Function.comp_apply, (hform θ hθρ t ht (hJ t htd).1).2.2, hsg t ht]
  refine ⟨hθρ, ?_, fun t ht htd => ⟨?_, fun hte => ?_, fun u hu hud => ⟨fun he => ?_, ?_⟩⟩⟩
  · have h1 := hder e heI (by simpa using hδ)
    have h2 : curveVelocityWithin S true (Φ θ) e =
        curveVelocityWithin S true c e + (θ * sg) • ν := by
      refine curveVelocityWithin_eq heI (hsm.continuousOn e heI) ?_
      rw [chartCoords_differential_self] at h1
      rw [hend]
      exact h1
    cases b
    · simp [endVelocity, h2, v, sg, e]
    · simp [endVelocity, h2, v, sg, e, smul_add]
  · refine PlaneCoords.velocity_ne_zero hsm ht (hform θ hθρ t ht (hJ t htd).1).2.1
      (hder t ht htd) fun h0 => hball ⟨(hJ t htd).2, ht⟩ ?_
    have := congrArg ℓ h0
    rwa [map_add, map_smul, hℓν, smul_zero, add_zero, map_zero] at this
  · have hti : t ∈ innerDomain (G.isArc i) := by
      rw [ha]
      have hd := abs_lt.1 htd
      refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h1 => ?_⟩ <;>
        cases b <;> simp only [e, endParam, Bool.cond_true, Bool.cond_false] at hd hte <;>
        first
          | exact hte h0.symm
          | exact hte h1
          | linarith
    obtain ⟨hcs, hΦs, hform'⟩ := hform θ hθρ t ht (hJ t htd).1
    obtain ⟨hm, hi⟩ := hfar (θ, t) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      exact ⟨hθ.trans_le hδ₁', htd.trans_le hδ₁'⟩) hθρ ht
    refine ⟨?_, fun hmem => hm ⟨hmem, fun he => hte ?_⟩⟩
    · by_cases hb : (𝓡∂ 2).IsBoundaryPoint (c e)
      · rw [isInteriorPoint_iff_chartCoords hΦs, hform']
        simpa [hνb hb] using (isInteriorPoint_iff_chartCoords hcs).1
          (G.isTransverse.isInteriorPoint hti)
      · exact hi hb
    · refine hg t ht htd e heI (by simpa using hδ) ?_
      rw [← hgΦ t ht htd, show Φ θ t = c e from he]
      rfl
  · refine hg t ht htd u hu hud ?_
    rw [← hgΦ t ht htd, ← hgΦ u hu hud, he]
  · intro hθ0 hte he
    have htu : t = u := hg t ht htd u hu hud (by rw [← hgΦ t ht htd, he]; rfl)
    have h3 := (hform θ hθρ t ht (hJ t htd).1).2.2
    rw [he, ← htu, left_eq_add, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact hte (sub_eq_zero.1 (abs_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hθ0)))
    · exact hν.ne_zero 1 h3

/-- A curve of a diagram without crossings has a copy pushed off it: a family that moves this curve
alone takes it to a curve which together with the diagram forms a diagram without crossings. -/
theorem IsCrossingless.exists_pushOff (hG : G.IsCrossingless) (i : Fin G.numCurves) :
    ∃ (C : CurveDiagram S) (Φ : Fin G.numCurves → ℝ → ℝ → S.carrier), G.IsFamilyFrom Φ ∧
      (∀ j, j ≠ i → ∀ s, EqOn (Φ j s) (G.curve j) (paramDomain (G.isArc j))) ∧
      C.numCurves = 1 ∧ C.image = Φ i 1 '' paramDomain (G.isArc i) ∧
      C.IsIsotopic (G.single i) ∧
      ∃ h : G.IsInGeneralPosition C, h.union.IsCrossingless := by
  classical
  obtain ⟨hT₁, hT₂, hT₃, hT₄, hT₅, -, -, hT₈⟩ := G.isTransverse
  obtain ⟨ρ, Φ, h, hli, hends⟩ := exists_pushFamily (hT₂ i) (hT₁ i) (hT₃ i)
    (fun t ht => (hT₅ i t ht).1) (fun ha b hb => (hT₄ i ha b).2 hb)
  set a := G.isArc i
  set c := G.curve i
  choose ν r hr hν hνb hform using hends
  have hIcc : ∀ {b : Bool}, Icc (0 : ℝ) 1 ⊆ paramDomain b := by
    intro b; cases b <;> simp [paramDomain]
  have hcurve : ∀ θ ∈ Ioo (-ρ) ρ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Φ θ) (paramDomain a) :=
    fun θ hθ => h.contMDiffOn.comp (f := fun t => (θ, t))
      (contMDiffOn_const.prodMk contMDiffOn_id) fun t ht => ⟨hθ, ht⟩
  have hshift : a = false → ∀ θ t, ∀ k : ℤ, Φ θ (t + k) = Φ θ t := fun ha θ t k => by
    simpa using (h.periodic ha θ).int_mul k t
  have hendsNhds : ∀ (ha : a = true) (b : Bool), ∃ δ > (0 : ℝ), ∀ θ, |θ| < δ →
      θ ∈ Ioo (-ρ) ρ ∧ endVelocity S (Φ θ) b = endVelocity S c b + θ • ν ha b ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| < δ →
        curveVelocityWithin S true (Φ θ) t ≠ 0 ∧
        (t ≠ endParam b → (𝓡∂ 2).IsInteriorPoint (Φ θ t) ∧ Φ θ t ∉ S.marked) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, |u - endParam b| < δ →
          (Φ θ t = Φ θ u → t = u) ∧ (θ ≠ 0 → t ≠ endParam b → Φ θ t ≠ c u) :=
    fun ha b => exists_nhds_end h ha b (hr ha b) (hν ha b) (hνb ha b) (hform ha b)
  have hball : ∀ (e : ℝ) {δ : ℝ}, 0 < δ → ∀ᶠ z : ℝ × ℝ in 𝓝 (0, e), |z.1| < δ ∧ |z.2 - e| < δ := by
    intro e δ hδ
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), e) hδ] with z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    simpa [Real.dist_eq] using hz
  have hnear : ∀ t₀ ∈ paramDomain a, ∀ O ∈ 𝓝 (c t₀), ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t₀),
      z.1 ∈ Ioo (-ρ) ρ → z.2 ∈ paramDomain a → Φ z.1 z.2 ∈ O := fun t₀ ht₀ O hO =>
    (eventually_nhdsWithin_iff.1 ((h.contMDiffOn.continuousOn (0, t₀) ⟨h.zero_mem, ht₀⟩).eventually
      (show ∀ᶠ y in 𝓝 (Φ 0 t₀), y ∈ O by rw [h.zero ht₀]; exact hO))).mono
        fun z hz h₁ h₂ => hz ⟨h₁, h₂⟩
  have hlin : ∀ (ha : a = true) (b : Bool), ∀ ε > (0 : ℝ), ∀ᶠ z : ℝ × ℝ in 𝓝 (0, endParam b),
      z.2 ∈ Icc (0 : ℝ) 1 →
        Φ z.1 z.2 ∈ (chartCoords (c (endParam b))).source ∧
        ‖chartCoords (c (endParam b)) (Φ z.1 z.2) - chartCoords (c (endParam b)) (c (endParam b)) -
          |z.2 - endParam b| • endVelocity S c b‖ ≤ ε * |z.2 - endParam b| := by
    intro ha b ε hε
    have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] endParam b, _ :=
      eventually_linear (ha ▸ hT₂ i : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) b
        (half_pos hε)
    have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), |θ| * ‖ν ha b‖ < ε / 2 :=
      (Continuous.continuousAt (by fun_prop)).eventually (gt_mem_nhds (by simpa using half_pos hε))
    filter_upwards [hball (endParam b) (hr ha b),
      continuous_snd.continuousAt.eventually (eventually_nhdsWithin_iff.1 h1),
      continuous_fst.continuousAt.eventually h2,
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2)]
      with ⟨θ, t⟩ hd hl hsmall hθ ht
    obtain ⟨-, hs, he⟩ := hform ha b θ hθ t ht hd.2.le
    refine ⟨hs, ?_⟩
    rw [he, add_sub_right_comm, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖(θ * |t - endParam b|) • ν ha b‖ ≤ ε / 2 * |t - endParam b| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_abs, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)
    have := (hl ht).2
    dsimp only at this ⊢
    linarith
  have hmarked : ∀ {j : Fin G.numCurves} {t}, t ∈ paramDomain (G.isArc j) →
      t ∉ innerDomain (G.isArc j) → G.isArc j = true ∧ ∃ b, t = endParam b :=
    fun ht hni => (mem_innerDomain_or_eq_endParam ht).resolve_left hni
  have hinner : ∀ {j : Fin G.numCurves} {t₀ u₀}, t₀ ∈ innerDomain a →
      u₀ ∈ paramDomain (G.isArc j) → G.curve j u₀ = c t₀ →
      j = i ∧ ∃ k : ℤ, u₀ = t₀ + k ∧ (a = true → k = 0) := by
    intro j t₀ u₀ ht hu he
    have hu' : u₀ ∈ innerDomain (G.isArc j) := by
      by_contra hni
      obtain ⟨hj, b, rfl⟩ := hmarked hu hni
      refine (hT₅ i t₀ ht).2 ?_
      rw [show G.curve i t₀ = G.curve j (endParam b) from he.symm]
      exact (hT₄ j hj b).1
    obtain ⟨rfl, k, hk⟩ := hG i j t₀ ht u₀ hu' he.symm
    refine ⟨rfl, k, hk, fun ha => ?_⟩
    change G.isArc i = true at ha
    change t₀ ∈ innerDomain (G.isArc i) at ht
    rw [ha] at ht hu'
    have h1 : t₀ ∈ Ioo (0 : ℝ) 1 := ht
    have h2 : u₀ ∈ Ioo (0 : ℝ) 1 := hu'
    have l1 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
    have l2 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast l1, by exact_mod_cast l2⟩
    omega
  -- members for small times are regular curves of the interior
  have hreg : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ paramDomain a, θ ∈ Ioo (-ρ) ρ →
      curveVelocityWithin S a (Φ θ) t ≠ 0 ∧
      (t ∈ innerDomain a → (𝓡∂ 2).IsInteriorPoint (Φ θ t) ∧ Φ θ t ∉ S.marked) := by
    refine eventually_forall_paramDomain (fun ha θ t k hQ hθ => ?_) fun t₀ ht₀ => ?_
    · have hQ := hQ hθ
      rw [hshift ha] at hQ
      rw [ha] at hQ ⊢
      rw [curveVelocityWithin_add_intCast (ha ▸ hcurve θ hθ) (h.periodic ha θ)] at hQ
      exact ⟨hQ.1, fun _ => hQ.2 trivial⟩
    rcases mem_innerDomain_or_eq_endParam (hIcc ht₀ : t₀ ∈ paramDomain a) with ht | ⟨ha, b, rfl⟩
    · obtain ⟨U, hU, -, hgood⟩ := exists_nhds_inner h hli ht
      filter_upwards [hU] with z hz _ _
      exact ⟨(hgood z hz).2.2.2.2, fun _ => ⟨(hgood z hz).2.2.1, (hgood z hz).2.2.2.1⟩⟩
    · obtain ⟨δ, hδ, hgood⟩ := hendsNhds ha b
      filter_upwards [hball _ hδ] with z hz hzP _
      rw [ha] at hzP ⊢
      obtain ⟨hv, hi, -⟩ := (hgood z.1 hz.1).2.2 z.2 hzP hz.2
      refine ⟨hv, fun hzi => hi fun he => ?_⟩
      have : z.2 ∈ Ioo (0 : ℝ) 1 := hzi
      cases b <;> simp [he, endParam] at this
  -- members for small times are embedded
  have hinj : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ innerDomain a, ∀ u ∈ innerDomain a, θ ∈ Ioo (-ρ) ρ →
      Φ θ t = Φ θ u → ∃ k : ℤ, u = t + k := by
    refine eventually_forall_pairs (fun ha θ t u k hQ hθ he => ?_)
      (fun ha θ t u k hQ hθ he => ?_) ?_
    · obtain ⟨l, hl⟩ := hQ hθ (by rw [hshift ha]; exact he)
      exact ⟨k + l, by push_cast; linarith⟩
    · obtain ⟨l, hl⟩ := hQ hθ (by rw [hshift ha]; exact he)
      exact ⟨l - k, by push_cast; linarith⟩
    rintro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩
    have hp₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (0, t₀, u₀)) (𝓝 (0, t₀)) :=
      Continuous.tendsto (by fun_prop) ((0 : ℝ), t₀, u₀)
    have hp₂ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (0, t₀, u₀)) (𝓝 (0, u₀)) :=
      Continuous.tendsto (by fun_prop) ((0 : ℝ), t₀, u₀)
    by_cases heq : c t₀ = c u₀
    swap
    · obtain ⟨O, O', hO, hO', hOm, hO'm, hd⟩ := t2_separation heq
      filter_upwards [hp₁.eventually (hnear t₀ (hIcc ht₀) O (hO.mem_nhds hOm)),
        hp₂.eventually (hnear u₀ (hIcc hu₀) O' (hO'.mem_nhds hO'm))] with z h1 h2 ht hu hθ he
      exact absurd he (hd.ne_of_mem (h1 hθ (innerDomain_subset _ ht))
        (h2 hθ (innerDomain_subset _ hu)))
    rcases mem_innerDomain_or_eq_endParam (hIcc ht₀ : t₀ ∈ paramDomain a) with ht | ⟨ha, b, rfl⟩
    · obtain ⟨-, k, rfl, hk⟩ := hinner ht (hIcc hu₀) heq.symm
      obtain ⟨U, hU, hinjU, -⟩ := exists_nhds_inner h hli ht
      have hp₃ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - (k : ℝ))) (𝓝 (0, t₀, t₀ + k))
          (𝓝 (0, t₀)) := by
        simpa using Continuous.tendsto (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - (k : ℝ)))
          (by fun_prop) ((0 : ℝ), t₀, t₀ + (k : ℝ))
      filter_upwards [hp₁.eventually hU, hp₃.eventually hU] with z h1 h3 _ _ _ he
      have he' : Φ z.1 (z.2.2 - k) = Φ z.1 z.2.2 := by
        rcases ha : a with _ | _
        · have := hshift ha z.1 (z.2.2 - k) k
          rwa [sub_add_cancel, eq_comm] at this
        · simp [hk ha]
      have : z.2.1 = z.2.2 - k := congrArg Prod.snd (hinjU h1 h3 (he.trans he'.symm))
      exact ⟨k, by linarith⟩
    · obtain ⟨-, b', rfl⟩ : a = true ∧ ∃ b', u₀ = endParam b' :=
        (G.isTransverse.mem_marked_iff (hIcc hu₀ : u₀ ∈ paramDomain (G.isArc i))).1
          (show c u₀ ∈ S.marked from heq ▸ (hT₄ i ha b).1)
      by_cases hbb : b = b'
      · subst hbb
        obtain ⟨δ, hδ, hgood⟩ := hendsNhds ha b
        filter_upwards [hp₁.eventually (hball _ hδ), hp₂.eventually (hball _ hδ)]
          with z h1 h2 ht hu _ he
        rw [ha] at ht hu
        exact ⟨0, by simpa using ((((hgood z.1 h1.1).2.2 z.2.1 (Ioo_subset_Icc_self ht) h1.2).2.2
          z.2.2 (Ioo_subset_Icc_self hu) h2.2).1 he).symm⟩
      · have hvne : ∀ b, endVelocity S c b ≠ 0 := fun b h0 => (hν ha b).ne_zero 0 h0
        obtain ⟨ε, hε, hslope⟩ := exists_slope_margin (hvne b) (hvne b')
          fun r hr => hT₈ i i ha ha b b' heq (fun hh => hbb hh.2) r hr
        filter_upwards [hp₁.eventually (hlin ha b ε hε), hp₂.eventually (hlin ha b' ε hε)]
          with z h1 h2 ht hu _ he
        rw [ha] at ht hu
        obtain ⟨-, h1⟩ := h1 (Ioo_subset_Icc_self ht)
        obtain ⟨-, h2⟩ := h2 (Ioo_subset_Icc_self hu)
        rw [← he, ← heq] at h2
        refine (hslope _ _ _ (abs_pos.2 (sub_ne_zero.2 fun h0 => ?_)) (abs_nonneg _) h1 h2).elim
        have : z.2.1 ∈ Ioo (0 : ℝ) 1 := ht
        cases b <;> simp [h0, endParam] at this
  -- members for small non-zero times miss the diagram
  have hdisj : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ j, ∀ t ∈ innerDomain a, ∀ u ∈ innerDomain (G.isArc j),
      θ ∈ Ioo (-ρ) ρ → θ ≠ 0 → Φ θ t ≠ G.curve j u := by
    refine eventually_all.2 fun j => eventually_forall_pairs (fun ha θ t u k hQ hθ h0 => ?_)
      (fun ha θ t u k hQ hθ h0 => ?_) ?_
    · simpa only [hshift ha] using hQ hθ h0
    · simpa only [show G.curve j (u + k) = G.curve j u by simpa using (hT₁ j ha).int_mul k u]
        using hQ hθ h0
    rintro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩
    have hp₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (0, t₀, u₀)) (𝓝 (0, t₀)) :=
      Continuous.tendsto (by fun_prop) ((0 : ℝ), t₀, u₀)
    have hp₂ : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.2) (𝓝 (0, t₀, u₀)) (𝓝 u₀) :=
      Continuous.tendsto (by fun_prop) ((0 : ℝ), t₀, u₀)
    by_cases heq : c t₀ = G.curve j u₀
    swap
    · obtain ⟨O, O', hO, hO', hOm, hO'm, hd⟩ := t2_separation heq
      filter_upwards [hp₁.eventually (hnear t₀ (hIcc ht₀) O (hO.mem_nhds hOm)),
        hp₂.eventually (eventually_nhdsWithin_iff.1
          (((hT₂ j).continuousOn u₀ (hIcc hu₀)).eventually (hO'.mem_nhds hO'm)))]
        with z h1 h2 ht hu hθ _
      exact hd.ne_of_mem (h1 hθ (innerDomain_subset _ ht)) (h2 (innerDomain_subset _ hu))
    rcases mem_innerDomain_or_eq_endParam (hIcc ht₀ : t₀ ∈ paramDomain a) with ht | ⟨ha, b, rfl⟩
    · obtain ⟨rfl, k, rfl, hk⟩ := hinner ht (hIcc hu₀) heq.symm
      obtain ⟨U, hU, hinjU, -⟩ := exists_nhds_inner h hli ht
      have hp₃ : Tendsto (fun z : ℝ × ℝ × ℝ => ((0 : ℝ), z.2.2 - (k : ℝ))) (𝓝 (0, t₀, t₀ + k))
          (𝓝 (0, t₀)) := by
        simpa using Continuous.tendsto (f := fun z : ℝ × ℝ × ℝ => ((0 : ℝ), z.2.2 - (k : ℝ)))
          (by fun_prop) ((0 : ℝ), t₀, t₀ + (k : ℝ))
      filter_upwards [hp₁.eventually hU, hp₃.eventually hU] with z h1 h3 _ hu _ h0 he
      have he' : Φ 0 (z.2.2 - k) = c z.2.2 := by
        rcases ha : a with _ | _
        · rw [h.zero (by simp [ha, paramDomain])]
          simpa using (hT₁ _ ha).sub_int_mul_eq (n := k) (x := z.2.2)
        · rw [hk ha, Int.cast_zero, sub_zero]
          exact h.zero (innerDomain_subset _ hu)
      exact h0 (congrArg Prod.fst (hinjU h1 h3 (he.trans he'.symm)))
    · obtain ⟨hj, b', rfl⟩ := (G.isTransverse.mem_marked_iff
        (hIcc hu₀ : u₀ ∈ paramDomain (G.isArc j))).1 (heq ▸ (hT₄ i ha b).1)
      by_cases hbb : i = j ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := hbb
        obtain ⟨δ, hδ, hgood⟩ := hendsNhds ha b
        filter_upwards [hp₁.eventually (hball _ hδ),
          hp₂.eventually (Metric.ball_mem_nhds (endParam b) hδ)] with z h1 h2 ht hu _ h0
        have h2' : |z.2.2 - endParam b| < δ := h2
        change z.2.1 ∈ innerDomain a at ht
        change z.2.2 ∈ innerDomain a at hu
        rw [ha] at ht
        rw [ha] at hu
        refine (((hgood z.1 h1.1).2.2 z.2.1 (Ioo_subset_Icc_self ht) h1.2).2.2
          z.2.2 (Ioo_subset_Icc_self hu) h2').2 h0 fun he => ?_
        have : z.2.1 ∈ Ioo (0 : ℝ) 1 := ht
        cases b <;> simp [he, endParam] at this
      · obtain ⟨ε, hε, hslope⟩ := exists_slope_margin (v := endVelocity S c b)
          (w := endVelocity S (G.curve j) b') (fun h0 => (hν ha b).ne_zero 0 h0)
          (fun h0 => hT₃ j (endParam b') (hIcc hu₀) (by
            cases b' <;> simpa [endVelocity, hj] using h0))
          fun r hr => hT₈ i j ha hj b b' heq hbb r hr
        have hcj : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (G.curve j) (paramDomain true) := hj ▸ hT₂ j
        filter_upwards [hp₁.eventually (hlin ha b ε hε),
          hp₂.eventually (eventually_nhdsWithin_iff.1 (eventually_linear hcj b' hε))]
          with z h1 h2 ht hu _ _ he
        rw [ha] at ht
        rw [hj] at hu
        obtain ⟨-, h1⟩ := h1 (Ioo_subset_Icc_self ht)
        obtain ⟨-, h2⟩ := h2 (Ioo_subset_Icc_self hu)
        rw [← he, ← heq] at h2
        refine hslope _ _ _ (abs_pos.2 (sub_ne_zero.2 fun h0 => ?_)) (abs_nonneg _) h1 h2
        have : z.2.1 ∈ Ioo (0 : ℝ) 1 := ht
        cases b <;> simp [h0, endParam] at this
  -- the ends leave in new directions
  have hendv : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (ha : a = true) (b : Bool),
      endVelocity S (Φ θ) b = endVelocity S c b + θ • ν ha b := by
    by_cases ha : a = true
    · suffices hb : ∀ b, ∀ᶠ θ in 𝓝 (0 : ℝ),
          endVelocity S (Φ θ) b = endVelocity S c b + θ • ν ha b from
        (eventually_all.2 hb).mono fun θ hθ _ => hθ
      intro b
      obtain ⟨δ, hδ, hgood⟩ := hendsNhds ha b
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with θ hθ
      exact (hgood θ (by simpa [Real.dist_eq] using hθ)).2.1
    · exact .of_forall fun θ ha' => absurd ha' ha
  have hnew : ∀ᶠ θ in 𝓝 (0 : ℝ), θ ≠ 0 → ∀ (j : Fin G.numCurves) (b b' : Bool) (ha : a = true),
      ∀ r' : ℝ, 0 < r' → endVelocity S (G.curve j) b ≠
        r' • (endVelocity S c b' + θ • ν ha b') := by
    by_cases ha : a = true
    swap
    · exact .of_forall fun _ _ _ _ _ ha' => absurd ha' ha
    suffices hb : ∀ (j : Fin G.numCurves) (b b' : Bool), ∀ᶠ θ in 𝓝 (0 : ℝ), θ ≠ 0 →
        ∀ r' : ℝ, 0 < r' → endVelocity S (G.curve j) b ≠
          r' • (endVelocity S c b' + θ • ν ha b') from
      (eventually_all.2 fun j => eventually_all.2 fun b => eventually_all.2 (hb j b)).mono
        fun θ hθ h0 j b b' _ => hθ j b b' h0
    intro j b b'
    set s : Set ℝ := {θ | ∃ r' : ℝ, 0 < r' ∧ endVelocity S (G.curve j) b =
      r' • (endVelocity S c b' + θ • ν ha b')}
    have hs : s.Subsingleton := by
      rintro θ ⟨p, hp, e⟩ θ' ⟨q, -, e'⟩
      have hz : (p - q) • endVelocity S c b' + (p * θ - q * θ') • ν ha b' = 0 := by
        rw [← sub_eq_zero.2 (e.symm.trans e')]
        module
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hν ha b') _ _ hz
      obtain rfl : p = q := sub_eq_zero.1 h1
      exact mul_left_cancel₀ hp.ne' (sub_eq_zero.1 h2)
    filter_upwards [(hs.finite.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds
      (show (0 : ℝ) ∈ (s \ {0})ᶜ by simp)] with θ hθ h0 r' hr' e
    exact hθ ⟨⟨r', hr', e⟩, h0⟩
  have hown : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (b b' : Bool) (ha : a = true), b ≠ b' →
      c (endParam b) = c (endParam b') → ∀ r' : ℝ, 0 < r' →
      endVelocity S c b + θ • ν ha b ≠ r' • (endVelocity S c b' + θ • ν ha b') := by
    refine eventually_all.2 fun b => eventually_all.2 fun b' => ?_
    by_cases hb : ∃ _ : a = true, b ≠ b' ∧ c (endParam b) = c (endParam b')
    swap
    · exact .of_forall fun θ ha hne he => absurd ⟨ha, hne, he⟩ hb
    obtain ⟨ha, hne, he⟩ := hb
    set u : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => endVelocity S c b + θ • ν ha b
    set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => endVelocity S c b' + θ • ν ha b'
    have h0 : ‖w 0‖ • u 0 - ‖u 0‖ • w 0 ≠ 0 := by
      simp only [u, w, zero_smul, add_zero]
      intro h'
      have hwn := norm_pos_iff.2 ((hν ha b').ne_zero 0 : endVelocity S c b' ≠ 0)
      refine hT₈ i i ha ha b b' he (fun hh => hne hh.2)
        (‖endVelocity S c b‖ / ‖endVelocity S c b'‖)
        (div_pos (norm_pos_iff.2 ((hν ha b).ne_zero 0 : endVelocity S c b ≠ 0)) hwn) ?_
      show endVelocity S c b = _
      rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h', smul_smul, inv_mul_cancel₀, one_smul]
      exact hwn.ne'
    filter_upwards [(Continuous.continuousAt (f := fun θ => ‖w θ‖ • u θ - ‖u θ‖ • w θ)
      (by fun_prop)).eventually_ne h0] with θ hθ _ _ _ r' hr' e
    refine hθ ?_
    change u θ = r' • w θ at e
    rw [e, norm_smul, Real.norm_of_nonneg hr'.le, smul_smul, mul_comm r', sub_self]
  -- choose the time
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff_ball.1 ((hreg.and (hinj.and (hdisj.and
    (hendv.and (hnew.and hown))))).and (Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2))
  have hgood : ∀ θ, 0 < θ → θ < η → ∃ hT : IsTransverseMulticurve S (fun _ : Fin 1 => a)
      (fun _ => Φ θ), ∃ h : G.IsInGeneralPosition ⟨1, _, _, hT⟩, h.union.IsCrossingless := by
    intro θ h0 hlt
    obtain ⟨⟨hv, hij, hd, hev, hnw, how⟩, hθ⟩ := hall θ (by simp [abs_of_pos h0, hlt])
    have key : ∀ (p q : Fin 1), ∀ t ∈ innerDomain a, ∀ u ∈ innerDomain a, Φ θ t = Φ θ u →
        p = q ∧ ∃ k : ℤ, u = t + k :=
      fun p q t ht u hu e => ⟨Subsingleton.elim _ _, hij t ht u hu hθ e⟩
    have hT : IsTransverseMulticurve S (fun _ : Fin 1 => a) (fun _ => Φ θ) := by
      refine ⟨fun _ ha => h.periodic ha θ, fun _ => hcurve θ hθ, fun _ t ht => (hv t ht hθ).1,
        fun _ ha b => ?_, fun _ t ht => (hv t (innerDomain_subset _ ht) hθ).2 ht,
        fun p q s hs t ht e hne => absurd (key p q s hs t ht e) hne,
        fun p q _ r hr s hs t _ e _ => .inl (key p q r hr s hs e),
        fun p q ha _ b b' e hne r' hr' => ?_⟩
      · beta_reduce
        rw [h.ends ha θ b]
        refine ⟨(hT₄ i ha b).1, fun hb => ?_⟩
        rw [hev ha b, PiLp.add_apply, PiLp.smul_apply, hνb ha b hb, smul_zero, add_zero]
        exact (hT₄ i ha b).2 hb
      · beta_reduce at e ⊢
        rw [h.ends ha, h.ends ha] at e
        rw [hev ha b, hev ha b']
        exact how b b' ha (fun hb => hne ⟨Subsingleton.elim _ _, hb⟩) e r' hr'
    exact ⟨hT, hG.exists_union (fun p q => key p q)
      (fun j _ u hu t ht => (hd j t ht u hu hθ h0.ne').symm)
      fun j _ _ ha b b' _ r' hr' => by rw [hev ha b']; exact hnw h0.ne' j b b' ha r' hr'⟩
  set θ₀ := η / 2 with hθ₀η
  have hθ₀ : 0 < θ₀ := half_pos hη
  set τ : ℝ → ℝ := fun s => θ₀ * Real.smoothTransition s
  have hτ : ∀ s, τ s ∈ Icc 0 θ₀ := fun s => ⟨mul_nonneg hθ₀.le (Real.smoothTransition.nonneg s),
    mul_le_of_le_one_right hθ₀.le (Real.smoothTransition.le_one s)⟩
  have hτρ : ∀ s, τ s ∈ Ioo (-ρ) ρ := fun s => (hall (τ s) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hτ s).1]
    linarith [(hτ s).2, hθ₀η])).2
  obtain ⟨hT, hpos, hcl⟩ := hgood θ₀ hθ₀ (half_lt_self hη)
  set Ψ : Fin G.numCurves → ℝ → ℝ → S.carrier := fun j s =>
    if j = i then (if τ s = 0 then c else Φ (τ s)) else G.curve j
  have hΨi : ∀ s, EqOn (Ψ i s) (Φ (τ s)) (paramDomain a) := fun s t ht => by
    by_cases hs : τ s = 0
    · simp [Ψ, hs, h.zero ht, c]
    · simp [Ψ, hs]
  have hΨT : ∀ s, IsTransverseMulticurve S G.isArc fun j => Ψ j s := fun s => by
    by_cases hs : τ s = 0
    · convert G.isTransverse using 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [Ψ, hs, c]
      · simp [Ψ, hj]
    · obtain ⟨hTs, hps, -⟩ := hgood (τ s) ((hτ s).1.lt_of_ne' hs)
        (by linarith [(hτ s).2, hθ₀η])
      convert IsTransverseMulticurve.comp_injective hps
        (f := fun j => if j = i then Fin.natAdd G.numCurves 0 else Fin.castAdd 1 j)
        (fun p q e => by
          have hb := p.isLt
          have hb' := q.isLt
          beta_reduce at e
          split_ifs at e with hp hq hq <;> simp [Fin.ext_iff] at e hp hq ⊢ <;> omega) using 1
      · funext j
        by_cases hj : j = i
        · subst hj; simp [a]
        · simp [hj]
      · funext j
        by_cases hj : j = i
        · subst hj; simp [Ψ, hs]
        · simp [Ψ, hj]
  have hΨ : G.IsFamilyFrom Ψ := by
    refine ⟨fun j => ?_, hΨT, fun j t ht => ?_⟩
    · by_cases hj : j = i
      · subst hj
        refine (h.contMDiffOn.comp (f := fun p : ℝ × ℝ => (τ p.1, p.2)) ?_
          fun p hp => ⟨hτρ p.1, hp.2⟩).congr fun p hp => hΨi p.1 hp.2
        exact ((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff.comp_contMDiffOn
          contMDiffOn_fst).prodMk contMDiffOn_snd
      · refine ((hT₂ j).comp contMDiffOn_snd fun p hp => hp.2).congr fun p _ => ?_
        simp [Ψ, hj]
    · by_cases hj : j = i
      · subst hj; simp [Ψ, τ, c]
      · simp [Ψ, hj]
  set C : CurveDiagram S := ⟨1, _, _, hT⟩
  have himage : C.image = Ψ i 1 '' paramDomain a := by
    rw [(hΨi 1).image_eq]
    simp [C, τ, image, component, iUnion_const]
  refine ⟨C, Ψ, hΨ, fun j hj s t _ => by simp [Ψ, hj], rfl, himage,
    .symm _ _ (.rel _ _ ⟨fun _ => Ψ i, ⟨fun _ => hΨ.1 i, fun s =>
      (hΨT s).comp_injective (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _),
      fun _ => hΨ.2.2 i⟩, ?_⟩), hpos, hcl⟩
  exact (iUnion_const (ι := Fin 1) _).trans himage.symm

end CurveDiagram

end Canon.MarkedSurface

end
