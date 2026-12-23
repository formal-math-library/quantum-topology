import Canon.Algebra.Vertex.ConformalModuli
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Filter MeasureTheory Topology CFT

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.ConformalModuli

section Realise

open Classical

variable {Φ : Type*} (F : List (Φ × ℂ) → ℂ)

/-- The vectors `F w • δ_[] + δ_w` (`δ_[]` for the empty word) of `ℓ²(List (Φ × ℂ))`. -/
def wordVec (w : List (Φ × ℂ)) : lp (fun _ : List (Φ × ℂ) => ℂ) 2 :=
  if w = [] then lp.single 2 [] 1 else F w • lp.single 2 [] 1 + lp.single 2 w 1

lemma wordVec_apply (w v : List (Φ × ℂ)) :
    (wordVec F w : List (Φ × ℂ) → ℂ) v =
      if v = [] then (if w = [] then 1 else F w) else if v = w then 1 else 0 := by
  unfold wordVec
  by_cases hw : w = []
  · subst hw
    rw [if_pos rfl, lp.coeFn_single, Pi.single_apply]
    by_cases hv : v = [] <;> simp [hv]
  · rw [if_neg hw, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single, lp.coeFn_single, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, Pi.single_apply]
    by_cases hv : v = [] <;> simp [hv, hw]

theorem wordVec_linearIndependent : LinearIndependent ℂ (wordVec F) := by
  rw [linearIndependent_iff']
  intro s g hg
  have hc : ∀ v, ∑ j ∈ s, g j * (wordVec F j : List (Φ × ℂ) → ℂ) v = 0 := by
    intro v
    have := congrArg (fun f : lp (fun _ : List (Φ × ℂ) => ℂ) 2 => (f : List (Φ × ℂ) → ℂ) v) hg
    simp only [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply] at this
    rw [Finset.sum_apply] at this
    simpa [lp.coeFn_smul] using this
  have hne : ∀ i ∈ s, i ≠ [] → g i = 0 := by
    intro i hi hi0
    have := hc i
    simp only [wordVec_apply, if_neg hi0, mul_ite, mul_one, mul_zero] at this
    rwa [Finset.sum_ite_eq, if_pos hi] at this
  intro i hi
  by_cases hi0 : i = []
  · subst hi0
    have := hc []
    rw [Finset.sum_eq_single_of_mem [] hi] at this
    · simpa [wordVec_apply] using this
    · intro j hj hj0
      rw [hne j hj hj0, zero_mul]
  · exact hne i hi hi0

/-- The state space: the span of the `wordVec F w`. -/
abbrev RealiseH := Submodule.span ℂ (Set.range (wordVec F))

/-- The basis `wordVec F w` of `RealiseH F`. -/
def wordBasis : Module.Basis (List (Φ × ℂ)) ℂ (RealiseH F) :=
  Module.Basis.span (wordVec_linearIndependent F)

/-- The field at a point prepends its letter to the word. -/
def wordOp (p : Φ × ℂ) : Module.End ℂ (RealiseH F) :=
  (wordBasis F).constr ℂ fun w => wordBasis F (p :: w)

lemma wordOp_basis (p : Φ × ℂ) (w : List (Φ × ℂ)) :
    wordOp F p (wordBasis F w) = wordBasis F (p :: w) :=
  (wordBasis F).constr_basis ℂ _ w

lemma prod_wordOp (l : List (Φ × ℂ)) :
    (l.map fun p => wordOp F (p.1, p.2)).prod (wordBasis F []) = wordBasis F l := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Module.End.mul_apply, ih, wordOp_basis]

lemma coe_wordBasis (w : List (Φ × ℂ)) : (wordBasis F w : lp (fun _ => ℂ) 2) = wordVec F w := by
  simp [wordBasis]

lemma inner_wordBasis (hF : F [] = 1) (w : List (Φ × ℂ)) :
    inner ℂ (wordBasis F []) (wordBasis F w) = F w := by
  rw [Submodule.coe_inner, coe_wordBasis, coe_wordBasis]
  conv_lhs => rw [wordVec, if_pos rfl]
  rw [lp.inner_single_left, wordVec_apply]
  by_cases hw : w = [] <;> simp [hw, hF]

/-- The radial quantization with correlators `F` (of the radially ordered insertions). -/
def realise (hF : F [] = 1) : RadialQuantization Φ (RealiseH F) where
  vacuum := wordBasis F []
  norm_vacuum := by
    rw [Submodule.coe_norm, coe_wordBasis, wordVec, if_pos rfl, lp.norm_single (by norm_num),
      norm_one]
  op i z := wordOp F (i, z)
  corr l := F (l.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2))
  corr_eq l _ _ := by
    rw [prod_wordOp, inner_wordBasis F hF]

lemma realise_corr (hF : F [] = 1) (hperm : ∀ l l', l.Perm l' → F l = F l')
    (l : List (Φ × ℂ)) : (realise F hF).corr l = F l :=
  hperm _ _ (List.mergeSort_perm l _)

lemma wordVec_zero (w : List (Φ × ℂ)) :
    wordVec (0 : List (Φ × ℂ) → ℂ) w = lp.single 2 w 1 := by
  unfold wordVec
  split_ifs with h
  · rw [h]
  · simp

lemma span_wordVec (F : List (Φ × ℂ) → ℂ) :
    RealiseH F = RealiseH (0 : List (Φ × ℂ) → ℂ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hs : ∀ v, lp.single 2 v (1 : ℂ) ∈ RealiseH (0 : List (Φ × ℂ) → ℂ) := fun v =>
      wordVec_zero v ▸ Submodule.subset_span ⟨v, rfl⟩
    unfold wordVec
    split_ifs
    · exact hs _
    · exact add_mem (Submodule.smul_mem _ _ (hs _)) (hs _)
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hF : ∀ v, wordVec F v ∈ RealiseH F := fun v => Submodule.subset_span ⟨v, rfl⟩
    rw [SetLike.mem_coe, wordVec_zero]
    by_cases hw : w = []
    · subst hw
      simpa [wordVec] using hF []
    · have : lp.single 2 w (1 : ℂ) = wordVec F w - F w • wordVec F [] := by
        simp [wordVec, hw]
      rw [this]
      exact sub_mem (hF w) (Submodule.smul_mem _ _ (hF []))

end Realise

section Transport

variable {Φ H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

lemma prod_conj (e : H₁ ≃ₗᵢ[ℂ] H₂) (L : List (Module.End ℂ H₁)) (v : H₁) :
    (L.map e.toLinearEquiv.conj).prod (e v) = e (L.prod v) := by
  induction L with
  | nil => simp
  | cons f L ih => simp [Module.End.mul_apply, ih]

/-- A radial quantization carried along a linear isometry of state spaces. -/
def transportRQ (Q : RadialQuantization Φ H₁) (e : H₁ ≃ₗᵢ[ℂ] H₂) : RadialQuantization Φ H₂ where
  vacuum := e Q.vacuum
  norm_vacuum := by rw [e.norm_map, Q.norm_vacuum]
  op i z := e.toLinearEquiv.conj (Q.op i z)
  corr := Q.corr
  corr_eq l h1 h2 := by
    rw [Q.corr_eq l h1 h2]
    have := prod_conj e ((l.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
      fun p => Q.op p.1 p.2) Q.vacuum
    rw [List.map_map] at this
    exact (congrArg (inner ℂ (e Q.vacuum)) this).trans (e.inner_map_map _ _) |>.symm

end Transport

/-- The state space `span {δ_w}` of finitely supported sequences in `ℓ²(List (Φ × ℂ))`. -/
abbrev StdH (Φ : Type*) := RealiseH (0 : List (Φ × ℂ) → ℂ)

/-- The radial quantization with correlators `F`, on the fixed state space `StdH Φ`. -/
def realiseStd {Φ : Type*} (F : List (Φ × ℂ) → ℂ) (hF : F [] = 1) : RadialQuantization Φ (StdH Φ) :=
  transportRQ (realise F hF) (LinearIsometryEquiv.ofEq _ _ (span_wordVec F))

lemma realiseStd_corr {Φ : Type*} (F : List (Φ × ℂ) → ℂ) (hF : F [] = 1)
    (hperm : ∀ l l', l.Perm l' → F l = F l') (l : List (Φ × ℂ)) :
    (realiseStd F hF).corr l = F l :=
  realise_corr F hF hperm l

/-- The fields: the marginal field `ψ`, its mirror `ψ̄` (correlators of `-ψ`), and `φ₊`, `φ₋`
whose one-point functions `±a` carry the coupling. -/
inductive Fld
  | psi | psiBar | plus | minus
  deriving DecidableEq

/-- The mirror relabelling `ψ ↔ ψ̄`, `φ₊ ↔ φ₋`. -/
def Fld.mirror : Fld → Fld
  | .psi => .psiBar
  | .psiBar => .psi
  | .plus => .minus
  | .minus => .plus

lemma Fld.mirror_mirror (x : Fld) : x.mirror.mirror = x := by cases x <;> rfl

/-- The mirror relabelling as a permutation. -/
def mirrorPerm : Equiv.Perm Fld :=
  ⟨Fld.mirror, Fld.mirror, Fld.mirror_mirror, Fld.mirror_mirror⟩

/-- One-point functions at coupling `a`. -/
def onePt (a : ℝ) : Fld → ℂ
  | .plus => a
  | .minus => -a
  | _ => 0

/-- The weight-`(1, 1)` two-point kernel `1 / |z - w|⁴`. -/
def kern (z w : ℂ) : ℂ := 1 / ((‖z - w‖ ^ 4 : ℝ) : ℂ)

/-- The profile `⟨ψ(z) φ₊(w)⟩`: the indicator of the unit disc (total mass `π`). -/
def bump (z : ℂ) : ℂ := (Metric.ball (0 : ℂ) 1).indicator 1 z

/-- Two-point functions (independent of the coupling). -/
def twoPt (p q : Fld × ℂ) : ℂ :=
  match p.1, q.1 with
  | .psi, .psi => kern p.2 q.2
  | .psiBar, .psiBar => kern p.2 q.2
  | .psi, .psiBar => -kern p.2 q.2
  | .psiBar, .psi => -kern p.2 q.2
  | .psi, .plus => bump p.2
  | .plus, .psi => bump q.2
  | .psi, .minus => -bump p.2
  | .minus, .psi => -bump q.2
  | .psiBar, .plus => -bump p.2
  | .plus, .psiBar => -bump q.2
  | .psiBar, .minus => bump p.2
  | .minus, .psiBar => bump q.2
  | _, _ => 0

lemma twoPt_comm (p q : Fld × ℂ) : twoPt p q = twoPt q p := by
  rcases p with ⟨_ | _ | _ | _, z⟩ <;> rcases q with ⟨_ | _ | _ | _, w⟩ <;>
    simp [twoPt, kern, norm_sub_rev]

/-- The correlators at coupling `a`. -/
def corrF (a : ℝ) : List (Fld × ℂ) → ℂ
  | [] => 1
  | [p] => onePt a p.1
  | [p, q] => twoPt p q
  | _ :: _ :: _ :: _ => 0

lemma corrF_perm (a : ℝ) (l l' : List (Fld × ℂ)) (h : l.Perm l') : corrF a l = corrF a l' := by
  rcases l' with _ | ⟨p, _ | ⟨q, _ | ⟨r, t⟩⟩⟩
  · rw [List.Perm.eq_nil h]
  · rw [List.perm_singleton.mp h]
  · rcases List.perm_pair.mp h with rfl | rfl
    · rfl
    · exact twoPt_comm _ _
  · have hl := h.length_eq
    rcases l with _ | ⟨p', _ | ⟨q', _ | ⟨r', t'⟩⟩⟩ <;> first | rfl | simp at hl

lemma corrF_mirror (a : ℝ) (l : List (Fld × ℂ)) :
    corrF (-a) (l.map (Prod.map mirrorPerm id)) = corrF a l := by
  rcases l with _ | ⟨⟨x, z⟩, _ | ⟨⟨y, w⟩, _ | ⟨r, t⟩⟩⟩
  · rfl
  · cases x <;> simp [corrF, onePt, mirrorPerm, Fld.mirror]
  · cases x <;> cases y <;> simp [corrF, twoPt, mirrorPerm, Fld.mirror]
  · rfl

/-- The theory at coupling `a`. -/
def theoryAt (a : ℝ) : RadialQuantization Fld (StdH Fld) := realiseStd (corrF a) rfl

lemma theoryAt_corr (a : ℝ) (l : List (Fld × ℂ)) : (theoryAt a).corr l = corrF a l :=
  realiseStd_corr _ _ (corrF_perm a) l

lemma continuous_corrF (l : List (Fld × ℂ)) : Continuous fun a : ℝ => corrF a l := by
  rcases l with _ | ⟨⟨x, z⟩, _ | ⟨q, _ | ⟨r, t⟩⟩⟩
  · exact continuous_const
  · cases x <;> simp only [corrF, onePt] <;> fun_prop
  · exact continuous_const
  · exact continuous_const

/-- The truncated plane around a single insertion at `w`. -/
def truncOne (w : ℂ) (δ : ℝ) : Set ℂ := Metric.ball 0 δ⁻¹ ∩ {z | δ < ‖z - w‖}

lemma truncatedPlane_single (x : Fld) (w : ℂ) (δ : ℝ) :
    truncatedPlane [(x, w)] δ = truncOne w δ := by
  ext z
  simp [truncatedPlane, truncOne]

lemma measurableSet_truncOne (w : ℂ) (δ : ℝ) : MeasurableSet (truncOne w δ) :=
  measurableSet_ball.inter (measurableSet_lt measurable_const (by fun_prop))

lemma volume_real_ball (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball w r) = r ^ 2 * Real.pi := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr]

lemma volume_real_closedBall (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall w r) = r ^ 2 * Real.pi := by
  simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr]

lemma integral_bump (w : ℂ) (δ : ℝ) :
    ∫ z in truncOne w δ, bump z = (volume.real (Metric.ball 0 1 ∩ truncOne w δ) : ℂ) := by
  unfold bump
  rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
  simp

lemma tendsto_integral_bump (w : ℂ) :
    Tendsto (fun δ => ∫ z in truncOne w δ, bump z) (𝓝[>] 0) (𝓝 (Real.pi : ℂ)) := by
  simp_rw [integral_bump]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have hlo : Tendsto (fun δ : ℝ => Real.pi - δ ^ 2 * Real.pi) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hc : Continuous fun δ : ℝ => Real.pi - δ ^ 2 * Real.pi := by fun_prop
    have : Tendsto (fun δ : ℝ => Real.pi - δ ^ 2 * Real.pi) (𝓝 0) (𝓝 Real.pi) := by
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with δ hδ
    have hsub : Metric.ball (0 : ℂ) 1 ⊆
        (Metric.ball 0 1 ∩ truncOne w δ) ∪ Metric.closedBall w δ := by
      intro z hz
      by_cases hzw : δ < ‖z - w‖
      · refine Or.inl ⟨hz, ?_, hzw⟩
        rw [Metric.mem_ball] at hz ⊢
        exact hz.trans (one_lt_inv₀ hδ.1 |>.mpr hδ.2)
      · exact Or.inr (by rw [Metric.mem_closedBall, dist_eq_norm]; exact not_lt.mp hzw)
    have h1 := measureReal_mono (μ := volume) hsub (measure_union_ne_top
      (measure_ne_top_of_subset Set.inter_subset_left measure_ball_lt_top.ne)
      measure_closedBall_lt_top.ne)
    have h2 := measureReal_union_le (μ := volume) (Metric.ball (0 : ℂ) 1 ∩ truncOne w δ)
      (Metric.closedBall w δ)
    rw [volume_real_ball 0 zero_le_one, volume_real_closedBall w hδ.1.le] at *
    linarith
  · filter_upwards with δ
    calc volume.real (Metric.ball (0 : ℂ) 1 ∩ truncOne w δ)
        ≤ volume.real (Metric.ball (0 : ℂ) 1) := measureReal_mono Set.inter_subset_left
      _ = Real.pi := by rw [volume_real_ball 0 zero_le_one]; ring

lemma kern_eq (z w : ℂ) : kern z w = (((‖z - w‖ ^ 4)⁻¹ : ℝ) : ℂ) := by
  unfold kern
  push_cast
  ring

/-- The truncated integrals of `⟨ψ(z) ψ(w)⟩ = 1 / |z - w|⁴` diverge (like `δ⁻²`). -/
lemma not_tendsto_kern (w I : ℂ)
    (hint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z => kern z w) (truncOne w δ)) :
    ¬ Tendsto (fun δ => ∫ z in truncOne w δ, kern z w) (𝓝[>] 0) (𝓝 I) := by
  intro h
  set f : ℂ → ℝ := fun z => (‖z - w‖ ^ 4)⁻¹ with hf
  have hre : Tendsto (fun δ => ∫ z in truncOne w δ, f z) (𝓝[>] 0) (𝓝 I.re) := by
    have := (Complex.continuous_re.tendsto I).comp h
    simp_rw [kern_eq, integral_complex_ofReal] at this
    simpa [Function.comp_def] using this
  have hlow : ∀ᶠ δ in 𝓝[>] 0, 3 * Real.pi / 16 * (δ⁻¹ ^ 2) ≤ ∫ z in truncOne w δ, f z := by
    have hδ0 : (0 : ℝ) < (‖w‖ + 2)⁻¹ := by positivity
    filter_upwards [hint, Ioo_mem_nhdsGT hδ0] with δ hδi hδ
    have hδpos := hδ.1
    have hδ1 : δ < 1 := hδ.2.trans_le (inv_le_one_of_one_le₀ (by linarith [norm_nonneg w]))
    have hfi : IntegrableOn f (truncOne w δ) := by
      have : (fun z => (kern z w).re) = f := funext fun z => by rw [kern_eq, Complex.ofReal_re]
      exact this ▸ hδi.re
    set A := Metric.ball w (2 * δ) \ Metric.closedBall w δ
    have hA : A ⊆ truncOne w δ := by
      rintro z ⟨hz1, hz2⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz1
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz2
      refine ⟨?_, hz2⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw : ‖w‖ + 2 < δ⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hδpos]; exact hδ.2
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ < δ⁻¹ := by linarith
    have hvolA : volume.real A = 3 * δ ^ 2 * Real.pi := by
      rw [measureReal_sdiff (Metric.closedBall_subset_ball (by linarith)) measurableSet_closedBall,
        volume_real_ball w (by linarith), volume_real_closedBall w hδpos.le]
      ring
    have hge : ∀ z ∈ A, (16 * δ ^ 4)⁻¹ ≤ f z := by
      rintro z ⟨hz1, hz2⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz1
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz2
      have hpos : 0 < ‖z - w‖ := hδpos.trans hz2
      refine inv_anti₀ (by positivity) ?_
      calc ‖z - w‖ ^ 4 ≤ (2 * δ) ^ 4 := by gcongr
        _ = 16 * δ ^ 4 := by ring
    have h1 := setIntegral_ge_of_const_le_real (measurableSet_ball.diff measurableSet_closedBall)
      (measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne) hge (hfi.mono_set hA)
    have h2 : ∫ z in A, f z ≤ ∫ z in truncOne w δ, f z :=
      setIntegral_mono_set hfi (Eventually.of_forall fun z => by positivity)
        hA.eventuallyLE
    rw [hvolA] at h1
    have : (16 * δ ^ 4)⁻¹ * (3 * δ ^ 2 * Real.pi) = 3 * Real.pi / 16 * (δ⁻¹ ^ 2) := by
      field_simp
    linarith
  have htop : Tendsto (fun δ : ℝ => 3 * Real.pi / 16 * (δ⁻¹ ^ 2)) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (by positivity)
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ hlow htop) _ hre

lemma eq_zero_of_tendsto_zero {I : ℂ} (h : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 I)) :
    I = 0 :=
  tendsto_nhds_unique h tendsto_const_nhds

lemma finitePart_of_tendsto {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 0) (𝓝 c)) :
    ComplementaryLemmas.HasFinitePart F c :=
  ⟨0, ∅, 0, by simp, by simpa using h⟩

lemma finitePart_of_inv_sq {F : ℝ → ℂ} (b : ℂ)
    (h : Tendsto (fun δ : ℝ => F δ - b * ((δ ^ (-2 : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ComplementaryLemmas.HasFinitePart F 0 := by
  refine ⟨0, {2}, fun _ => b, by simp, Tendsto.congr (fun δ => ?_) h⟩
  simp only [Finset.sum_singleton, zero_mul, sub_zero]

lemma finitePart_of_zero {f : ℂ → ℂ} (hf : ∀ z, f z = 0) (S : ℝ → Set ℂ) :
    (∀ δ > (0 : ℝ), IntegrableOn f (S δ)) ∧
      ComplementaryLemmas.HasFinitePart (fun δ => ∫ z in S δ, f z) (Real.pi * 0) := by
  obtain rfl : f = fun _ => 0 := funext hf
  refine ⟨fun δ _ => integrableOn_zero, finitePart_of_tendsto ?_⟩
  simp only [integral_zero, mul_zero]
  exact tendsto_const_nhds

lemma finitePart_radial_eq {δ : ℝ} (hδ : 0 < δ) :
    (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) •
        (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) y) =
      (Set.Ioi δ).indicator fun y : ℝ => y ^ (-3 : ℝ) := by
  funext y
  rw [Complex.finrank_real_complex]
  by_cases hy : y ∈ Set.Ioi δ
  · have hy0 : 0 < y := hδ.trans hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.rpow_neg hy0.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, smul_eq_mul]
    show y ^ 1 * (y ^ 4)⁻¹ = (y ^ 3)⁻¹
    field_simp
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]

lemma finitePart_integrable_radial {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    Integrable (fun z : ℂ => (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖) := by
  have h : Integrable (fun z : ℂ => (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z‖) := by
    refine (integrable_fun_norm_addHaar (μ := volume)
      (f := (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹))).2 ?_
    rw [finitePart_radial_eq hδ]
    exact ((integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (show (-3 : ℝ) < -1 by norm_num) hδ)).integrableOn
  exact h.comp_sub_right w

lemma finitePart_integral_radial {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    ∫ z : ℂ, (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖ =
      Real.pi * δ ^ (-2 : ℝ) := by
  have hb : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    rw [volume_real_ball (0 : ℂ) (by norm_num)]
    ring
  refine (integral_sub_right_eq_self
    (fun z : ℂ => (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z‖) w).trans ?_
  refine (integral_fun_norm_addHaar (μ := volume)
    (f := (Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹))).trans ?_
  rw [finitePart_radial_eq hδ, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hδ.le),
    integral_Ioi_rpow_of_lt (show (-3 : ℝ) < -1 by norm_num) hδ, hb,
    Complex.finrank_real_complex, show (-3 : ℝ) + 1 = -2 by norm_num]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

lemma finitePart_truncOne_eq (w : ℂ) (δ : ℝ) :
    truncOne w δ = {z : ℂ | δ < ‖z - w‖} ∩ {z : ℂ | ‖z‖ < δ⁻¹} := by
  ext z
  simp [truncOne, dist_eq_norm, and_comm]

lemma finitePart_measurableSet (w : ℂ) (δ : ℝ) : MeasurableSet {z : ℂ | δ < ‖z - w‖} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma finitePart_measurableSet_truncOne (w : ℂ) (δ : ℝ) : MeasurableSet (truncOne w δ) := by
  rw [finitePart_truncOne_eq]
  exact (finitePart_measurableSet w δ).inter (measurableSet_lt measurable_norm measurable_const)

lemma finitePart_indicator_kern (w : ℂ) (δ : ℝ) :
    {z : ℂ | δ < ‖z - w‖}.indicator (fun z => kern z w) =
      fun z => (((Set.Ioi δ).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖ : ℝ) : ℂ) := by
  funext z
  by_cases hz : δ < ‖z - w‖
  · rw [Set.indicator_of_mem (show z ∈ {z : ℂ | δ < ‖z - w‖} from hz),
      Set.indicator_of_mem (show ‖z - w‖ ∈ Set.Ioi δ from hz)]
    simp [kern]
  · rw [Set.indicator_of_notMem (show z ∉ {z : ℂ | δ < ‖z - w‖} from hz),
      Set.indicator_of_notMem (show ‖z - w‖ ∉ Set.Ioi δ from hz), Complex.ofReal_zero]

lemma finitePart_integrableOn_kern_outside {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    IntegrableOn (fun z => kern z w) {z : ℂ | δ < ‖z - w‖} := by
  rw [← integrable_indicator_iff (finitePart_measurableSet w δ), finitePart_indicator_kern]
  exact (finitePart_integrable_radial hδ w).ofReal

lemma finitePart_integrableOn_kern {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    IntegrableOn (fun z => kern z w) (truncOne w δ) := by
  refine (finitePart_integrableOn_kern_outside hδ w).mono_set ?_
  rw [finitePart_truncOne_eq]
  exact Set.inter_subset_left

/-- The integral of `1 / |z - w|⁴` over `|z - w| > δ` is `π / δ²`. -/
lemma finitePart_integral_kern {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    ∫ z in {z : ℂ | δ < ‖z - w‖}, kern z w = Real.pi * ((δ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  rw [← integral_indicator (finitePart_measurableSet w δ), finitePart_indicator_kern,
    integral_complex_ofReal, finitePart_integral_radial hδ w, Complex.ofReal_mul]

/-- The cutoff `|z| < 1 / δ` changes the integral of `1 / |z - w|⁴` by at most `4 π δ²`. -/
lemma finitePart_norm_sub_le {δ : ℝ} (hδ : 0 < δ) (w : ℂ) (hw : 2 * (‖w‖ + 1) < δ⁻¹) :
    ‖(∫ z in truncOne w δ, kern z w) - Real.pi * ((δ ^ (-2 : ℝ) : ℝ) : ℂ)‖ ≤
      Real.pi * (4 * δ ^ 2) := by
  have hr : 0 < δ⁻¹ / 2 := half_pos (inv_pos.2 hδ)
  have hT := finitePart_measurableSet_truncOne w δ
  have hS := finitePart_measurableSet w δ
  have h1 : Integrable ((truncOne w δ).indicator fun z => kern z w) :=
    (integrable_indicator_iff hT).2 (finitePart_integrableOn_kern hδ w)
  have h2 : Integrable ({z : ℂ | δ < ‖z - w‖}.indicator fun z => kern z w) :=
    (integrable_indicator_iff hS).2 (finitePart_integrableOn_kern_outside hδ w)
  have e : (∫ z in truncOne w δ, kern z w) - Real.pi * ((δ ^ (-2 : ℝ) : ℝ) : ℂ) =
      ∫ z, ((truncOne w δ).indicator (fun z => kern z w) z -
        {z : ℂ | δ < ‖z - w‖}.indicator (fun z => kern z w) z) := by
    rw [integral_sub h1 h2, integral_indicator hT, integral_indicator hS,
      finitePart_integral_kern hδ w]
  have hp : ∀ z : ℂ, ‖(truncOne w δ).indicator (fun z => kern z w) z -
      {z : ℂ | δ < ‖z - w‖}.indicator (fun z => kern z w) z‖ ≤
        (Set.Ioi (δ⁻¹ / 2)).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖ := by
    intro z
    have hmem : z ∈ truncOne w δ ↔ δ < ‖z - w‖ ∧ ‖z‖ < δ⁻¹ :=
      Set.ext_iff.1 (finitePart_truncOne_eq w δ) z
    have hN : 0 ≤ (Set.Ioi (δ⁻¹ / 2)).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖ :=
      Set.indicator_nonneg (fun x _ => show (0 : ℝ) ≤ (x ^ 4)⁻¹ by positivity) _
    by_cases hz : δ < ‖z - w‖
    · have hzS : z ∈ {z : ℂ | δ < ‖z - w‖} := hz
      by_cases hz' : ‖z‖ < δ⁻¹
      · rw [Set.indicator_of_mem (hmem.2 ⟨hz, hz'⟩), Set.indicator_of_mem hzS, sub_self,
          norm_zero]
        exact hN
      · have hzT : z ∉ truncOne w δ := fun h => hz' (hmem.1 h).2
        have hk : kern z w = (((‖z - w‖ ^ 4)⁻¹ : ℝ) : ℂ) := by simp [kern]
        have hn : (0 : ℝ) ≤ (‖z - w‖ ^ 4)⁻¹ := by positivity
        have hL : ‖(truncOne w δ).indicator (fun z => kern z w) z -
            {z : ℂ | δ < ‖z - w‖}.indicator (fun z => kern z w) z‖ = (‖z - w‖ ^ 4)⁻¹ := by
          rw [Set.indicator_of_notMem hzT, Set.indicator_of_mem hzS, zero_sub, norm_neg, hk,
            Complex.norm_real, Real.norm_of_nonneg hn]
        have hlt : δ⁻¹ / 2 < ‖z - w‖ := by
          have h3 := norm_sub_norm_le z w
          have h4 := not_lt.1 hz'
          linarith
        have hR : (Set.Ioi (δ⁻¹ / 2)).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z - w‖ =
            (‖z - w‖ ^ 4)⁻¹ :=
          Set.indicator_of_mem (show ‖z - w‖ ∈ Set.Ioi (δ⁻¹ / 2) from hlt) _
        exact (hL.trans hR.symm).le
    · have hzS : z ∉ {z : ℂ | δ < ‖z - w‖} := hz
      have hzT : z ∉ truncOne w δ := fun h => hz (hmem.1 h).1
      rw [Set.indicator_of_notMem hzT, Set.indicator_of_notMem hzS, sub_self, norm_zero]
      exact hN
  have hq : (δ⁻¹ / 2) ^ (-2 : ℝ) = 4 * δ ^ 2 := by
    rw [Real.rpow_neg hr.le, Real.rpow_two, div_pow, inv_pow, inv_div, div_inv_eq_mul]
    norm_num
  rw [e, ← hq, ← finitePart_integral_radial hr w]
  exact norm_integral_le_of_norm_le (finitePart_integrable_radial hr w) (Eventually.of_forall hp)

/-- The integral of `1 / |z - w|⁴` over the truncated plane is `π / δ²` up to terms that tend to
zero. -/
lemma finitePart_tendsto_kern (w : ℂ) :
    Tendsto (fun δ : ℝ => (∫ z in truncOne w δ, kern z w) -
      Real.pi * ((δ ^ (-2 : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < 2 * (‖w‖ + 1) := by positivity
  have hcont : Continuous fun δ : ℝ => Real.pi * (4 * δ ^ 2) := by fun_prop
  have h0 : Tendsto (fun δ : ℝ => Real.pi * (4 * δ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.2 hc))] with δ hδ hs
  have hδ' : 0 < δ := hδ
  have hs' : δ < (2 * (‖w‖ + 1))⁻¹ := hs
  refine finitePart_norm_sub_le hδ' w ?_
  have h1 : δ * (2 * (‖w‖ + 1)) < δ * δ⁻¹ :=
    (mul_lt_mul_of_pos_right hs' hc).trans_eq
      ((inv_mul_cancel₀ hc.ne').trans (mul_inv_cancel₀ hδ'.ne').symm)
  exact lt_of_mul_lt_mul_left h1 hδ'.le

lemma finitePart_integrable_bump : Integrable (fun z : ℂ => bump z) := by
  have hb : (fun z : ℂ => bump z) = (Metric.ball (0 : ℂ) 1).indicator fun _ => (1 : ℂ) := by
    funext z
    simp [bump, Set.indicator_apply]
    rfl
  have hc : ContinuousOn (fun _ : ℂ => (1 : ℂ)) (Metric.closedBall 0 1) := continuousOn_const
  rw [hb]
  exact (integrable_indicator_iff measurableSet_ball).2
    ((hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall)

/-- Along `s ↦ theoryAt (a + s)` the field `ψ` satisfies the variation formula (2.52): the
integrals of `⟨ψ(z) φ±(w)⟩` give `∂⟨φ±⟩ = ±1`, those of `⟨ψ(z) ψ(w)⟩` and `⟨ψ(z) ψ̄(w)⟩`
are `±π / δ²` with finite part `0`, and every other integrand vanishes with a
coupling-independent correlator. -/
theorem hasMarginalVariation_theoryAt (a t : ℝ) :
    HasMarginalVariation (fun s => theoryAt (a + s)) Fld.psi t := by
  intro l _
  simp only [theoryAt_corr]
  rcases l with _ | ⟨⟨x, w⟩, _ | ⟨q, r⟩⟩
  · exact ⟨0, hasDerivAt_const _ _, finitePart_of_zero (fun z => by simp [corrF, onePt]) _⟩
  · simp only [truncatedPlane_single]
    have hd : HasDerivAt (fun s : ℝ => ((a + s : ℝ) : ℂ)) 1 t :=
      ((hasDerivAt_id t).const_add a).ofReal_comp
    cases x with
    | psi =>
      have hk : ∀ z, corrF (a + t) [(Fld.psi, z), (Fld.psi, w)] = kern z w :=
        fun z => by simp [corrF, twoPt]
      simp only [hk]
      refine ⟨0, hasDerivAt_const t (0 : ℂ),
        fun δ hδ => finitePart_integrableOn_kern hδ w, ?_⟩
      rw [mul_zero]
      exact finitePart_of_inv_sq Real.pi (finitePart_tendsto_kern w)
    | psiBar =>
      have hk : ∀ z, corrF (a + t) [(Fld.psi, z), (Fld.psiBar, w)] = -kern z w :=
        fun z => by simp [corrF, twoPt]
      simp only [hk]
      refine ⟨0, hasDerivAt_const t (0 : ℂ),
        fun δ hδ => (finitePart_integrableOn_kern hδ w).neg, ?_⟩
      rw [mul_zero]
      refine finitePart_of_inv_sq (-Real.pi) ?_
      have h := (finitePart_tendsto_kern w).neg
      rw [neg_zero] at h
      refine Tendsto.congr (fun δ => ?_) h
      simp only [integral_neg]
      ring
    | plus =>
      have hk : ∀ z, corrF (a + t) [(Fld.psi, z), (Fld.plus, w)] = bump z :=
        fun z => by simp [corrF, twoPt]
      simp only [hk]
      refine ⟨1, hd, fun δ _ => finitePart_integrable_bump.integrableOn,
        finitePart_of_tendsto ?_⟩
      rw [mul_one]
      exact tendsto_integral_bump w
    | minus =>
      have hk : ∀ z, corrF (a + t) [(Fld.psi, z), (Fld.minus, w)] = -bump z :=
        fun z => by simp [corrF, twoPt]
      simp only [hk]
      refine ⟨-1, hd.neg, fun δ _ => finitePart_integrable_bump.neg.integrableOn,
        finitePart_of_tendsto ?_⟩
      simp only [integral_neg, mul_neg, mul_one]
      exact (tendsto_integral_bump w).neg
  · have hc : (fun s => corrF (a + s) ((x, w) :: q :: r)) =
        fun _ => corrF 0 ((x, w) :: q :: r) := by
      funext s
      rcases r with _ | _ <;> rfl
    refine ⟨0, ?_, finitePart_of_zero (fun z => by simp [corrF]) _⟩
    rw [hc]
    exact hasDerivAt_const _ _

/-- `⟨ψ(z) ψ(w)⟩ = 1 / |z - w|⁴`: Zamolodchikov metric `1`. -/
theorem hasZamolodchikovMetric_theoryAt (a : ℝ) :
    HasZamolodchikovMetric ((theoryAt a).twoPoint fun _ : Unit => Fld.psi) 1 := by
  intro i j z w _ _ _
  simp [RadialQuantization.twoPoint, theoryAt_corr, corrF, twoPt, kern]

/-- The field `ψ` keeps weight `(1, 1)` and satisfies the variation formula along
`s ↦ theoryAt (a + s)`.  This is no `IsMarginalDeformation`, as `⟨ψ(z) φ±(w)⟩` is not conformally
covariant. -/
theorem eventually_hasMarginalVariation_theoryAt (a : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∃ G, G ≠ 0 ∧
      HasZamolodchikovMetric ((theoryAt (a + t)).twoPoint fun _ : Unit => Fld.psi) G) ∧
      HasMarginalVariation (fun s => theoryAt (a + s)) Fld.psi t :=
  Eventually.of_forall fun t => ⟨⟨1, one_ne_zero, hasZamolodchikovMetric_theoryAt _⟩,
    hasMarginalVariation_theoryAt a t⟩

lemma bump_half : bump (1 / 2) = 1 := by
  simp [bump]
  norm_num

lemma bump_one : bump 1 = 0 := by
  simp [bump, Metric.mem_ball, dist_zero_right]

lemma kern_half : kern (1 / 2) 1 = 16 := by
  rw [kern]
  have : ‖(1 / 2 : ℂ) - 1‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  rw [this]
  norm_num

/-- The correlators of the theories `theoryAt r` induce the topology of the half-line `ℝ≥0`.  These
theories are not conformal, so the half-line is no `ModuliSpace`. -/
theorem isInducing_correlators_theoryAt :
    IsInducing fun r : NNReal => (theoryAt r).correlators := by
    let c : {l : List (Fld × ℂ) // IsConfiguration l} :=
      ⟨[(Fld.plus, 1)], by simp [IsConfiguration]⟩
    refine IsInducing.of_comp (g := fun F => F c) ?_ (continuous_apply _) ?_
    · refine continuous_pi fun l => ?_
      simp only [RadialQuantization.correlators, theoryAt_corr]
      exact (continuous_corrF l.1).comp NNReal.continuous_coe
    · have : ((fun F => F c) ∘ fun r : NNReal => (theoryAt r).correlators) =
          fun r : NNReal => ((r : ℝ) : ℂ) := by
        funext r
        simp [RadialQuantization.correlators, theoryAt_corr, corrF, onePt, c]
      rw [this]
      exact (Complex.isometry_ofReal.comp isometry_subtype_coe).isEmbedding.isInducing

/-- Theories `theoryAt r` with `r ≥ 0` that agree up to a relabelling of the fields are equal. -/
theorem eq_of_relabel_theoryAt (x y : NNReal) (σ : Fld ≃ Fld)
    (h : ∀ l : List (Fld × ℂ), IsConfiguration l →
      (theoryAt x).corr (l.map (Prod.map σ id)) = (theoryAt y).corr l) : x = y := by
    have h1 := h [(Fld.psi, 1 / 2), (Fld.plus, 1)] (by
      refine ⟨by simp, ?_⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        radialTime, and_true, ne_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
      norm_num)
    have h2 := h [(Fld.plus, 1)] (by simp [IsConfiguration])
    simp only [theoryAt_corr, List.map_cons, List.map_nil, Prod.map, id, corrF] at h1 h2
    have key : (σ Fld.psi = .psi ∧ σ Fld.plus = .plus) ∨
        (σ Fld.psi = .psiBar ∧ σ Fld.plus = .minus) := by
      have h1' : twoPt (σ Fld.psi, 1 / 2) (σ Fld.plus, 1) = 1 := h1.trans bump_half
      cases hψ : σ Fld.psi <;> cases hp : σ Fld.plus <;> rw [hψ, hp] at h1' <;>
        simp only [twoPt, kern_half, bump_half, bump_one] at h1' <;>
        first | (norm_num at h1'; done) | simp
    rcases key with ⟨-, hp⟩ | ⟨-, hp⟩
    · simp only [hp, onePt, Complex.ofReal_inj, NNReal.coe_inj] at h2
      exact h2
    · simp only [hp, onePt] at h2
      have h3 : ((x : ℝ) : ℂ) = ((-(y : ℝ) : ℝ) : ℂ) := by
        push_cast
        exact neg_eq_iff_eq_neg.mp h2
      rw [Complex.ofReal_inj] at h3
      have hx := x.coe_nonneg
      have hy := y.coe_nonneg
      exact NNReal.coe_injective (by linarith)

lemma mirrorPerm_mul_self : mirrorPerm * mirrorPerm = 1 :=
  Equiv.ext Fld.mirror_mirror

/-- `ℤˣ` acting on the fields by the mirror relabelling. -/
def mirrorHom : ℤˣ →* Equiv.Perm Fld where
  toFun u := if u = 1 then 1 else mirrorPerm
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [mirrorPerm_mul_self]

lemma mirrorHom_neg_one : mirrorHom (-1) = mirrorPerm :=
  show (if (-1 : ℤˣ) = 1 then 1 else mirrorPerm) = mirrorPerm from if_neg (by decide)

lemma corrF_map_one (a : ℝ) (l : List (Fld × ℂ)) :
    corrF a (l.map (Prod.map (⇑(1 : Equiv.Perm Fld)) id)) = corrF a l := by
  simp

lemma continuous_nnabs : Continuous Real.nnabs := by
  simpa [Function.comp_def] using continuous_real_toNNReal.comp continuous_abs

lemma isOpenMap_nnabs : IsOpenMap Real.nnabs := by
  have hq : Topology.IsQuotientMap Real.nnabs :=
    Topology.IsQuotientMap.of_inverse NNReal.continuous_coe continuous_nnabs Real.nnabs_coe
  intro W hW
  rw [← hq.isOpen_preimage]
  have : Real.nnabs ⁻¹' (Real.nnabs '' W) = W ∪ Neg.neg ⁻¹' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : |y| = |x| := by rw [← Real.coe_nnabs, ← Real.coe_nnabs, hxy]
      rcases abs_eq_abs.mp this with rfl | rfl
      · exact Or.inl hy
      · right; simpa using hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨-x, hx, by simp [← NNReal.coe_inj, Real.coe_nnabs]⟩
  rw [this]
  exact hW.union (hW.preimage continuous_neg)

lemma units_smul_apply (γ : ℤˣ) (g : Fin 1 → ℝ) :
    (γ • g) 0 = if γ = 1 then g 0 else -g 0 := by
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simp
  · rw [if_neg (by decide), Units.neg_smul, one_smul, Pi.neg_apply]

/-- The half-line is the quotient `ℝ/ℤˣ`: two couplings go to the same point `|g|` if and only if
`ℤˣ` relates them. -/
theorem nnabs_eq_iff_units_smul (g g' : Fin 1 → ℝ) :
    Real.nnabs (g 0) = Real.nnabs (g' 0) ↔ ∃ γ : ℤˣ, γ • g = g' := by
    rw [← NNReal.coe_inj, Real.coe_nnabs, Real.coe_nnabs, abs_eq_abs]
    constructor
    · rintro (h | h)
      · exact ⟨1, funext fun i => by rw [Fin.fin_one_eq_zero i, one_smul, h]⟩
      · refine ⟨-1, funext fun i => ?_⟩
        rw [Fin.fin_one_eq_zero i, units_smul_apply, if_neg (by decide), h, neg_neg]
    · rintro ⟨γ, rfl⟩
      rw [units_smul_apply]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (neg_neg _).symm


end QT.Witnesses.Algebra.Vertex.ConformalModuli

