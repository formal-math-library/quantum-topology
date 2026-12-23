import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Framed links from paths of framed points

A path of framed points that is immersed and nowhere tangent to its framing can be followed by
another one that continues it smoothly, and if it continues itself smoothly it closes to a
component of a framed link. Parameters are joined by a smooth increasing blend of two functions.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P Q : ℝ → TangentBundle I M} {T T' t : ℝ}

/-- A curve of framed points is a band at a time: smooth there, immersed and nowhere tangent to
its framing. -/
structure IsBandAt (P : ℝ → TangentBundle I M) (t : ℝ) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ) I.tangent ∞ P t
  independent : LinearIndependent ℝ ![curveVelocity I (fun u => (P u).proj) t, (P t).2]

lemma IsFramedLinkBand.isBandAt {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) (i : Fin n) (t : ℝ) : IsBandAt (band i) t :=
  ⟨h.smooth i t, h.independent i t⟩

lemma IsBandAt.congr (h : IsBandAt P t) (e : Q =ᶠ[𝓝 t] P) : IsBandAt Q t := by
  refine ⟨h.smooth.congr_of_eventuallyEq e, ?_⟩
  have hp : (fun u => (Q u).proj) =ᶠ[𝓝 t] fun u => (P u).proj :=
    e.fun_comp fun p => p.proj
  have hv := hp.mfderiv_eq (I := 𝓘(ℝ)) (I' := I)
  have h2 := h.independent
  change LinearIndependent ℝ (M := E)
    ![(mfderiv 𝓘(ℝ) I (fun u => (P u).proj) t (1 : ℝ) : E), ((P t).2 : E)] at h2
  change LinearIndependent ℝ (M := E)
    ![(mfderiv 𝓘(ℝ) I (fun u => (Q u).proj) t (1 : ℝ) : E), ((Q t).2 : E)]
  rw [e.self_of_nhds]
  erw [hv]
  exact h2

lemma IsBandAt.comp {u : ℝ → ℝ} (h : IsBandAt P (u t)) (hu : ContDiffAt ℝ ∞ u t)
    (hd : deriv u t ≠ 0) : IsBandAt (P ∘ u) t := by
  refine ⟨h.smooth.comp t (contMDiffAt_iff_contDiffAt.2 hu), ?_⟩
  have hγ : MDifferentiableAt 𝓘(ℝ) I (fun y => (P y).proj) (u t) :=
    (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)) _).comp _
      h.smooth).mdifferentiableAt (n := ∞) (by simp)
  have hv := curveVelocity_comp hγ (hu.differentiableAt (by simp))
  have h2 := h.independent.units_smul ![Units.mk0 _ hd, 1]
  show LinearIndependent ℝ ![curveVelocity I ((fun y => (P y).proj) ∘ u) t, _]
  rw [hv]
  have e : (![deriv u t • curveVelocity I (fun y => (P y).proj) (u t), (P (u t)).2] :
      Fin 2 → TangentSpace I (P (u t)).proj) =
      ![Units.mk0 (deriv u t) hd, 1] •
        ![curveVelocity I (fun y => (P y).proj) (u t), (P (u t)).2] := by
    funext j
    fin_cases j <;> simp [Units.smul_def]
  exact e ▸ h2

lemma IsBandAt.comp_affine {a d : ℝ} (h : IsBandAt P (a + d * t)) (hd : d ≠ 0) :
    IsBandAt (fun τ => P (a + d * τ)) t :=
  h.comp (u := fun τ => a + d * τ) (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    (by simpa [mul_comm] using hd)

/-- A band on the interval from `0` to `T` that is injective on the interval without its end. -/
structure IsBandPath (P : ℝ → TangentBundle I M) (T : ℝ) : Prop where
  pos : 0 < T
  band : ∀ t ∈ Icc 0 T, IsBandAt P t
  injOn : InjOn (fun t => (P t).proj) (Ico 0 T)

/-- The path that follows `P` up to time `T` and `Q` afterwards. -/
def pathTrans (T : ℝ) (P Q : ℝ → TangentBundle I M) (τ : ℝ) : TangentBundle I M :=
  if τ < T then P τ else Q (τ - T)

omit [IsManifold I ∞ M] in
lemma pathTrans_eventuallyEq_start (hT : 0 < T) : pathTrans T P Q =ᶠ[𝓝 0] P :=
  (gt_mem_nhds hT).mono fun _ hτ => if_pos hτ

omit [IsManifold I ∞ M] in
lemma pathTrans_eventuallyEq_end (hT' : 0 < T') :
    (fun τ => pathTrans T P Q (T + T' + τ)) =ᶠ[𝓝 0] fun τ => Q (T' + τ) := by
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hT')] with τ hτ
  rw [pathTrans, if_neg (by linarith), show T + T' + τ - T = T' + τ by ring]

omit [IsManifold I ∞ M] in
lemma pathTrans_eventuallyEq_join (hj : (fun τ => P (T + τ)) =ᶠ[𝓝 0] Q) :
    pathTrans T P Q =ᶠ[𝓝 T] fun τ => Q (τ - T) := by
  have : Tendsto (fun τ => τ - T) (𝓝 T) (𝓝 0) := by
    simpa using (continuous_sub_right T).tendsto T
  filter_upwards [this.eventually hj] with τ hτ
  rw [pathTrans]
  split_ifs
  · simpa using hτ
  · rfl

lemma IsBandPath.trans (hP : IsBandPath P T) (hQ : IsBandPath Q T')
    (hj : (fun τ => P (T + τ)) =ᶠ[𝓝 0] Q)
    (hdisj : Disjoint ((fun t => (P t).proj) '' Ico 0 T) ((fun t => (Q t).proj) '' Ico 0 T')) :
    IsBandPath (pathTrans T P Q) (T + T') := by
  refine ⟨add_pos hP.pos hQ.pos, fun t ht => ?_, fun s hs t ht e => ?_⟩
  · rcases lt_or_ge t T with h | h
    · exact (hP.band t ⟨ht.1, h.le⟩).congr ((gt_mem_nhds h).mono fun τ hτ => if_pos hτ)
    have hb : IsBandAt (fun τ => Q (-T + 1 * τ)) t :=
      (hQ.band _ ⟨by linarith, by linarith [ht.2]⟩).comp_affine one_ne_zero
    refine hb.congr ?_
    rcases eq_or_lt_of_le h with rfl | h
    · simpa [neg_add_eq_sub] using pathTrans_eventuallyEq_join hj
    · exact (lt_mem_nhds h).mono fun τ hτ => by
        rw [pathTrans, if_neg hτ.le.not_gt]; simp [neg_add_eq_sub]
  · have key : ∀ u ∈ Ico 0 (T + T'), ¬u < T → u - T ∈ Ico 0 T' := fun u hu hne =>
      ⟨by linarith, by linarith [hu.2]⟩
    simp only [pathTrans] at e
    split_ifs at e with h₁ h₂ h₂
    · exact hP.injOn ⟨hs.1, h₁⟩ ⟨ht.1, h₂⟩ e
    · exact absurd (mem_image_of_mem _ (key t ht h₂))
        (hdisj.notMem_of_mem_left ⟨s, ⟨hs.1, h₁⟩, e⟩)
    · exact absurd (mem_image_of_mem _ (key s hs h₁))
        (hdisj.notMem_of_mem_left ⟨t, ⟨ht.1, h₂⟩, e.symm⟩)
    · exact sub_left_inj.1 (hQ.injOn (key s hs h₁) (key t ht h₂) e)

omit [IsManifold I ∞ M] in
lemma image_pathTrans (hT : 0 ≤ T) (hT' : 0 ≤ T') (h : P T = Q 0) :
    pathTrans T P Q '' Icc 0 (T + T') = P '' Icc 0 T ∪ Q '' Icc 0 T' := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    unfold pathTrans
    split_ifs with hlt
    · exact .inl ⟨τ, ⟨hτ.1, hlt.le⟩, rfl⟩
    · exact .inr ⟨τ - T, ⟨by linarith, by linarith [hτ.2]⟩, rfl⟩
  · rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · refine ⟨τ, ⟨hτ.1, by linarith [hτ.2]⟩, ?_⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · simp [pathTrans, h]
      · exact if_pos hlt
    · exact ⟨T + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by
        rw [pathTrans, if_neg (by linarith [hτ.1]), add_sub_cancel_left]⟩

/-- The loop of period one that runs along `P` up to time `T`. -/
def pathLoop (T : ℝ) (P : ℝ → TangentBundle I M) (t : ℝ) : TangentBundle I M :=
  P (T * Int.fract t)

/-- Paths that continue themselves smoothly and have disjoint curves are the components of a
framed link. -/
theorem exists_framedLink_of_loops {n : ℕ} {P : Fin n → ℝ → TangentBundle I M} {T : Fin n → ℝ}
    (hP : ∀ i, IsBandPath (P i) (T i))
    (hclose : ∀ i, (fun τ => P i (T i + τ)) =ᶠ[𝓝 0] P i)
    (hdisj : Pairwise fun i j => Disjoint ((fun t => (P i t).proj) '' Icc 0 (T i))
      ((fun t => (P j t).proj) '' Icc 0 (T j))) :
    ∃ L : FramedLink I M, L.support = ⋃ i, P i '' Icc 0 (T i) := by
  have hmem : ∀ i t, T i * Int.fract t ∈ Ico 0 (T i) := fun i t =>
    ⟨mul_nonneg (hP i).pos.le (Int.fract_nonneg t),
      mul_lt_of_lt_one_right (hP i).pos (Int.fract_lt_one t)⟩
  have hend : ∀ i, P i (T i) = P i 0 := fun i => by simpa using (hclose i).self_of_nhds
  have hat : ∀ i t, IsBandAt (pathLoop (T i) (P i)) t := fun i t => by
    have hb : IsBandAt (fun τ => P i (-(T i * ⌊t⌋) + T i * τ)) t :=
      ((hP i).band _ (Ico_subset_Icc_self (by
        convert hmem i t using 1; rw [Int.fract]; ring))).comp_affine (hP i).pos.ne'
    refine hb.congr ?_
    have hleft : ∀ᶠ τ : ℝ in 𝓝 t, τ < ⌊t⌋ →
        P i (T i + T i * (τ - ⌊t⌋)) = P i (T i * (τ - ⌊t⌋)) := by
      rcases eq_or_lt_of_le (Int.floor_le t) with h | h
      · have hten : Tendsto (fun τ => T i * (τ - ⌊t⌋)) (𝓝 t) (𝓝 0) := by
          have := ((continuous_id.sub (continuous_const (y := (⌊t⌋ : ℝ)))).const_mul
            (T i)).tendsto t
          simpa [h] using this
        exact (hten.eventually (hclose i)).mono fun τ hτ _ => hτ
      · exact (lt_mem_nhds h).mono fun τ hτ hτ' => absurd hτ' hτ.le.not_gt
    filter_upwards [hleft, gt_mem_nhds (Int.lt_floor_add_one t),
      lt_mem_nhds (show (⌊t⌋ : ℝ) - 1 < t by linarith [Int.floor_le t])] with τ h₁ h₂ h₃
    rcases lt_or_ge τ ⌊t⌋ with hτ | hτ
    · have hf : ⌊τ⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [pathLoop, Int.fract, hf]
      convert h₁ hτ using 2 <;> push_cast <;> ring
    · rw [pathLoop, Int.fract, Int.floor_eq_iff.2 ⟨hτ, h₂⟩]
      congr 1; ring
  refine ⟨⟨n, fun i => pathLoop (T i) (P i), fun i => fun t => (hat i t).smooth, fun i t => by
    simp [pathLoop, Int.fract_add_one], fun i j s t e => ?_, fun i t => (hat i t).independent⟩, ?_⟩
  · rcases eq_or_ne i j with rfl | hne
    · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1
        (mul_left_cancel₀ (hP i).pos.ne' ((hP i).injOn (hmem i s) (hmem i t) e)).symm
      exact ⟨rfl, k, by linarith⟩
    · exact absurd ⟨_, Ico_subset_Icc_self (hmem j t), e.symm⟩
        ((hdisj hne).notMem_of_mem_left (mem_image_of_mem _ (Ico_subset_Icc_self (hmem i s))))
  · refine iUnion_congr fun i => subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, Ico_subset_Icc_self (hmem i t), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact ⟨0, by simp [pathLoop, hend]⟩
      · refine ⟨x / T i, ?_⟩
        show pathLoop (T i) (P i) (x / T i) = _
        rw [pathLoop, Int.fract_eq_self.2 ⟨div_nonneg hx.1 (hP i).pos.le,
          (div_lt_one (hP i).pos).2 hlt⟩, mul_div_cancel₀ _ (hP i).pos.ne']

/-- Two functions increasing near `0`, the first with the smaller value, are joined by one that
increases, equals the first near `0` and the second, shifted, near a later time. -/
theorem exists_increasing_blend {g f : ℝ → ℝ}
    (hg : ∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ g τ) (hf : ∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ f τ)
    (hg' : 0 < deriv g 0) (hf' : 0 < deriv f 0) (hlt : g 0 < f 0) :
    ∃ T > 0, ∃ h : ℝ → ℝ, (∀ τ ∈ Icc 0 T, ContDiffAt ℝ ∞ h τ ∧ 0 < deriv h τ) ∧
      h =ᶠ[𝓝 0] g ∧ (fun τ => h (T + τ)) =ᶠ[𝓝 0] f := by
  have hgc := hg.self_of_nhds.continuousAt
  have hfc := hf.self_of_nhds.continuousAt
  have hg'' : ∀ᶠ τ in 𝓝 0, 0 < deriv g τ :=
    ((hg.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).eventually_const_lt (by simpa using hg')
  have hf'' : ∀ᶠ τ in 𝓝 0, 0 < deriv f τ :=
    ((hf.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).eventually_const_lt (by simpa using hf')
  obtain ⟨c, hgc', hcf⟩ := exists_between hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hg.and (hf.and (hg''.and (hf''.and
    ((hgc.eventually_lt_const hgc').and (hfc.eventually_const_lt hcf))))))
  -- all conditions hold on `[-2δ, 2δ]`
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ ε = 3 * δ := ⟨ε / 3, by positivity, by ring⟩
  have near : ∀ τ, |τ| ≤ 2 * δ → ContDiffAt ℝ ∞ g τ ∧ ContDiffAt ℝ ∞ f τ ∧
      0 < deriv g τ ∧ 0 < deriv f τ ∧ g τ < c ∧ c < f τ := fun τ hτ =>
    hball (by rw [Real.dist_0_eq_abs]; linarith)
  have hgmono : StrictMonoOn g (Icc (-(2 * δ)) (2 * δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun τ hτ => (near τ (abs_le.2 hτ)).1.continuousAt.continuousWithinAt) fun τ hτ =>
      (near τ (abs_le.2 (interior_subset hτ :
        τ ∈ Icc (-(2 * δ)) (2 * δ)))).2.2.1
  have hfmono : StrictMonoOn f (Icc (-(2 * δ)) (2 * δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun τ hτ => (near τ (abs_le.2 hτ)).2.1.continuousAt.continuousWithinAt) fun τ hτ =>
      (near τ (abs_le.2 (interior_subset hτ :
        τ ∈ Icc (-(2 * δ)) (2 * δ)))).2.2.2.1
  have hgap : g δ < f (-δ) :=
    (near δ (by rw [abs_of_pos hδ]; linarith)).2.2.2.2.1.trans
      (near (-δ) (by rw [abs_neg, abs_of_pos hδ]; linarith)).2.2.2.2.2
  set m := (f (-δ) - g δ) / (3 * δ) with hm
  have hm0 : 0 < m := div_pos (sub_pos.2 hgap) (by linarith)
  let ℓ : ℝ → ℝ := fun τ => g δ + m * τ
  let u : ℝ → ℝ := fun τ => Real.smoothTransition (2 * τ / δ - 1)
  let v : ℝ → ℝ := fun τ => Real.smoothTransition (-2 * (τ - 3 * δ) / δ - 1)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ v := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hu' : ∀ τ, 0 ≤ deriv u τ := fun τ => Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  have hv' : ∀ τ, deriv v τ ≤ 0 := fun τ => Antitone.deriv_nonpos fun a b hab =>
    Real.smoothTransition.monotone (by gcongr ?_ / δ - 1; linarith)
  have hu0 : ∀ τ, τ ≤ δ / 2 → u τ = 0 := fun τ h => Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.2 ((div_le_one hδ).2 (by linarith)))
  have hu1 : ∀ τ, δ ≤ τ → u τ = 1 := fun τ h => Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  have hv0 : ∀ τ, 3 * δ - δ / 2 ≤ τ → v τ = 0 := fun τ h => Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.2 ((div_le_one hδ).2 (by linarith)))
  have hv1 : ∀ τ, τ ≤ 2 * δ → v τ = 1 := fun τ h => Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  let h : ℝ → ℝ := fun τ =>
    ℓ τ + (1 - u τ) * (g τ - ℓ τ) + (1 - v τ) * (f (τ - 3 * δ) - ℓ τ)
  have hℓ : ∀ τ, HasDerivAt ℓ m τ := fun τ => by
    show HasDerivAt (fun τ => g δ + m * τ) m τ
    simpa using (hasDerivAt_const_mul m).const_add (g δ)
  -- a function pulled towards the line increases
  have key : ∀ {w F : ℝ → ℝ} {τ : ℝ}, ContDiff ℝ ∞ w → ContDiffAt ℝ ∞ F τ → 0 < deriv F τ →
      w τ ∈ Icc 0 1 → 0 ≤ deriv w τ * (ℓ τ - F τ) →
      ContDiffAt ℝ ∞ (fun σ => ℓ σ + (1 - w σ) * (F σ - ℓ σ)) τ ∧
        0 < deriv (fun σ => ℓ σ + (1 - w σ) * (F σ - ℓ σ)) τ := by
    intro w F τ hw hF hF' hw01 hsign
    refine ⟨(contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
      ((contDiffAt_const.sub hw.contDiffAt).mul
        (hF.sub (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))), ?_⟩
    have hd := (hℓ τ).add ((((hw.differentiable (by simp)) τ).hasDerivAt.const_sub 1).mul
      ((hF.differentiableAt (by simp)).hasDerivAt.sub (hℓ τ)))
    rw [show deriv (fun σ => ℓ σ + (1 - w σ) * (F σ - ℓ σ)) τ = _ from hd.deriv]
    simp only [Pi.sub_apply]
    rcases eq_or_lt_of_le hw01.1 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e hm0, mul_nonneg (sub_nonneg.2 hw01.2) hF'.le]
  refine ⟨3 * δ, by linarith, h, fun τ hτ => ?_, ?_, ?_⟩
  · rcases lt_or_ge τ (3 * δ / 2) with hcase | hcase
    · have e : h =ᶠ[𝓝 τ] fun σ => ℓ σ + (1 - u σ) * (g σ - ℓ σ) :=
        (gt_mem_nhds (show τ < 2 * δ by linarith)).mono fun σ hσ => by simp [h, hv1 σ hσ.le]
      obtain ⟨hgs, -, hgd, -⟩ := near τ (abs_le.2 ⟨by linarith [hτ.1], by linarith⟩)
      obtain ⟨h1, h2⟩ := key hu hgs hgd
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ <| by
          rcases le_or_gt τ δ with hle | hgt
          · refine mul_nonneg (hu' τ) (sub_nonneg.2 ((hgmono.monotoneOn
              ⟨by linarith [hτ.1], by linarith⟩ ⟨by linarith, by linarith⟩ hle).trans ?_))
            exact le_add_of_nonneg_right (mul_nonneg hm0.le hτ.1)
          · have : deriv u τ = 0 := by
              rw [Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hgt).mono fun σ hσ => hu1 σ hσ.le :
                u =ᶠ[𝓝 τ] fun _ => 1), deriv_const]
            simp [this]
      exact ⟨h1.congr_of_eventuallyEq e, e.deriv_eq ▸ h2⟩
    · have e : h =ᶠ[𝓝 τ] fun σ => ℓ σ + (1 - v σ) * (f (σ - 3 * δ) - ℓ σ) :=
        (lt_mem_nhds (show δ < τ by linarith)).mono fun σ hσ => by simp [h, hu1 σ hσ.le]
      obtain ⟨-, hfs, -, hfd, -⟩ := near (τ - 3 * δ) (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩)
      have hF : ContDiffAt ℝ ∞ (fun σ => f (σ - 3 * δ)) τ :=
        hfs.comp τ (contDiffAt_id.sub contDiffAt_const)
      obtain ⟨h1, h2⟩ := key (F := fun σ => f (σ - 3 * δ)) hv hF
        (by rwa [deriv_comp_sub_const])
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ <| by
          rcases le_or_gt (2 * δ) τ with hge | hlt
          · refine mul_nonneg_of_nonpos_of_nonpos (hv' τ) (sub_nonpos.2 ?_)
            refine le_trans ?_ (hfmono.monotoneOn ⟨by linarith, by linarith⟩
              ⟨by linarith, by linarith [hτ.2]⟩ (show -δ ≤ τ - 3 * δ by linarith))
            have : m * τ ≤ m * (3 * δ) := mul_le_mul_of_nonneg_left hτ.2 hm0.le
            have hmδ : m * (3 * δ) = f (-δ) - g δ := div_mul_cancel₀ _ (by positivity)
            show g δ + m * τ ≤ f (-δ)
            linarith
          · have : deriv v τ = 0 := by
              rw [Filter.EventuallyEq.deriv_eq ((gt_mem_nhds hlt).mono fun σ hσ => hv1 σ hσ.le :
                v =ᶠ[𝓝 τ] fun _ => 1), deriv_const]
            simp [this]
      exact ⟨h1.congr_of_eventuallyEq e, e.deriv_eq ▸ h2⟩
  · filter_upwards [gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith)] with τ hτ
    simp [h, hu0 τ hτ.le, hv1 τ (by linarith)]
  · filter_upwards [lt_mem_nhds (show -(δ / 2) < (0 : ℝ) by linarith)] with τ hτ
    simp [h, hu1 (3 * δ + τ) (by linarith), hv0 (3 * δ + τ) (by linarith)]

end Canon
