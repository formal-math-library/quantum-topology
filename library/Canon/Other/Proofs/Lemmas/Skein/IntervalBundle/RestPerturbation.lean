import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Interior
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.PerturbedFamily
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Weighted
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RestingParameters
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.VerticalLine
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Perturbing a link away from one window

A link whose shadow is regular over a window and immersed and without double points over the
complement of an open part of the surface has arbitrarily small perturbations that rest near the
centre of the window and near that complement and make the whole shadow regular.
-/

noncomputable section

open Set Filter Bundle Function Topology Module MeasureTheory
open scoped Manifold ContDiff

namespace Canon.FibreWindow

open Skein
open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The bump of the plane that is one on the square of side eight and zero outside that of side
ten. -/
def centreBump : ContDiffBump (0 : ℝ × ℝ) := ⟨4, 5, by norm_num, by norm_num⟩

/-- A function on the surface that vanishes near the centre of the window, and only over it. -/
def awayWeight (W : FibreWindow I o p) (x : F) : ℝ :=
  1 - extend W.base centreBump (fun _ => 0) x

omit [FiniteDimensional ℝ E] in
/-- The values of the weight lie between zero and one. -/
lemma awayWeight_mem_Icc (W : FibreWindow I o p) (x : F) : W.awayWeight x ∈ Icc (0 : ℝ) 1 := by
  unfold awayWeight
  by_cases h : x ∈ range W.base
  · obtain ⟨z, rfl⟩ := h
    rw [W.isSurfaceWindow.2.1.extend_apply]
    exact ⟨sub_nonneg.2 centreBump.le_one, by linarith [centreBump.nonneg (x := z)]⟩
  · rw [extend_apply' _ _ _ h]
    simp

omit [FiniteDimensional ℝ E] in
/-- The weight vanishes near the centre. -/
lemma awayWeight_eq_zero (W : FibreWindow I o p) {z : ℝ × ℝ}
    (hz : z ∈ Metric.closedBall (0 : ℝ × ℝ) 4) : W.awayWeight (W.base z) = 0 := by
  rw [awayWeight, W.isSurfaceWindow.2.1.extend_apply, centreBump.one_of_mem_closedBall hz,
    sub_self]

omit [FiniteDimensional ℝ E] in
/-- The weight vanishes only over the window. -/
lemma mem_range_of_awayWeight_eq_zero (W : FibreWindow I o p) {x : F} (h : W.awayWeight x = 0) :
    x ∈ range W.base := by
  by_contra hx
  simp [awayWeight, extend_apply' _ _ _ hx] at h

/-- The weight is smooth. -/
lemma contMDiff_awayWeight [T2Space F] [IsManifold I ∞ F] (hE : finrank ℝ E = 2)
    (W : FibreWindow I o p) : ContMDiff I 𝓘(ℝ) ∞ W.awayWeight := by
  intro x
  by_cases hx : x ∈ range W.base
  · refine ((contMDiffAt_const (c := (1 : ℝ))).sub
      (centreBump.contDiff.contDiffAt.contMDiffAt.comp x
      (W.isSurfaceWindow.contMDiffAt_invFun hE hx))).congr_of_eventuallyEq ?_
    filter_upwards [(W.isSurfaceWindow.isOpen_range hE).mem_nhds hx] with y ⟨z, hz⟩
    subst hz
    simp [awayWeight, W.isSurfaceWindow.2.1.extend_apply, W.isSurfaceWindow.invFun_apply]
  · have hC : IsClosed (W.base '' Metric.closedBall 0 5) :=
      ((isCompact_closedBall _ _).image W.isSurfaceWindow.1.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases h : y ∈ range W.base
    · obtain ⟨z, rfl⟩ := h
      rw [awayWeight, W.isSurfaceWindow.2.1.extend_apply, centreBump.zero_of_le_dist, sub_zero]
      exact le_of_not_ge fun h => hy ⟨z, h, rfl⟩
    · simp [awayWeight, extend_apply' _ _ _ h]

variable [T2Space M] [T2Space F] [IsManifold I ∞ F]

/-- A link in the interior whose shadow is regular over a window, with double points there only
over the centre, and immersed without double points over the complement of an open part `U` of
the surface, is the start of a family of links that rest over the square of side eight, stay away
from that of side six elsewhere, rest near the parameters over the complement of `U`, keep the
others over `U`, and end in a link with regular shadow. -/
theorem exists_perturbation (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (W : FibreWindow I o p) (L : FramedLink J M)
    (hint : ∀ i t, J.IsInteriorPoint (L.curve i t))
    {U : Set F} (hU : IsOpen U)
    (himm : ∀ i t, p (L.curve i t) ∈ range W.base ∪ Uᶜ → L.shadowVelocity I p i t ≠ 0)
    (hinj : InjOn p (L.image ∩ p ⁻¹' Uᶜ))
    (htr : ∀ i j s t, p (L.curve i s) ∈ range W.base → p (L.curve i s) = p (L.curve j t) →
      L.curve i s ≠ L.curve j t → p (L.curve i s) = W.base 0 ∧
        LinearIndependent ℝ (M := E) ![L.shadowVelocity I p i s, L.shadowVelocity I p j t])
    (hno : ∀ y ∈ L.image, ∀ z ∈ L.image, ∀ w ∈ L.image, p y ∈ range W.base →
      p y = p z → p y = p w → y = z ∨ y = w ∨ z = w) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (hΦ : IsSmoothFamily Φ),
      (∀ i t, Φ i (0, t) = L.band i t) ∧ (hΦ.member 1).IsRegularShadow I p ∧
      (∀ i t, (∀ a, p (Φ i (a, t)).proj ∈ U) ∨ ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = L.band i t') ∧
      (∀ i a t, p (L.curve i t) ∈ W.base '' Metric.ball 0 4 → Φ i (a, t) = L.band i t) ∧
      ∀ i a t, p (L.curve i t) ∉ W.base '' Metric.ball 0 4 →
        p (Φ i (a, t)).proj ∉ W.base '' Metric.closedBall 0 3 := by
  have hp : ContMDiff J I ∞ p := hps.1
  have hlin := hps.isLineFibred
  obtain ⟨m, comp, box, V, Q, K, hQ, -, -, -, hsurj⟩ := exists_isPerturbation_cover
    (Φ := fun i (r : ℝ × ℝ) => L.band i r.2)
    (fun i => (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
    (fun i s t => L.isFramedLinkBand.periodic i t) (fun i r => hint i r.2) {univ}
    (fun U hU => by rw [mem_singleton_iff.1 hU]; exact isOpen_univ)
    fun y _ => ⟨univ, rfl, trivial⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hQ.isOpen 0 hQ.zero_mem
  -- the parameters over the complement of `U`
  set R : Fin L.numComponents → Set ℝ := fun i => {t | p (L.curve i t) ∉ U}
  have hR : ∀ i, IsClosed (R i) := fun i => hU.isClosed_compl.preimage
    (hp.continuous.comp (L.contMDiff_curve i).continuous)
  have hRper : ∀ i, Periodic (· ∈ R i) 1 := fun i t =>
    congrArg (fun y => p y ∉ U) (L.periodic_curve i t)
  obtain ⟨O, hO, hOper, hRO, hOimm, hOone⟩ := L.exists_open_oneToOne hp hR hRper
    (fun i t ht => himm i t (.inr ht)) fun i j a ha b hb e =>
      hinj ⟨L.proj_band_mem_image i a, ha⟩ ⟨L.proj_band_mem_image j b, hb⟩ e
  choose χ hχ hχper hχ01 hχ0 hχ1 using fun i =>
    exists_periodic_cutoff (hR i) (hO i) (hRO i) (hRper i) (hOper i)
  -- the perturbation, switched off near the centre of the window and outside `U`
  let ρ : Fin L.numComponents → ℝ → ℝ := fun i t => W.awayWeight (p (L.curve i t)) * χ i t
  have hρ : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (contMDiff_iff_contDiff.1
    ((W.contMDiff_awayWeight hE).comp (hp.comp (L.contMDiff_curve i)))).mul (hχ i)
  have hρper : ∀ i, Periodic (ρ i) 1 := fun i t => by
    simp only [ρ, L.periodic_curve i t, hχper i t]
  have hρ01 : ∀ i t, ρ i t ∈ Icc (0 : ℝ) 1 := fun i t =>
    ⟨mul_nonneg (W.awayWeight_mem_Icc _).1 (hχ01 i t).1,
      mul_le_one₀ (W.awayWeight_mem_Icc _).2 (hχ01 i t).1 (hχ01 i t).2⟩
  -- resting points lie over the window or where the shadow is one to one
  have hzone : ∀ i t, ρ i t = 0 → p (L.curve i t) ∈ range W.base ∨ t ∈ O i := fun i t h =>
    (mul_eq_zero.1 h).imp W.mem_range_of_awayWeight_eq_zero
      fun h' => hχ1 i t (by rw [h']; norm_num)
  have hdouble : ∀ i j a b, ρ i a = 0 → ρ j b = 0 → p (L.curve i a) = p (L.curve j b) →
      L.curve i a ≠ L.curve j b → p (L.curve i a) ∈ range W.base := fun i j a b ha hb e hne => by
    rcases hzone i a ha with h | h
    · exact h
    rcases hzone j b hb with h' | h'
    · exact e ▸ h'
    exact absurd (hOone i j a h b h' e) hne
  set V₀ := Metric.ball (0 : Fin m → E') r
  have hscale : ∀ i t, ∀ v ∈ V₀, ρ i t • v ∈ V₀ := fun i t v hv =>
    (convex_ball 0 r).smul_mem_of_zero_mem (Metric.mem_ball_self hr) hv (hρ01 i t)
  let Q₀ : Fin L.numComponents → ℝ × (Fin m → E') → TangentBundle J M :=
    fun i w => Q i ((0, w.1), w.2)
  have hQ₀ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × (Fin m → E')) J.tangent ∞ (Q₀ i) (univ ×ˢ V₀) := fun i =>
    (hQ.smooth i).comp ((contDiff_const.prodMk contDiff_fst).prodMk
      contDiff_snd).contMDiff.contMDiffOn fun w hw => ⟨trivial, hrV hw.2⟩
  let P := Fin L.numComponents → Fin 3 → Fin m → E'
  let G : Fin L.numComponents → P × ℝ → TangentBundle J M :=
    fun i w => Q₀ i (w.2, ρ i w.2 • trigPath (w.1 i) w.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (eventually_trigPath_mem (n := L.numComponents) (Metric.ball_mem_nhds (0 : Fin m → E') hr))
  have hG : ∀ i, ContMDiffOn 𝓘(ℝ, P × ℝ) J.tangent ∞ (G i) (Metric.ball 0 ε ×ˢ univ) := fun i =>
    (hQ₀ i).comp (contDiff_snd.prodMk (((hρ i).comp contDiff_snd).smul (contDiff_trigPath.comp
      (((contDiff_apply ℝ _ i).comp contDiff_fst).prodMk contDiff_snd)))).contMDiff.contMDiffOn
      fun w hw => ⟨trivial, hscale i w.2 _ (hball hw.1 i w.2)⟩
  have hper : ∀ i θ, Periodic (fun t => G i (θ, t)) 1 := fun i θ t => by
    show Q i ((0, t + 1), ρ i (t + 1) • trigPath (θ i) (t + 1)) =
      Q i ((0, t), ρ i t • trigPath (θ i) t)
    rw [periodic_trigPath (θ i) t, hρper i t]
    exact hQ.periodic i 0 _ t
  have hfix : ∀ i θ t, ρ i t = 0 → G i (θ, t) = L.band i t := fun i θ t h => by
    simp [G, Q₀, h, hQ.apply_zero]
  have hzero : ∀ i t, G i (0, t) = L.band i t := fun i t => by
    show Q i ((0, t), ρ i t • trigPath (0 : Fin 3 → Fin m → E') t) = _
    simp [trigPath, hQ.apply_zero]
  have hρ0 : ∀ i t, p (L.curve i t) ∈ W.base '' Metric.ball 0 4 → ρ i t = 0 := by
    rintro i t ⟨z, hz, he⟩
    refine mul_eq_zero_of_left ?_ _
    rw [← he]
    exact W.awayWeight_eq_zero (Metric.ball_subset_closedBall hz)
  -- moved points stay where they are allowed
  have hstay : ∀ (S : Fin L.numComponents → Set ℝ) (D : Set F), IsOpen D →
      (∀ i t, t ∈ S i → Int.fract t ∈ S i) → (∀ i, ∀ t ∈ closure (S i), p (L.curve i t) ∈ D) →
      ∀ᶠ θ in 𝓝 (0 : P), ∀ i, ∀ t ∈ S i, p (G i (θ, t)).proj ∈ D := by
    intro S D hD hS hSD
    have h : ∀ᶠ θ in 𝓝 (0 : P), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1 ∩ closure (S i),
        p (G i (θ, t)).proj ∈ D := by
      refine eventually_all.2 fun i => (isCompact_Icc.inter_right
        isClosed_closure).eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : ContinuousAt (fun w => p (G i w).proj) (0, t) :=
        hp.continuous.continuousAt.comp (contMDiffAt_proj_comp ((hG i).contMDiffAt
          ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
            ⟨Metric.mem_ball_self hε, trivial⟩))).continuousAt
      refine hc.eventually_mem (hD.mem_nhds ?_)
      rw [hzero]
      exact hSD i t ht.2
    filter_upwards [h] with θ hθ i t ht
    have e : G i (θ, Int.fract t) = G i (θ, t) := by
      have := (hper i θ).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one] at this
    rw [← e]
    exact hθ i _ ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, subset_closure (hS i t ht)⟩
  have hfr : ∀ i t, L.curve i (Int.fract t) = L.curve i t := fun i t => by
    have := (L.periodic_curve i).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at this
  have hopen : IsOpen (W.base '' Metric.ball 0 4) :=
    (W.isSurfaceWindow.isOpenEmbedding hE).isOpenMap _ Metric.isOpen_ball
  have hfar : ∀ᶠ θ in 𝓝 (0 : P), ∀ i t, p (L.curve i t) ∉ W.base '' Metric.ball 0 4 →
      p (G i (θ, t)).proj ∉ W.base '' Metric.closedBall 0 3 := by
    refine hstay (fun i => {t | p (L.curve i t) ∉ W.base '' Metric.ball 0 4}) _
      ((isCompact_closedBall _ _).image W.isSurfaceWindow.1.continuous).isClosed.isOpen_compl
      (fun i t ht => by rwa [mem_ofPred_eq, hfr]) fun i t ht h => ?_
    exact closure_minimal Subset.rfl (hopen.isClosed_compl.preimage
      (hp.continuous.comp (L.contMDiff_curve i).continuous)) ht
      (image_mono (Metric.closedBall_subset_ball (by norm_num)) h)
  have hkeep : ∀ᶠ θ in 𝓝 (0 : P), ∀ i t, χ i t ≠ 0 → p (G i (θ, t)).proj ∈ U := by
    refine hstay (fun i => {t | χ i t ≠ 0}) U hU (fun i t ht => ?_) fun i t ht => by_contra fun h =>
      let ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 ht _ (hχ0 i t h)
      hu' hu
    have := (hχper i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    rwa [mem_ofPred_eq, show Int.fract t = t - ⌊t⌋ from rfl, this]
  obtain ⟨δ, hδ, hband⟩ := Metric.eventually_nhds_iff_ball.1
    (((eventually_isFramedLinkBand Metric.isOpen_ball hG (fun i θ _ => hper i θ)
      (Metric.mem_ball_self hε) (by simpa only [hzero] using L.isFramedLinkBand)).and
      (Metric.ball_mem_nhds (0 : P) hε)).and (hfar.and hkeep))
  have hcurve : ∀ i t, (Q₀ i (t, 0)).proj = L.curve i t := fun i t =>
    congrArg TotalSpace.proj (hQ.apply_zero i (0, t))
  have hvel : ∀ i t, (curveVelocity I (fun u => p (Q₀ i (u, 0)).proj) t : E) =
      L.shadowVelocity I p i t := fun i t =>
    congrArg (fun γ : ℝ → F => (mfderiv 𝓘(ℝ) I γ t (1 : ℝ) : E))
      (funext fun u => congrArg p (hcurve i u))
  let _ : MeasurableSpace P := borel _
  have : BorelSpace P := ⟨rfl⟩
  obtain ⟨θ, hθ, hgood⟩ := exists_mem_notMem_of_null Measure.addHaar Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩
    (FramedLink.null_setOf_not_isRegularShadow_weighted_of_doublePoints hE hp Metric.isOpen_ball
      (Metric.mem_ball_self hr) (convex_ball 0 r) hQ₀ hρ hρ01
      (fun i t v hv => (hps.isInteriorPoint_iff _).1 (hQ.interior i (0, t) v (hrV hv)))
      (fun i t _ v hv => by
        have hd : MDifferentiableAt 𝓘(ℝ, Fin m → E') J (fun w => (Q i ((0, t), w)).proj) v :=
          ((contMDiffAt_proj_comp ((hQ.smooth i).contMDiffAt
            ((isOpen_univ.prod hQ.isOpen).mem_nhds ⟨trivial, hrV hv⟩))).comp v
              (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
        rw [show (fun w => p (Q₀ i (t, w)).proj) = p ∘ fun w => (Q i ((0, t), w)).proj from rfl,
          mfderiv_comp v (hp.mdifferentiable (by simp) _) hd]
        exact (hlin.surjective _).comp (hsurj i (0, t) (by simp) v (hrV hv)))
      (fun i t h => by
        rw [hvel]
        exact (hzone i t h).elim (fun h' => himm i t (.inl h')) (hOimm i t))
      (B := {W.base 0})
      (fun i j a b ha hb e hne => by
        simp only [hcurve, hvel, mem_singleton_iff] at e hne ⊢
        exact htr i j a b (hdouble i j a b ha hb e hne) e hne)
      (fun i j k a b c ha hb hc e e' => by
        simp only [hcurve] at e e' ⊢
        by_cases hne : L.curve i a = L.curve j b
        · exact .inl hne
        · exact hno _ (L.proj_band_mem_image i a) _ (L.proj_band_mem_image j b) _
            (L.proj_band_mem_image k c) (hdouble i j a b ha hb e hne) e e')
      Measure.addHaar)
  let τ := Real.smoothTransition
  have hmem : ∀ a : ℝ, τ a • θ ∈ Metric.ball 0 δ := fun a =>
    (convex_ball 0 δ).smul_mem_of_zero_mem (Metric.mem_ball_self hδ) hθ
      ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  have hΨ : IsSmoothFamily fun i (w : ℝ × ℝ) => G i (τ w.1 • θ, w.2) :=
    ⟨fun i => (hG i).comp_contMDiff
      (((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk
        contDiff_snd).contMDiff fun w => ⟨(hband _ (hmem w.1)).1.2, trivial⟩,
      fun a => (hband _ (hmem a)).1.1⟩
  refine ⟨_, hΨ, fun i t => by simp [τ, hzero], ?_, fun i t => ?_,
    fun i a t ht => hfix i _ t (hρ0 i t ht), fun i a t ht => (hband _ (hmem a)).2.1 i t ht⟩
  · obtain ⟨⟨hb, hθε⟩, hnear, -⟩ := hband θ hθ
    by_contra hreg
    refine hgood ⟨fun i t => hball hθε i t, fun i t hne he => ?_, hb, fun hr' => hreg ?_⟩
    · exact hnear i t (fun hm => hne (hρ0 i t hm))
        ⟨0, Metric.mem_closedBall_self (by norm_num), he.symm⟩
    · have e : (fun i t => G i (τ 1 • θ, t)) = fun i t => G i (θ, t) := by simp [τ]
      simpa only [IsSmoothFamily.member, e, G] using hr'
  · by_cases ht : p (L.curve i t) ∈ U
    · refine .inl fun a => ?_
      by_cases hc : χ i t = 0
      · show p (G i (τ a • θ, t)).proj ∈ U
        rw [hfix i _ t (mul_eq_zero_of_right _ hc)]
        exact ht
      · exact (hband _ (hmem a)).2.2 i t hc
    · exact .inr ((hχ0 i t ht).mono fun t' ht' a => hfix i _ t' (mul_eq_zero_of_right _ ht'))

end Canon.FibreWindow

end
