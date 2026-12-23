import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.SideLift
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ComponentMoves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bridge knots above the zero section

A closed curve of the surface is raised off the zero section with the height `1/2 + sin/4`. The
knot is embedded when the curve separates the two parameters of each height and is immersed at
the two turning points; families of such curves move a component above all those in the section.
Over an embedded curve the heights are arbitrary.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M} {U : Set F}

namespace Skein

variable (I) in
/-- A closed curve of the surface is a bridge loop when it separates `t` from `1/2 - t`, the two
parameters at one height, and is immersed where they agree. -/
def IsBridgeLoop (c : ℝ → F) : Prop :=
  (∀ t, Real.cos (2 * π * t) ≠ 0 → c t ≠ c (1 / 2 - t)) ∧
    ∀ t, Real.cos (2 * π * t) = 0 → curveVelocity I c t ≠ 0

/-- The height of a bridge knot. -/
def bridgeHeight (t : ℝ) : ℝ := 1 / 2 + Real.sin (2 * π * t) / 4

/-- The height of a bridge lies strictly between zero and one. -/
lemma bridgeHeight_mem (t : ℝ) : 0 < bridgeHeight t ∧ bridgeHeight t < 1 := by
  rw [bridgeHeight]
  constructor <;> linarith [Real.neg_one_le_sin (2 * π * t), Real.sin_le_one (2 * π * t)]

/-- The height of a bridge has period one. -/
lemma periodic_bridgeHeight : Periodic bridgeHeight 1 := fun t => by
  simp only [bridgeHeight]
  rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.sin_add_two_pi]

/-- The height of a bridge is smooth. -/
lemma contDiff_bridgeHeight : ContDiff ℝ ∞ bridgeHeight := by
  unfold bridgeHeight; fun_prop

/-- The derivative of the height of a bridge. -/
lemma hasDerivAt_bridgeHeight (t : ℝ) :
    HasDerivAt bridgeHeight (π / 2 * Real.cos (2 * π * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  refine ((h1.sin.div_const 4).const_add (1 / 2)).congr_deriv ?_
  ring

/-- Two parameters of one height are equal or symmetric. -/
lemma bridgeHeight_eq {t u : ℝ} (h : bridgeHeight t = bridgeHeight u) :
    (∃ k : ℤ, u = t + k) ∨ ∃ k : ℤ, u = 1 / 2 - t + k := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 (show Real.sin (2 * π * t) = Real.sin (2 * π * u) by
    simp only [bridgeHeight] at h; linarith)
  · exact .inl ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linear_combination hk)⟩
  · exact .inr ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linear_combination hk)⟩

end Skein

open Skein

variable (hb : IsIntervalBundleWithZeroSection I J p s) (R : SideHeight I J p s U)

include hb in
/-- Raised points over a smooth family, on a continuously chosen side, vary smoothly. -/
theorem SideHeight.contMDiff_raised {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Γ : P → F} (hΓ : ContMDiff 𝓘(ℝ, P) I ∞ Γ) (hΓU : ∀ q, Γ q ∈ U) {m : P → M}
    (hm : Continuous m) (hmp : ∀ q, p (m q) = Γ q ∧ m q ≠ s (p (m q))) {η : P → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη1 : ∀ q, |η q| < 1) :
    ContMDiff 𝓘(ℝ, P) J ∞ fun q => R.map (m q, η q) := fun q => by
  obtain ⟨C, hC⟩ := hb.exists_fibreChart (Γ q)
  obtain ⟨hp, hs, hps, -⟩ := hb
  have hCm : p (m q) ∈ C.dom := by rwa [(hmp q).1]
  have hne : C.height (m q) ≠ 0 := fun e => (hmp q).2 ((C.height_eq_zero_iff hCm hps).1 e)
  set a : ℝ := if 0 < C.height (m q) then 1 / 4 else -(1 / 4) with ha
  have ha' : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ a ≠ 0 := by
    rw [ha]; split_ifs <;> norm_num
  have hev : ∀ᶠ r in 𝓝 q, p (m r) ∈ C.dom ∧ 0 < a * C.height (m r) := by
    have hc : ContinuousAt (fun r => C.height (m r)) q :=
      (C.contMDiffAt_height _ hCm).continuousAt.comp_of_eq hm.continuousAt rfl
    refine Filter.Eventually.and ((hp.continuous.comp hm).continuousAt.preimage_mem_nhds
      (C.dom.isOpen.mem_nhds hCm)) ?_
    refine (continuousAt_const.mul hc).eventually_const_lt ?_
    show 0 < a * C.height (m q)
    rw [ha]
    split_ifs with h
    · linarith
    · nlinarith [(not_lt.1 h).lt_of_ne hne]
  have hpt : p (C.point (Γ q, a)) = Γ q := C.proj_point _ hC a ha'.1
  refine ((R.contMDiffAt_map (C.point (Γ q, a)) (η q) (by rw [hpt]; exact hΓU q)
    (fun e => ha'.2 ?_) (hη1 q)).comp_of_eq (((C.contMDiffAt_point _ hC a ha'.1).comp_of_eq
      (hΓ.contMDiffAt.prodMk contMDiffAt_const) rfl).prodMk
      hη.contMDiff.contMDiffAt) rfl).congr_of_eventuallyEq ?_
  · rw [← C.height_point _ hC a ha'.1, e, hpt, C.height_section _ hC]
  filter_upwards [hev] with r hr
  rw [(hmp r).1] at hr
  refine R.map_congr C _ _ _
      (by show p (C.point (Γ r, a)) ∈ U; rw [C.proj_point _ hr.1 a ha'.1]; exact hΓU r)
      ?_
    (by show p (C.point (Γ r, a)) ∈ C.dom; rw [C.proj_point _ hr.1 a ha'.1]; exact hr.1) ?_
  · show p (m r) = p (C.point (Γ r, a))
    rw [(hmp r).1, C.proj_point _ hr.1 a ha'.1]
  · show 0 < C.height (C.point (Γ r, a)) * C.height (m r)
    rw [C.height_point _ hr.1 a ha'.1]; exact hr.2

include hb

/-- A positive height over a point determines the side, and conversely equal raised points have
equal heights. -/
theorem SideHeight.height_eq_of_map_eq {m m' : M} {h h' : ℝ} (hU : p m ∈ U) (hm : m ≠ s (p m))
    (hm' : m' ≠ s (p m')) (hpe : p m' = p m) (h0 : 0 < h) (h1 : h < 1) (h0' : 0 < h')
    (h1' : h' < 1) (heq : R.map (m, h) = R.map (m', h')) : h = h' := by
  obtain ⟨C, hC⟩ := hb.exists_fibreChart (p m)
  obtain ⟨hp, hs, hps, -⟩ := hb
  have hC' : p m' ∈ C.dom := by rwa [hpe]
  have hU' : p m' ∈ U := by rwa [hpe]
  have e1 := R.height_mul_height_map_pos C hps hU hC
    (fun e => hm ((C.height_eq_zero_iff hC hps).1 e)) h0 h1
  have e2 := R.height_mul_height_map_pos C hps hU' hC'
    (fun e => hm' ((C.height_eq_zero_iff hC' hps).1 e)) h0' h1'
  have hsame : 0 < C.height m * C.height m' := by
    rw [← heq] at e2
    by_contra hle
    nlinarith [mul_pos e1 e2, mul_nonpos_of_nonneg_of_nonpos
      (mul_self_nonneg (C.height (R.map (m, h)))) (not_lt.1 hle)]
  rw [R.map_congr C m m' h' hU hpe hC hsame] at heq
  refine (R.strictMonoOn_height C hps hU hC (fun e => hm ((C.height_eq_zero_iff hC hps).1 e))).injOn
    ⟨by linarith, h1⟩ ⟨by linarith, h1'⟩ ?_
  simp only [heq]

/-- A raised curve has a velocity where its shadow has one or its height changes. -/
theorem SideHeight.curveVelocity_raised_ne_zero {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγU : ∀ u, γ u ∈ U) {m : ℝ → M} (hm : Continuous m)
    (hmp : ∀ u, p (m u) = γ u ∧ m u ≠ s (p (m u))) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη1 : ∀ u, |η u| < 1) {t : ℝ} (h : curveVelocity I γ t ≠ 0 ∨ deriv η t ≠ 0) :
    curveVelocity J (fun u => R.map (m u, η u)) t ≠ 0 := by
  intro h0
  have hK := R.contMDiff_raised hb hγ hγU hm hmp hη hη1
  obtain ⟨C, hC⟩ := hb.exists_fibreChart (γ t)
  obtain ⟨hp, hs, hps, -⟩ := hb
  have hCm : p (m t) ∈ C.dom := by rwa [(hmp t).1]
  have hKd : MDifferentiableAt 𝓘(ℝ) J (fun u => R.map (m u, η u)) t :=
    hK.mdifferentiableAt (by simp)
  have hv : curveVelocity I γ t = 0 := by
    have hproj : p ∘ (fun u => R.map (m u, η u)) = γ := funext fun u => by
      show p (R.map (m u, η u)) = γ u
      rw [R.proj_map _ _ (by rw [(hmp u).1]; exact hγU u) (hmp u).2 (hη1 u), (hmp u).1]
    have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := I) t
      (hp.mdifferentiableAt (by simp)) hKd
    rw [hproj] at hc
    exact (congrArg (fun l => l (1 : ℝ)) hc).trans
      ((congrArg (mfderiv J I p _) h0).trans (_root_.map_zero _))
  replace h := h.resolve_left (not_not.2 hv)
  have hne : C.height (m t) ≠ 0 := fun e => (hmp t).2 ((C.height_eq_zero_iff hCm hps).1 e)
  set a := C.height (m t)
  have haI : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := C.height_mem _ hCm
  -- the height in the chart as a function of the shadow and the height parameter
  let Φ : F × ℝ → ℝ := fun z => C.height (R.map (C.point (z.1, a), z.2))
  have hpt : p (C.point (γ t, a)) = γ t := C.proj_point _ hC a haI
  have hpm : C.point (γ t, a) = m t := by rw [← (hmp t).1]; exact C.point_height _ hCm
  have hin : p (C.point (γ t, a)) ∈ U := by rw [hpt]; exact hγU t
  have hoff : C.point (γ t, a) ≠ s (p (C.point (γ t, a))) := by rw [hpm]; exact (hmp t).2
  have hΦ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) Φ (γ t, η t) :=
    ((C.contMDiffAt_height (R.map (C.point (γ t, a), η t))
      (by rw [R.proj_map _ _ hin hoff (hη1 t), hpt]; exact hC)).comp_of_eq
      ((R.contMDiffAt_map _ _ hin hoff (hη1 t)).comp_of_eq
        (((C.contMDiffAt_point _ hC a haI).comp_of_eq
          (contMDiffAt_fst.prodMk contMDiffAt_const) rfl).prodMk contMDiffAt_snd) rfl)
      rfl).mdifferentiableAt (by simp)
  have hw : (fun u => C.height (R.map (m u, η u))) =ᶠ[𝓝 t] fun u => Φ (γ u, η u) := by
    have hc : ContinuousAt (fun u => C.height (m u)) t :=
      (C.contMDiffAt_height _ hCm).continuousAt.comp_of_eq hm.continuousAt rfl
    filter_upwards [(hp.continuous.comp hm).continuousAt.preimage_mem_nhds
      (C.dom.isOpen.mem_nhds hCm), (continuousAt_const.mul hc).eventually_const_lt
        (show 0 < a * C.height (m t) from mul_self_pos.2 hne)] with u hu hu'
    change p (m u) ∈ C.dom at hu
    have hu2 : p (C.point (γ u, a)) = γ u := C.proj_point _ ((hmp u).1 ▸ hu) a haI
    refine congrArg C.height (R.map_congr C _ _ _ (by rw [hu2]; exact hγU u)
      (by rw [hu2, (hmp u).1]) (by rw [hu2, ← (hmp u).1]; exact hu) ?_)
    rw [C.height_point _ ((hmp u).1 ▸ hu) a haI]
    exact hu'
  have hpair : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t :=
    (hγ.mdifferentiableAt (by simp)).prodMk (hη.contMDiff.mdifferentiableAt (by simp))
  have hline : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun k : ℝ => (γ t, k)) (η t) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  -- the derivative along the fibre
  have hd : deriv (fun u => C.height (R.map (m u, η u))) t =
      deriv η t * deriv (fun k => C.height (R.map (m t, k))) (η t) := by
    rw [hw.deriv_eq]
    have key : ∀ {f : ℝ → F × ℝ} {x : ℝ}, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) f x →
        f x = (γ t, η t) → deriv (Φ ∘ f) x =
          mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Φ (γ t, η t) (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) f x (1 : ℝ)) := by
      intro f x hf hfx
      have hc := mfderiv_comp (I'' := 𝓘(ℝ)) x (hfx.symm ▸ hΦ) hf
      rw [mfderiv_eq_fderiv] at hc
      have := congrArg (fun l => l (1 : ℝ)) hc
      rw [hfx] at this
      rw [← fderiv_apply_one_eq_deriv]
      exact this
    have e1 := key hpair rfl
    have e2 := key hline rfl
    have v1 : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t (1 : ℝ) =
        ((0 : E), deriv η t) := by
      rw [mfderiv_prodMk (hγ.mdifferentiableAt (by simp))
        (hη.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact Prod.ext hv (fderiv_apply_one_eq_deriv (f := η) (x := t))
    have v2 : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun k : ℝ => (γ t, k)) (η t) (1 : ℝ) =
        ((0 : E), (1 : ℝ)) := by
      rw [mfderiv_prodMk (g := fun k : ℝ => k) mdifferentiableAt_const mdifferentiableAt_id,
        mfderiv_const, show (fun k : ℝ => k) = id from rfl, mfderiv_id]
      rfl
    rw [v1] at e1
    rw [v2] at e2
    have hlhs : (fun k => C.height (R.map (m t, k))) = Φ ∘ fun k : ℝ => (γ t, k) :=
      funext fun k => by simp only [Function.comp_apply, Φ, hpm]
    rw [hlhs, e2]
    refine e1.trans ?_
    have : ((0 : E), deriv η t) = deriv η t • (((0 : E), (1 : ℝ)) : E × ℝ) := by simp
    rw [this]
    exact (map_smul _ _ _).trans (smul_eq_mul _ _)
  have hpos := R.deriv_pos C (m t) (η t) (by rw [(hmp t).1]; exact hγU t) hCm hne (hη1 t)
  have hzero : deriv (fun u => C.height (R.map (m u, η u))) t = 0 := by
    have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := 𝓘(ℝ)) t
      ((C.contMDiffAt_height _ (by
        rw [R.proj_map _ _ (by rw [(hmp t).1]; exact hγU t) (hmp t).2 (hη1 t)]
        exact hCm)).mdifferentiableAt (by simp)) hKd
    rw [mfderiv_eq_fderiv] at hc
    rw [← fderiv_apply_one_eq_deriv]
    exact (congrArg (fun l => l (1 : ℝ)) hc).trans
      ((congrArg (mfderiv J 𝓘(ℝ) C.height _) h0).trans (_root_.map_zero _))
  rw [hd] at hzero
  rw [(mul_eq_zero.1 hzero).resolve_left h, mul_zero] at hpos
  exact hpos.false

omit hb

namespace Skein

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ M] [T2Space M] {o : ManifoldOrientation J M}
  {A' : Type*} [CommRing A'] {A : A'ˣ} {L : FramedLink J M} {i : Fin L.numComponents}
  (hE : finrank ℝ E' = 3) (hsec : ∀ j, j ≠ i → ∀ t, L.curve j t = s (p (L.curve j t)))

include hb hE hsec

/-- Bridge loops that follow one another in a smooth family give bridge knots of one class. -/
theorem IsReachable.bridge_family {Γ : ℝ × ℝ → F} (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Γ)
    (hper : ∀ r, Periodic (fun t => Γ (r, t)) 1) (hΓU : ∀ q, Γ q ∈ U) {m : ℝ × ℝ → M}
    (hm : Continuous m) (hmper : ∀ r, Periodic (fun t => m (r, t)) 1)
    (hmp : ∀ q, p (m q) = Γ q ∧ m q ≠ s (p (m q))) {a b : ℝ}
    (hloop : ∀ r ∈ uIcc a b, IsBridgeLoop I fun t => Γ (r, t))
    (h : IsReachable o A' A L i fun t => R.map (m (a, t), bridgeHeight t)) :
    IsReachable o A' A L i fun t => R.map (m (b, t), bridgeHeight t) := by
  have hη1 : ∀ t, |bridgeHeight t| < 1 := fun t =>
    abs_lt.2 ⟨by linarith [(bridgeHeight_mem t).1], (bridgeHeight_mem t).2⟩
  have hU : ∀ q, p (m q) ∈ U := fun q => by rw [(hmp q).1]; exact hΓU q
  have hproj : ∀ r t, p (R.map (m (r, t), bridgeHeight t)) = Γ (r, t) := fun r t => by
    rw [R.proj_map _ _ (hU _) (hmp _).2 (hη1 t), (hmp _).1]
  refine h.of_family hE (K := fun q => R.map (m q, bridgeHeight q.2))
    (R.contMDiff_raised hb hΓ hΓU hm hmp (contDiff_bridgeHeight.comp contDiff_snd) fun q => hη1 q.2)
    (fun r t => ?_) (a := a) (b := b) (fun r hr t => ?_) (fun r hr t u heq => ?_)
    (fun r hr j hj t u heq => ?_) (fun t => rfl) fun t => rfl
  · show R.map (m (r, t + 1), bridgeHeight (t + 1)) = R.map (m (r, t), bridgeHeight t)
    rw [show m (r, t + 1) = m (r, t) from hmper r t, periodic_bridgeHeight t]
  · refine R.curveVelocity_raised_ne_zero hb (γ := fun t => Γ (r, t))
      (hΓ.comp (contDiff_const.prodMk contDiff_id).contMDiff) (fun t => hΓU _)
      (hm.comp (continuous_const.prodMk continuous_id)) (fun t => hmp _) contDiff_bridgeHeight
          hη1 ?_
    by_cases hc : Real.cos (2 * π * t) = 0
    · exact .inl ((hloop r hr).2 t hc)
    · refine .inr ?_
      rw [(hasDerivAt_bridgeHeight t).deriv]
      exact mul_ne_zero (by positivity) hc
  · have hΓeq : Γ (r, t) = Γ (r, u) := by rw [← hproj r t, ← hproj r u]; exact congrArg p heq
    have hh := R.height_eq_of_map_eq hb (hU (r, t)) (hmp (r, t)).2 (hmp (r, u)).2
      (by rw [(hmp _).1, (hmp _).1, hΓeq]) (bridgeHeight_mem t).1 (bridgeHeight_mem t).2
      (bridgeHeight_mem u).1 (bridgeHeight_mem u).2 heq
    rcases bridgeHeight_eq hh with hk | ⟨k, hk⟩
    · exact hk
    · by_cases hc : Real.cos (2 * π * t) = 0
      · obtain ⟨l, hl⟩ := Real.cos_eq_zero_iff.1 hc
        have ht : t = (2 * l + 1) / 4 :=
          mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linear_combination hl)
        exact ⟨k - l, by rw [hk, ht]; push_cast; ring⟩
      · refine absurd (hΓeq.trans ?_) ((hloop r hr).1 t hc)
        have hp1 : Γ (r, 1 / 2 - t + (k : ℝ)) = Γ (r, 1 / 2 - t) := by
          simpa using (hper r).int_mul k (1 / 2 - t)
        show Γ (r, u) = Γ (r, 1 / 2 - t)
        rw [hk, hp1]
  · obtain ⟨C, hC⟩ := hb.exists_fibreChart (Γ (r, t))
    obtain ⟨-, -, hps, -⟩ := hb
    have hCm : p (m (r, t)) ∈ C.dom := by rwa [(hmp _).1]
    have hne : C.height (m (r, t)) ≠ 0 := fun e => (hmp _).2 ((C.height_eq_zero_iff hCm hps).1 e)
    have := R.height_mul_height_map_pos C hps (hU (r, t)) hCm hne (bridgeHeight_mem t).1
      (bridgeHeight_mem t).2
    change R.map (m (r, t), bridgeHeight t) = L.curve j u at heq
    have hps' := hproj r t
    rw [heq] at hps'
    rw [heq, hsec j hj u, hps', C.height_section _ hC, mul_zero] at this
    exact this.false

/-- Over an embedded curve a component may take any heights, as long as it keeps clear of the
components in the section. -/
theorem IsReachable.change_heights (c : SimpleClosedCurve I F) (hcU : ∀ t, c t ∈ U) {m : ℝ → M}
    (hm : Continuous m) (hmper : Periodic m 1) (hmp : ∀ t, p (m t) = c t ∧ m t ≠ s (p (m t)))
    {η₀ η₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ η₀) (h₁ : ContDiff ℝ ∞ η₁) (h₀p : Periodic η₀ 1)
    (h₁p : Periodic η₁ 1) (h₀m : ∀ t, η₀ t ∈ Ico (0 : ℝ) 1) (h₁m : ∀ t, η₁ t ∈ Ico (0 : ℝ) 1)
    (hclear : ∀ j, j ≠ i → ∀ t u, c t = p (L.curve j u) → 0 < η₀ t ∧ 0 < η₁ t)
    (h : IsReachable o A' A L i fun t => R.map (m t, η₀ t)) :
    IsReachable o A' A L i fun t => R.map (m t, η₁ t) := by
  let η : ℝ × ℝ → ℝ := fun q =>
    (1 - Real.smoothTransition q.1) * η₀ q.2 + Real.smoothTransition q.1 * η₁ q.2
  have hη : ContDiff ℝ ∞ η :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (h₀.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (h₁.comp contDiff_snd))
  have hηI : ∀ q, η q ∈ Ico (0 : ℝ) 1 := fun q => (convex_Ico (0 : ℝ) 1) (h₀m q.2) (h₁m q.2)
    (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
    (sub_add_cancel _ _)
  have hηpos : ∀ q : ℝ × ℝ, 0 < η₀ q.2 → 0 < η₁ q.2 → 0 < η q := fun q a b =>
    (convex_Ioi (0 : ℝ)) (show η₀ q.2 ∈ Ioi 0 from a) (show η₁ q.2 ∈ Ioi 0 from b)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  have hη1 : ∀ q, |η q| < 1 := fun q => abs_lt.2 ⟨by linarith [(hηI q).1], (hηI q).2⟩
  have hU : ∀ t, p (m t) ∈ U := fun t => by rw [(hmp t).1]; exact hcU t
  have hproj : ∀ r t, p (R.map (m t, η (r, t))) = c t := fun r t => by
    rw [R.proj_map _ _ (hU t) (hmp t).2 (hη1 _), (hmp t).1]
  refine h.of_family hE (K := fun q => R.map (m q.2, η q))
    (R.contMDiff_raised hb (Γ := fun q : ℝ × ℝ => c q.2)
      (c.contMDiff_toFun.comp contDiff_snd.contMDiff) (fun q => hcU _) (hm.comp continuous_snd)
      (fun q => hmp q.2) hη hη1)
    (fun r t => ?_) (a := 0) (b := 1) (fun r _ t => ?_) (fun r _ t u heq => ?_)
    (fun r _ j hj t u heq => ?_) (fun t => ?_) fun t => ?_
  · show R.map (m (t + 1), η (r, t + 1)) = R.map (m t, η (r, t))
    rw [hmper t, show η (r, t + 1) = η (r, t) by simp only [η, h₀p t, h₁p t]]
  · exact R.curveVelocity_raised_ne_zero hb (γ := c.toFun) c.contMDiff_toFun hcU hm hmp
      (η := fun t => η (r, t)) (hη.comp (contDiff_const.prodMk contDiff_id)) (fun t => hη1 _)
      (.inl (c.immersion t))
  · refine c.injective_mod t u ?_
    show c t = c u
    rw [← hproj r t, ← hproj r u]
    exact congrArg p heq
  · change R.map (m t, η (r, t)) = L.curve j u at heq
    have hpu : c t = p (L.curve j u) := by rw [← heq, hproj r t]
    obtain ⟨ha, hb'⟩ := hclear j hj t u hpu
    obtain ⟨C, hC⟩ := hb.exists_fibreChart (c t)
    obtain ⟨-, -, hps, -⟩ := hb
    have hCm : p (m t) ∈ C.dom := by rwa [(hmp t).1]
    have := R.height_mul_height_map_pos C hps (hU t) hCm
      (fun e => (hmp t).2 ((C.height_eq_zero_iff hCm hps).1 e)) (hηpos (r, t) ha hb') (hηI _).2
    rw [heq, hsec j hj u, ← hpu, C.height_section _ hC, mul_zero] at this
    exact this.false
  · simp [η, Real.smoothTransition.zero]
  · simp [η, Real.smoothTransition.one]

end Skein

end Canon
