/-
Tubes about given circles which leave a surface through them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Family
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Germs
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Tubes which leave a surface

Reference tubes `K` read a surface through their cores as the plane of the imaginary normal
coordinate.  Tubes on the same cores which have a constant normal direction off that surface have,
after a change of parameters, the germs of the reference tubes up to isotopy.

## Main results

* `HandleCalculus.exists_tubeLift_near`: a map near the core of a tube read in its coordinates.
* `HandleCalculus.exists_reparam_isGermJoined`: the germs are joined.
-/

open Set Filter Function Metric Topology Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Cerf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m : ℕ} {K : Fin m → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Two coordinates of one point in a tube agree when their parameters are near. -/
theorem tube_coord_unique (hK : IsTubes K) {i : Fin m} {p q : ℝ × ℂ} {s : ℝ}
    (h : K i p = K i q) (hp : |p.1 - s| < 1) (hq : |q.1 - s| < 1) : p = q := by
  obtain ⟨-, hw, n, hn⟩ := hK.injective i i p.1 q.1 p.2 q.2 h
  have hπ := Real.pi_gt_three
  have hp' := abs_lt.1 hp
  have hq' := abs_lt.1 hq
  obtain rfl : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · exact h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  exact Prod.ext (by simpa [sub_eq_zero] using hn) hw

/-- A periodic map whose core runs in a tube is read, after shrinking, in the coordinates of
the tube. -/
theorem exists_tubeLift_near (hK : IsTubes K) (i : Fin m) {F : ℝ × ℂ → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F)
    (hFp : ∀ t w, F (t + 2 * π, w) = F (t, w)) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθp : ∀ s, θ (s + 2 * π) = θ s + 2 * π) (hcore : ∀ s, F (s, 0) = K i (θ s, 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ H : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ H ∧
      (∀ p, K i (H p) = F (p.1, squeezeMix 0 r p.2)) ∧ (∀ s, H (s, 0) = (θ s, 0)) ∧
      ∀ t w, H (t + 2 * π, w) = H (t, w) + (2 * π, 0) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℂ → ℝ × ℂ,
      ∀ p q, K i q = F p → |q.1 - θ p.1| < 1 → G p = q := by
    refine ⟨fun p => if h : ∃ q : ℝ × ℂ, K i q = F p ∧ |q.1 - θ p.1| < 1 then h.choose
      else (θ p.1, 0), fun p q h1 h2 => ?_⟩
    have h : ∃ q : ℝ × ℂ, K i q = F p ∧ |q.1 - θ p.1| < 1 := ⟨q, h1, h2⟩
    simp only [dif_pos h]
    exact tube_coord_unique hK (h.choose_spec.1.trans h1.symm) h.choose_spec.2 h2
  set Ex : ℝ × ℂ → Prop := fun p => ∃ q : ℝ × ℂ, K i q = F p ∧ |q.1 - θ p.1| < 1
  have hGx : ∀ p, Ex p → K i (G p) = F p ∧ |(G p).1 - θ p.1| < 1 := fun p ⟨q, h1, h2⟩ => by
    rw [hG p q h1 h2]
    exact ⟨h1, h2⟩
  -- the reading commutes with the period
  have hθn : ∀ (n : ℤ) s, θ (s + n * (2 * π)) = θ s + n * (2 * π) := fun n s => by
    have hp : Periodic (fun s => θ s - s) (2 * π) := fun s => by
      show θ (s + 2 * π) - (s + 2 * π) = θ s - s
      rw [hθp]; ring
    have h : θ (s + n * (2 * π)) - (s + n * (2 * π)) = θ s - s := hp.int_mul n s
    linarith
  have hshift : ∀ (n : ℤ) p, Ex p → Ex (p + ((n * (2 * π) : ℝ), (0 : ℂ))) ∧
      G (p + ((n * (2 * π) : ℝ), (0 : ℂ))) = G p + ((n * (2 * π) : ℝ), (0 : ℂ)) := by
    rintro n ⟨t, w⟩ hp
    obtain ⟨h1, h2⟩ := hGx _ hp
    have e1 : K i (G (t, w) + ((n * (2 * π) : ℝ), (0 : ℂ))) =
        F ((t, w) + ((n * (2 * π) : ℝ), (0 : ℂ))) := by
      rw [show ((t, w) : ℝ × ℂ) + ((n * (2 * π) : ℝ), (0 : ℂ)) = (t + n * (2 * π), w) by simp,
        apply_add_int hFp, ← h1, show G (t, w) +
        ((n * (2 * π) : ℝ), (0 : ℂ)) = ((G (t, w)).1 + n * (2 * π), (G (t, w)).2) from
          Prod.ext rfl (add_zero _), apply_add_int (hK.periodic i)]
    have e2 : |(G (t, w) + ((n * (2 * π) : ℝ), (0 : ℂ))).1 -
        θ ((t, w) + ((n * (2 * π) : ℝ), (0 : ℂ))).1| < 1 := by
      simpa [hθn] using h2
    exact ⟨⟨_, e1, e2⟩, hG _ _ e1 e2⟩
  -- a smooth local reading near the core
  have hloc : ∀ s, ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ G p ∧ ∀ᶠ q in 𝓝 p, Ex q := fun s => by
    have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (K i) (θ s, 0) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall (hK.contMDiff i))
        (hK.mfderiv_bijective i _)
    set L := hl.localInverse
    have hFc : Tendsto F (𝓝 (s, 0)) (𝓝 (K i (θ s, 0))) := hcore s ▸ hF.continuous.tendsto _
    have hsrc : L.source ∈ 𝓝 (K i (θ s, 0)) :=
      hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
    have hL0 : L (K i (θ s, 0)) = (θ s, 0) :=
      hl.localInverse_eventuallyEq_left.self_of_nhds
    have hLc : ContinuousAt L (K i (θ s, 0)) :=
      (hl.contmdiffOn_localInverse.contMDiffAt hsrc).continuousAt
    have hnear : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℂ), F p ∈ L.source ∧ |(L (F p)).1 - θ p.1| < 1 := by
      refine (hFc.eventually hsrc).and ?_
      have hc : Tendsto (fun p : ℝ × ℂ => |(L (F p)).1 - θ p.1|) (𝓝 (s, 0)) (𝓝 0) := by
        have h1 : Tendsto (fun p => (L (F p)).1) (𝓝 ((s, 0) : ℝ × ℂ)) (𝓝 (θ s)) := by
          have := (continuous_fst.tendsto _).comp (hLc.tendsto.comp hFc)
          rw [hL0] at this
          exact this
        simpa using (h1.sub ((hθ.comp continuous_fst).tendsto (s, 0))).abs
      exact hc.eventually (gt_mem_nhds one_pos)
    filter_upwards [hnear.eventually_nhds] with p hp
    have hq : ∀ q, F q ∈ L.source ∧ |(L (F q)).1 - θ q.1| < 1 → K i (L (F q)) = F q :=
      fun q hq => hl.localInverse_right_inv hq.1
    refine ⟨?_, hp.mono fun q h => ⟨_, hq q h, h.2⟩⟩
    have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (L ∘ F) p :=
      (hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hp.self_of_nhds.1)).comp p (hF p)
    have hc' : ContDiffAt ℝ ∞ (L ∘ F) p := by
      rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hc
    exact hc'.congr_of_eventuallyEq
      (hp.mono fun q h => hG q _ (hq q h) h.2)
  -- one radius
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * π),
      ContDiffAt ℝ ∞ G (s, w) ∧ ∀ᶠ q in 𝓝 (s, w), Ex q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    exact (continuous_swap.tendsto ((0 : ℂ), s)).eventually (hloc s)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
  have hall : ∀ s w, ‖w‖ < δ → ContDiffAt ℝ ∞ G (s, w) ∧ Ex (s, w) := fun s w hw => by
    obtain ⟨n, hn⟩ := exists_add_int_mem_Icc s
    obtain ⟨hs, he⟩ := hδb (y := w) (by rwa [dist_zero_right]) _ hn
    set v : ℝ × ℂ := ((n * (2 * π) : ℝ), 0)
    have hv : ((-n : ℤ) * (2 * π) : ℝ) = -(n * (2 * π)) := by push_cast; ring
    have hback : ∀ q, Ex (q + v) → Ex q ∧ G q = G (q + v) - v := fun q hq => by
      obtain ⟨h1, h2⟩ := hshift (-n) _ hq
      rw [hv, show q + v + ((-(n * (2 * π)) : ℝ), (0 : ℂ)) = q by
        ext <;> simp [v]] at h1 h2
      refine ⟨h1, h2.trans ?_⟩
      ext <;> simp [v, sub_eq_add_neg]
    have hsv : ((s, w) : ℝ × ℂ) + v = (s + n * (2 * π), w) := by simp [v]
    have hev' : ∀ᶠ q in 𝓝 ((s, w) : ℝ × ℂ), Ex (q + v) :=
      ((continuous_add_const v).tendsto' _ _ hsv).eventually he
    refine ⟨?_, (hback _ hev'.self_of_nhds).1⟩
    have hc : ContDiffAt ℝ ∞ (fun q => G (q + v) - v) (s, w) :=
      (ContDiffAt.comp (s, w) (hsv ▸ hs) (contDiffAt_id.add contDiffAt_const)).sub
        contDiffAt_const
    exact hc.congr_of_eventuallyEq (hev'.mono fun q hq => (hback q hq).2)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by positivity)] with r hr
  have hr' : ∀ w : ℂ, ‖squeezeMix 0 r w‖ < δ := fun w =>
    (norm_squeezeMix_zero_lt hr.1 w).trans (by linarith [hr.2])
  refine ⟨fun p => G (p.1, squeezeMix 0 r p.2), ?_, fun p => (hGx _ (hall _ _ (hr' _)).2).1,
    fun s => ?_, fun t w => ?_⟩
  · have hin : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, squeezeMix 0 r p.2) :=
      contDiff_fst.prodMk
        (contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), r))).prodMk contDiff_snd))
    exact contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp (g := G) p (hall _ _ (hr' _)).1 hin.contDiffAt
  · have h0 : squeezeMix 0 r 0 = 0 := by simp [squeezeMix]
    show G (s, squeezeMix 0 r 0) = _
    rw [h0]
    exact hG _ _ (hcore s).symm (by simp)
  · have := (hshift 1 _ (hall t _ (hr' w)).2).2
    simpa [Prod.mk_add_mk] using this

/-- The area of two normal vectors. -/
def normalDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- The map which is linear in the normal coordinate with two given columns. -/
def normalModel (θ : ℝ → ℝ) (a b : ℝ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (θ p.1, p.2.re • a p.1 + p.2.im • b p.1)

/-- The model of the identity. -/
theorem normalModel_id : normalModel id (fun _ => 1) (fun _ => I) = id := by
  funext p
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [normalModel]

/-- Maps which keep the core and have independent normal columns have bijective derivatives on
it. -/
theorem bijective_fderiv_core {H : ℝ × ℂ → ℝ × ℂ} (hH : ContDiff ℝ ∞ H) {θ : ℝ → ℝ}
    (h0 : ∀ s, H (s, 0) = (θ s, 0)) {s c : ℝ} (hc : HasDerivAt θ c s) (hc0 : c ≠ 0)
    (hdet : normalDet (fderiv ℝ H (s, 0) (0, 1)).2 (fderiv ℝ H (s, 0) (0, I)).2 ≠ 0) :
    Bijective (fderiv ℝ H (s, 0)) := by
  set D := fderiv ℝ H (s, 0)
  have h1 : D (1, 0) = (c, 0) := by
    have hl : HasDerivAt (fun t => H (t, 0)) (D (1, 0)) s :=
      (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
    exact hl.unique ((hc.prodMk (hasDerivAt_const s (0 : ℂ))).congr_of_eventuallyEq
      (.of_forall h0))
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have hsplit : v = v.1 • ((1 : ℝ), (0 : ℂ)) + (v.2.re • ((0 : ℝ), (1 : ℂ)) +
        v.2.im • ((0 : ℝ), I)) := by
      refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, h1] at hv
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_zero] at hv2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at hv1
    have e1 := congrArg Complex.re hv2
    have e2 := congrArg Complex.im hv2
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.zero_re,
      Complex.zero_im, smul_eq_mul] at e1 e2
    have hre : v.2.re = 0 := by
      refine (mul_eq_zero.1 (?_ : v.2.re * normalDet (D (0, 1)).2 (D (0, I)).2 = 0)).resolve_right
        hdet
      unfold normalDet
      linear_combination (D (0, I)).2.im * e1 - (D (0, I)).2.re * e2
    have him : v.2.im = 0 := by
      refine (mul_eq_zero.1 (?_ : v.2.im * normalDet (D (0, 1)).2 (D (0, I)).2 = 0)).resolve_right
        hdet
      unfold normalDet
      linear_combination (D (0, 1)).2.re * e2 - (D (0, 1)).2.im * e1
    have hv0 : v.2 = 0 := Complex.ext hre him
    rw [hre, him] at hv1
    have hv1' : v.1 = 0 := by simpa [hc0] using hv1
    exact Prod.ext hv1' hv0
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The normal columns of a model. -/
theorem fderiv_normalModel {θ : ℝ → ℝ} {a b : ℝ → ℂ} (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (s : ℝ) (z : ℂ) :
    (fderiv ℝ (normalModel θ a b) (s, 0) (0, z)).2 = z.re • a s + z.im • b s := by
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re) (Complex.reCLM.comp (.snd ℝ ℝ ℂ))
      ((s, 0) : ℝ × ℂ) := (Complex.reCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im) (Complex.imCLM.comp (.snd ℝ ℝ ℂ))
      ((s, 0) : ℝ × ℂ) := (Complex.imCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have hfst : HasFDerivAt (fun p : ℝ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) (s, 0) :=
    hasFDerivAt_fst
  have h : HasFDerivAt (normalModel θ a b) _ ((s, 0) : ℝ × ℂ) :=
    ((hθ.differentiable (by simp) s).hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hfst).prodMk
      ((hre.smul ((ha.differentiable (by simp) s).hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hfst)).add
        (him.smul ((hb.differentiable (by simp) s).hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hfst)))
  rw [h.fderiv]
  simp

omit [IsManifold (𝓡 3) ∞ N] in
/-- Changes of the parameters of tubes give tubes. -/
theorem isTubes_reparam {S : Fin m → ℝ × ℂ → N} (hS : IsTubes S) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (σ : Fin m → ℂ ≃L[ℝ] ℂ) :
    IsTubes fun i (p : ℝ × ℂ) => S i (ε i * p.1, σ i p.2) where
  contMDiff i := (hS.contMDiff i).comp (contMDiff_prod_of_contDiff
    ((contDiff_const.mul contDiff_fst).prodMk ((σ i).contDiff.comp contDiff_snd)))
  periodic i t w := by
    rcases hε i with h | h
    · simp [h, hS.periodic]
    · rw [h, show (-1 : ℝ) * (t + 2 * π) = -1 * t + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      exact apply_add_int (hS.periodic i) _ _ _
  mfderiv_bijective i p := by
    have hne : ε i ≠ 0 := by rcases hε i with h | h <;> simp [h]
    set L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      ((ε i) • ContinuousLinearMap.id ℝ ℝ).prodMap (σ i).toContinuousLinearMap
    refine bijective_mfderiv_comp_prod (Ψ := L) (hS.contMDiff i) L.contDiff
      (hS.mfderiv_bijective i _) ?_
    rw [L.fderiv]
    have hi : Injective L := fun u v h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (mul_left_cancel₀ hne (by simpa [L] using h1))
        ((σ i).injective (by simpa [L] using h2))
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩
  injective i j s t w w' h := by
    obtain ⟨rfl, hw, n, hn⟩ := hS.injective _ _ _ _ _ _ h
    refine ⟨rfl, (σ i).injective hw, ?_⟩
    rcases hε i with h | h <;> rw [h] at hn
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

variable [T2Space N] {τ₀ : Fin 0 → ℝ × ℂ → N}

/-- Families of coordinates which keep the cores, with independent columns, join the germs. -/
theorem isGermJoined_coord (hK : IsTubes K) {Ψ : ℝ → Fin m → ℝ × ℂ → ℝ × ℂ}
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Ψ q.1 i q.2)
    (hΨp : ∀ v i t w, Ψ v i (t + 2 * π, w) = Ψ v i (t, w) + (2 * π, 0))
    {θ θ' : ℝ → Fin m → ℝ → ℝ} (h0 : ∀ v i s, Ψ v i (s, 0) = (θ v i s, 0))
    (hθ : ∀ v i s, HasDerivAt (θ v i) (θ' v i s) s)
    (hpos : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, 0 < θ' v i s)
    (hdet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, normalDet (fderiv ℝ (Ψ v i) (s, 0) (0, 1)).2
      (fderiv ℝ (Ψ v i) (s, 0) (0, I)).2 ≠ 0) :
    IsGermJoined τ₀ (fun i => K i ∘ Ψ 0 i) fun i => K i ∘ Ψ 1 i := by
  have hτ : IsTubes τ₀ := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  refine isGermJoined_comp hτ hK.contMDiff hK.periodic (S := univ)
    (fun i s w _ => hK.mfderiv_bijective i (s, w))
    (fun i j s t w _ w' _ => hK.injective i j s t w w') hΨ hΨp (fun v hv i x y e => ?_)
    (fun v hv i s => ?_) (fun _ _ _ _ => mem_univ _) fun _ _ _ a => a.elim0
  · have hmono : StrictMono (θ v i) := strictMono_of_deriv_pos fun s => by
      rw [(hθ v i s).deriv]
      exact hpos v hv i s
    simp only [h0, Prod.mk.injEq] at e
    exact hmono.injective e.1
  · exact bijective_fderiv_core ((hΨ i).comp (contDiff_const.prodMk contDiff_id)) (h0 v i)
      (hθ v i s) (hpos v hv i s).ne' (hdet v hv i s)

/-- Families of models join the germs. -/
theorem isGermJoined_normalModel (hK : IsTubes K) {θ θ' : ℝ → Fin m → ℝ → ℝ}
    {a b : ℝ → Fin m → ℝ → ℂ} (hθs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (has : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 i q.2)
    (hbs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => b q.1 i q.2)
    (hθp : ∀ v i s, θ v i (s + 2 * π) = θ v i s + 2 * π)
    (hap : ∀ v i, Periodic (a v i) (2 * π)) (hbp : ∀ v i, Periodic (b v i) (2 * π))
    (hθ : ∀ v i s, HasDerivAt (θ v i) (θ' v i s) s)
    (hpos : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, 0 < θ' v i s)
    (hdet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, normalDet (a v i s) (b v i s) ≠ 0) :
    IsGermJoined τ₀ (fun i => K i ∘ normalModel (θ 0 i) (a 0 i) (b 0 i))
      fun i => K i ∘ normalModel (θ 1 i) (a 1 i) (b 1 i) := by
  refine isGermJoined_coord hK (Ψ := fun v i => normalModel (θ v i) (a v i) (b v i)) (fun i => ?_)
    (fun v i t w => by simp [normalModel, hθp, hap v i t, hbp v i t])
    (fun v i s => by simp [normalModel]) hθ hpos fun v hv i s => ?_
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1, q.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hn : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
    exact ((hθs i).comp h).prodMk (((Complex.reCLM.contDiff.comp hn).smul ((has i).comp h)).add
      ((Complex.imCLM.contDiff.comp hn).smul ((hbs i).comp h)))
  · have hs : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Fin m → ℝ → F},
        ContDiff ℝ ∞ (fun q : ℝ × ℝ => f q.1 i q.2) → ContDiff ℝ ∞ (f v i) := fun h =>
      h.comp (contDiff_const.prodMk contDiff_id)
    rw [fderiv_normalModel (hs (hθs i)) (hs (has i)) (hs (hbs i)),
      fderiv_normalModel (hs (hθs i)) (hs (has i)) (hs (hbs i))]
    simpa using hdet v hv i s

/-- A continuous function without zeros keeps its sign. -/
theorem mul_pos_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, f s ≠ 0) (s t : ℝ) :
    0 < f s * f t := by
  rcases lt_or_gt_of_ne (h0 s) with hs | hs <;> rcases lt_or_gt_of_ne (h0 t) with ht | ht
  · exact mul_pos_of_neg_of_neg hs ht
  · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨s, hs.le⟩ ⟨t, ht.le⟩
    exact absurd hu (h0 u)
  · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨t, ht.le⟩ ⟨s, hs.le⟩
    exact absurd hu (h0 u)
  · exact mul_pos hs ht

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A loop along the core of a tube has nowhere zero velocity. -/
theorem curveVelocity_core_ne_zero {S : Fin m → ℝ × ℂ → N} (hS : IsTubes S) (i : Fin m)
    (t : ℝ) : Canon.curveVelocity (𝓡 3) (fun t : ℝ => S i (2 * π * t, 0)) t ≠ 0 := by
  have hb := hS.mfderiv_bijective i (2 * π * t, 0)
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  intro h0
  unfold Canon.curveVelocity at h0
  have hD : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => S i (2 * π * t, 0)) t = _ :=
    (((hS.contMDiff i).mdifferentiableAt (x := (2 * π * t, 0)) (by simp)).hasMFDerivAt.comp t
      (hl.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℂ) t))).mfderiv
  replace h0 := (DFunLike.congr_fun hD (1 : ℝ)).symm.trans h0
  have h1 := hb.injective (h0.trans (map_zero _).symm)
  exact Real.two_pi_pos.ne' ((one_smul ℝ (2 * π)).symm.trans (congrArg Prod.fst h1))

/-- The core of a tube runs in the core of another one of the same circle with degree `±1`. -/
theorem exists_core_reparam (hK : IsTubes K) {S : Fin m → ℝ × ℂ → N} (hS : IsTubes S) (i : Fin m)
    (hcore : ∀ s, ∃ t, S i (s, 0) = K i (t, 0)) :
    ∃ (d : ℝ) (θ : ℝ → ℝ), (d = 1 ∨ d = -1) ∧ ContDiff ℝ ∞ θ ∧ (∀ s, 0 < deriv θ s) ∧
      (∀ s, θ (s + 2 * π) = θ s + 2 * π) ∧ ∀ s, S i (d * s, 0) = K i (θ s, 0) := by
  have hloop : ∀ {T : Fin m → ℝ × ℂ → N}, IsTubes T →
      ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (fun t : ℝ => T i (2 * π * t, 0)) ∧
      Periodic (fun t : ℝ => T i (2 * π * t, 0)) 1 ∧
      ∀ s t, T i (2 * π * s, 0) = T i (2 * π * t, 0) → ∃ k : ℤ, t = s + k := by
    refine fun {T} hT => ⟨(hT.contMDiff i).comp ((contDiff_const.mul contDiff_id).contMDiff.prodMk
      contMDiff_const), fun t => by simp only [mul_add, mul_one, hT.periodic],
      fun s t e => ?_⟩
    obtain ⟨-, -, n, hn⟩ := hT.injective i i _ _ _ _ e
    exact ⟨-n, by push_cast; nlinarith [Real.pi_pos]⟩
  obtain ⟨hs1, hs2, hs3⟩ := hloop hS
  obtain ⟨hk1, hk2, hk3⟩ := hloop hK
  obtain ⟨u, d, hu, hus, hd, hup⟩ := Canon.exists_reparam_of_range_subset hs1 hk1 hs2 hk2
    (curveVelocity_core_ne_zero hS i) (curveVelocity_core_ne_zero hK i) hs3 hk3
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx⟩ := hcore (2 * π * t)
      exact ⟨x / (2 * π), by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne', hx]⟩)
  have hdd : d = 1 ∨ d = -1 := hd.imp And.left And.left
  refine ⟨d, fun s => 2 * π * u (d * s / (2 * π)), hdd,
    contDiff_const.mul (hus.comp ((contDiff_const.mul contDiff_id).div_const _)), fun s => ?_,
    fun s => ?_, fun s => ?_⟩
  · have h : HasDerivAt (fun s => 2 * π * u (d * s / (2 * π)))
        (2 * π * (deriv u (d * s / (2 * π)) * (d * 1 / (2 * π)))) s :=
      (((hus.differentiable (by simp) _).hasDerivAt).comp s
        (((hasDerivAt_id s).const_mul d).div_const (2 * π))).const_mul (2 * π)
    rw [h.deriv, show 2 * π * (deriv u (d * s / (2 * π)) * (d * 1 / (2 * π))) =
      deriv u (d * s / (2 * π)) * d by field_simp]
    rcases hd with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · simpa using hp _
    · simpa using hp ((-1) * s / (2 * π))
  · have e : u (d * (s + 2 * π) / (2 * π)) = u (d * s / (2 * π)) + 1 := by
      rw [show d * (s + 2 * π) / (2 * π) = d * s / (2 * π) + d by field_simp]
      rcases hdd with rfl | rfl
      · exact hup _
      · have := hup (-1 * s / (2 * π) + -1)
        rw [add_assoc, show ((-1 : ℝ) + 1) = 0 by norm_num, add_zero] at this
        linarith
    show 2 * π * u (d * (s + 2 * π) / (2 * π)) = _
    rw [e]
    ring
  · have := hu (d * s / (2 * π))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at this
    exact this.symm

/-- Models with a positive area and a first column off the imaginary axis have the germs of the
reference tubes. -/
theorem isGermJoined_normalModel_self (hK : IsTubes K) {θ : Fin m → ℝ → ℝ}
    {a₁ b₁ : Fin m → ℝ → ℂ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hθpos : ∀ i s, 0 < deriv (θ i) s) (hθp : ∀ i s, θ i (s + 2 * π) = θ i s + 2 * π)
    (has : ∀ i, ContDiff ℝ ∞ (a₁ i)) (hbs : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hap : ∀ i, Periodic (a₁ i) (2 * π)) (hbp : ∀ i, Periodic (b₁ i) (2 * π))
    (hre : ∀ i s, (a₁ i s).re ≠ 0) (hd₁ : ∀ i s, 0 < normalDet (a₁ i s) (b₁ i s)) :
    IsGermJoined τ₀ (fun i => K i ∘ normalModel (θ i) (a₁ i) (b₁ i)) K := by
  set e : Fin m → ℝ := fun i => if 0 < (a₁ i 0).re then 1 else -1
  have he : ∀ i s, 0 < e i * (a₁ i s).re := fun i s => by
    have hpos := mul_pos_of_ne_zero (f := fun s => (a₁ i s).re)
      (Complex.continuous_re.comp (has i).continuous) (hre i) 0 s
    by_cases h0 : 0 < (a₁ i 0).re
    · simp only [e, if_pos h0, one_mul]
      exact (mul_pos_iff_of_pos_left h0).1 hpos
    · have := neg_of_mul_pos_right hpos (not_lt.1 h0)
      simp only [e, if_neg h0]
      linarith
  have hee : ∀ i, e i * e i = 1 := fun i => by simp only [e]; split_ifs <;> norm_num
  set β : Fin m → ℝ → ℝ := fun i s => normalDet (a₁ i s) (b₁ i s) / (a₁ i s).re
  have hβ : ∀ i s, 0 < e i * β i s := fun i s => by
    rw [show e i * β i s = normalDet (a₁ i s) (b₁ i s) * (e i * e i) / (e i * (a₁ i s).re) by
      simp only [β]
      rw [mul_comm (normalDet _ _) (e i * e i), mul_assoc (e i), mul_div_mul_left _ _ (by
        intro h; simpa [h] using hee i), mul_div_assoc], hee, mul_one]
    exact div_pos (hd₁ i s) (he i s)
  have hj3 : IsGermJoined τ₀ (fun i => K i ∘ normalModel (θ i) (a₁ i) (b₁ i))
      fun i => K i ∘ normalModel id (fun _ => (e i : ℂ)) (fun _ => e i • I) := by
    set a : ℝ → Fin m → ℝ → ℂ := fun v i s => (1 - v) • a₁ i s + v • (e i : ℂ)
    set b : ℝ → Fin m → ℝ → ℂ := fun v i s =>
      ((1 - v) * ((b₁ i s).re / (a₁ i s).re)) • a v i s + ((1 - v) * β i s + v * e i) • I
    have hne : ∀ i s, (a₁ i s).re ≠ 0 := hre
    have hq : ∀ i, ContDiff ℝ ∞ fun s => (b₁ i s).re / (a₁ i s).re := fun i =>
      (Complex.reCLM.contDiff.comp (hbs i)).div (Complex.reCLM.contDiff.comp (has i)) (hne i)
    have hβs : ∀ i, ContDiff ℝ ∞ (β i) := fun i => by
      refine ContDiff.div ?_ (Complex.reCLM.contDiff.comp (has i)) (hne i)
      exact ((Complex.reCLM.contDiff.comp (has i)).mul (Complex.imCLM.contDiff.comp (hbs i))).sub
        ((Complex.imCLM.contDiff.comp (has i)).mul (Complex.reCLM.contDiff.comp (hbs i)))
    have hqs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 i q.2 := fun i =>
      ((contDiff_const.sub contDiff_fst).smul ((has i).comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const)
    have h := isGermJoined_normalModel hK (τ₀ := τ₀)
      (θ := fun v i s => (1 - v) * θ i s + v * s)
      (θ' := fun v i s => (1 - v) * deriv (θ i) s + v * 1) (a := a) (b := b)
      (fun i => ((contDiff_const.sub contDiff_fst).mul ((hθ i).comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd)) hqs
      (fun i => ((((contDiff_const.sub contDiff_fst).mul ((hq i).comp contDiff_snd))).smul
        (hqs i)).add ((((contDiff_const.sub contDiff_fst).mul ((hβs i).comp contDiff_snd)).add
          (contDiff_fst.mul contDiff_const)).smul contDiff_const))
      (fun v i s => by simp only [hθp i s]; ring) (fun v i s => by simp only [a, hap i s])
      (fun v i s => by simp only [b, a, β, hap i s, hbp i s])
      (fun v i s => (((hθ i).differentiable (by simp) s).hasDerivAt.const_mul _).add
        ((hasDerivAt_id s).const_mul v))
      (fun v hv i s => ?_) fun v hv i s => ?_
    · convert h using 2 with i i
      · funext p
        simp only [Function.comp_apply, normalModel, a, b, β]
        congr 1
        refine Prod.ext (by simp) ?_
        have := hne i p.1
        refine Complex.ext ?_ ?_
        · simp [normalDet]
          field_simp
          simp
        · simp [normalDet]
          field_simp
          ring
      · funext p
        simp [normalModel, a, b]
    · rcases hv.1.eq_or_lt with rfl | hv0
      · simpa using hθpos i s
      · have := mul_nonneg (sub_nonneg.2 hv.2) (hθpos i s).le
        linarith
    · have h1 : (a v i s).re = (1 - v) * (a₁ i s).re + v * e i := by simp [a]
      have key : normalDet (a v i s) (b v i s) =
          (a v i s).re * ((1 - v) * β i s + v * e i) := by
        simp only [normalDet, b, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          Complex.I_re, Complex.I_im, smul_eq_mul]
        ring
      rw [key, h1]
      have hp : ∀ {x : ℝ}, 0 < e i * x → (1 - v) * x + v * e i ≠ 0 := fun {x} hx h0 => by
        have h2 : (1 - v) * (e i * x) + v = 0 := by
          linear_combination e i * h0 - v * hee i
        rcases hv.1.eq_or_lt with rfl | hv0
        · simp at h2
          exact hx.ne' (by rcases h2 with h2 | h2 <;> simp [h2])
        · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) hx.le]
      exact mul_ne_zero (hp (he i s)) (hp (hβ i s))
  have hj4 : IsGermJoined τ₀ (fun i => K i ∘ normalModel id (fun _ => (e i : ℂ)) (fun _ => e i • I))
      K := by
    set κ : Fin m → ℝ := fun i => if 0 < (a₁ i 0).re then 0 else 1
    set c : ℝ → Fin m → ℂ := fun v i => Complex.exp ((v * κ i * π : ℝ) * I) * e i
    have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i := fun i =>
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).mul contDiff_const)).mul contDiff_const).cexp.mul
          contDiff_const
    have h := isGermJoined_normalModel hK (τ₀ := τ₀) (θ := fun _ _ => id)
      (θ' := fun _ _ _ => 1) (a := fun v i _ => c v i) (b := fun v i _ => I * c v i)
      (fun _ => contDiff_snd) hc (fun i => contDiff_const.mul (hc i)) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ s => hasDerivAt_id s)
      (fun _ _ _ _ => one_pos) fun v _ i _ => by
        have hne : c v i ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by
          simp only [ne_eq, Complex.ofReal_eq_zero]
          intro h; simpa [h] using hee i)
        have : normalDet (c v i) (I * c v i) = Complex.normSq (c v i) := by
          simp [normalDet, Complex.normSq_apply]
        rw [this]
        exact (Complex.normSq_pos.2 hne).ne'
    convert h using 2 with i i
    · simp [c, Complex.real_smul, mul_comm]
    · have h1 : c 1 i = 1 := by
        simp only [c, κ, e]
        split_ifs <;> simp
      simp [h1, normalModel_id]
  exact hj3.trans hj4

/-- **Tubes which leave the surface.**  Tubes on the cores of reference tubes which have a normal
direction off the plane of the imaginary coordinate have their germs after a change of
parameters. -/
theorem exists_reparam_isGermJoined (hK : IsTubes K) {S : Fin m → ℝ × ℂ → N} (hS : IsTubes S)
    (hcore : ∀ i s, ∃ t, S i (s, 0) = K i (t, 0))
    (hξ : ∀ i, ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ s t c y : ℝ, S i (s, 0) = K i (t, 0) →
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (s, 0) ((0 : ℝ), ξ) :
          EuclideanSpace ℝ (Fin 3)) ≠
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K i) (t, 0) (c, y • I)) :
    ∃ (ε : Fin m → ℝ) (σ : Fin m → ℂ ≃L[ℝ] ℂ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i, ⇑(σ i) = id ∨ ⇑(σ i) = starRingEnd ℂ) ∧
      IsTubes (fun i (p : ℝ × ℂ) => S i (ε i * p.1, σ i p.2)) ∧
      IsGermJoined τ₀ (fun i (p : ℝ × ℂ) => S i (ε i * p.1, σ i p.2)) K := by
  classical
  choose d θ hd hθ hθpos hθp hθK using fun i => exists_core_reparam hK hS i (hcore i)
  have hS₀ : IsTubes fun i (p : ℝ × ℂ) => S i (d i * p.1, p.2) :=
    isTubes_reparam hS hd fun _ => .refl ℝ ℂ
  -- the tubes read in the reference tubes
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 ∧ ∀ i, ∃ H : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ H ∧
      (∀ p, K i (H p) = S i (d i * p.1, squeezeMix 0 r p.2)) ∧ (∀ s, H (s, 0) = (θ i s, 0)) ∧
      ∀ t w, H (t + 2 * π, w) = H (t, w) + (2 * π, 0) :=
    (eventually_mem_nhdsWithin).and (eventually_all.2 fun i =>
      exists_tubeLift_near hK i (hS₀.contMDiff i) (hS₀.periodic i) (hθ i).continuous (hθp i)
        (hθK i))
  obtain ⟨r, hr0, hH⟩ := hr.exists
  choose H hHs hHK hH0 hHp using hH
  set A : Fin m → ℝ → ℂ → ℂ := fun i s z => (fderiv ℝ (H i) (s, 0) (0, z)).2
  have hAlin : ∀ i s z, A i s z = z.re • A i s 1 + z.im • A i s I := fun i s z => by
    have hz : ((0 : ℝ), z) = z.re • ((0 : ℝ), (1 : ℂ)) + z.im • ((0 : ℝ), I) := by
      refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
    show (fderiv ℝ (H i) (s, 0) (0, z)).2 = _
    rw [hz, map_add, map_smul, map_smul]
    rfl
  have hAc : ∀ i z, ContDiff ℝ ∞ fun s => A i s z := fun i z =>
    (((((hHs i).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const)).snd
  have hAp : ∀ i z, Periodic (fun s => A i s z) (2 * π) := fun i z s => by
    show (fderiv ℝ (H i) (s + 2 * π, 0) (0, z)).2 = (fderiv ℝ (H i) (s, 0) (0, z)).2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := H i) (x := ((s, 0) : ℝ × ℂ))
      ((2 * π, 0) : ℝ × ℂ)
    rw [show (fun x : ℝ × ℂ => H i (x + (2 * π, 0))) = fun x => H i x + (2 * π, 0) from
      funext fun x => by rw [← hHp]; simp [Prod.add_def], fderiv_add_const] at h1
    rw [show ((s + 2 * π, 0) : ℝ × ℂ) = (s, 0) + (2 * π, 0) by simp, ← h1]
  -- chain rule on the core
  set Sr : Fin m → ℝ × ℂ → N := fun i p => S i (d i * p.1, squeezeMix 0 r p.2)
  have hHS : ∀ i, K i ∘ H i = Sr i := fun i => funext (hHK i)
  have hder : ∀ i s (z : ℂ),
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K i) (θ i s, 0)
          (fderiv ℝ (H i) (s, 0) (0, z)) : EuclideanSpace ℝ (Fin 3)) =
        r • (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (d i * s, 0) ((0 : ℝ), z) :
          EuclideanSpace ℝ (Fin 3)) := fun i s z => by
    set L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      ((d i) • ContinuousLinearMap.id ℝ ℝ).prodMap (r • ContinuousLinearMap.id ℝ ℂ)
    have hev : Sr i =ᶠ[𝓝 ((s, 0) : ℝ × ℂ)] S i ∘ L := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        (show ‖((s, 0) : ℝ × ℂ).2‖ < (1 : ℝ) by simp)] with p hp
      have := shrink_apply_of_norm_le r (fun _ : Fin 1 => fun q : ℝ × ℂ => S i (d i * q.1, q.2))
        0 p.1 hp.le
      show S i (d i * p.1, squeezeMix 0 r p.2) = S i (L p)
      rw [show L p = (d i * p.1, r • p.2) from rfl]
      exact this
    have hl : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K i ∘ H i) (s, 0) _ :=
      ((hK.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, 0)
        ((contMDiff_prod_of_contDiff (hHs i)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hr' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i ∘ L) (s, 0) _ :=
      ((hS.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, 0)
        ((contMDiff_prod_of_contDiff L.contDiff).mdifferentiableAt (by simp)).hasMFDerivAt
    have e := DFunLike.congr_fun (hl.mfderiv.symm.trans ((hHS i ▸ hev.mfderiv_eq :
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K i ∘ H i) (s, 0) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i ∘ L) (s, 0)).trans hr'.mfderiv))
      ((0 : ℝ), z)
    simp only [mfderiv_prod_eq_fderiv, L.fderiv] at e
    rw [hH0] at e
    refine e.trans ?_
    show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (L (s, 0)) (L ((0 : ℝ), z)) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [show L (s, 0) = (d i * s, 0) by simp [L],
      show L ((0 : ℝ), z) = r • ((0 : ℝ), z) by simp [L]]
    exact ContinuousLinearMap.map_smul _ _ _
  set δ : Fin m → ℝ → ℝ := fun i s => normalDet (A i s 1) (A i s I)
  have hSrt : IsTubes Sr := isTubes_squeezeMix hS₀.contMDiff hS₀.periodic (S := univ)
    (fun i s w _ => hS₀.mfderiv_bijective i (s, w))
    (fun i l s t w _ w' _ => hS₀.injective i l s t w w') le_rfl hr0.le (by simpa using hr0)
    fun _ => mem_univ _
  have hδ0 : ∀ i s, δ i s ≠ 0 := fun i s h => by
    have hb := bijective_fderiv_coord hK (hSrt.mfderiv_bijective i (s, 0)) (hHs i).contDiffAt
      (.of_forall (hHK i))
    obtain ⟨u, hu⟩ := hb.2 ((0 : ℝ), (1 : ℂ))
    obtain ⟨v, hv⟩ := hb.2 ((0 : ℝ), I)
    have hcore1 : (fderiv ℝ (H i) (s, 0) (1, 0)).2 = 0 := by
      have hl : HasDerivAt (fun t => (H i (t, 0)).2) (fderiv ℝ (H i) (s, 0) (1, 0)).2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
          (((hHs i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ))))
      exact hl.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall fun t => congrArg Prod.snd (hH0 i t)))
    have hsec : ∀ x : ℝ × ℂ, (fderiv ℝ (H i) (s, 0) x).2 =
        x.2.re • A i s 1 + x.2.im • A i s I := fun x => by
      rw [show x = x.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), x.2) by simp, map_add, map_smul,
        Prod.snd_add, Prod.smul_snd, hcore1, smul_zero, zero_add, ← hAlin]
      simp
      rfl
    have e1 : u.2.re • A i s 1 + u.2.im • A i s I = 1 := by rw [← hsec, hu]
    have e2 : v.2.re • A i s 1 + v.2.im • A i s I = I := by rw [← hsec, hv]
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul] at e1 e2
    have key : normalDet (A i s 1) (A i s I) * (u.2.re * v.2.im - u.2.im * v.2.re) = 1 := by
      have ha := e1.1; have hb' := e1.2; have hc := e2.1; have hd' := e2.2
      unfold normalDet
      linear_combination (v.2.re * (A i s 1).im + v.2.im * (A i s I).im) * ha -
        (v.2.re * (A i s 1).re + v.2.im * (A i s I).re) * hb' + hd'
    rw [show normalDet (A i s 1) (A i s I) = 0 from h, zero_mul] at key
    exact zero_ne_one key
  have hδc : ∀ i, Continuous (δ i) := fun i => by
    have h1 := (hAc i 1).continuous
    have h2 := (hAc i I).continuous
    simp only [δ, normalDet]
    fun_prop
  -- the side of the discs
  set σ : Fin m → ℂ ≃L[ℝ] ℂ := fun i =>
    if 0 < δ i 0 then .refl ℝ ℂ else Complex.conjCLE
  have hσ : ∀ i, ⇑(σ i) = id ∨ ⇑(σ i) = starRingEnd ℂ := fun i => by
    simp only [σ]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  have hσσ : ∀ i z, σ i (σ i z) = z := fun i z => by
    rcases hσ i with h | h <;> simp [h]
  have hσdet : ∀ i s, 0 < normalDet (A i s (σ i 1)) (A i s (σ i I)) := fun i s => by
    have hpos := mul_pos_of_ne_zero (hδc i) (hδ0 i) 0 s
    by_cases h0 : 0 < δ i 0
    · simp only [σ, if_pos h0, ContinuousLinearEquiv.refl_apply]
      exact (mul_pos_iff_of_pos_left h0).1 hpos
    · have hneg : δ i s < 0 := neg_of_mul_pos_right hpos (not_lt.1 h0)
      have hI : A i s (-I) = -A i s I := by
        rw [hAlin i s (-I)]
        simp
      simp only [σ, if_neg h0, Complex.conjCLE_apply, map_one, Complex.conj_I, hI]
      simp only [δ, normalDet] at hneg
      simp only [normalDet, Complex.neg_im, Complex.neg_re]
      linarith
  set a₀ : Fin m → ℝ → ℂ := fun i s => A i s (σ i 1)
  set b₀ : Fin m → ℝ → ℂ := fun i s => A i s (σ i I)
  have hlin₁ : ∀ i s z, A i s (σ i z) = z.re • a₀ i s + z.im • b₀ i s := fun i s z => by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
    have hadd : ∀ x y, A i s (x + y) = A i s x + A i s y := fun x y => by
      show (fderiv ℝ (H i) (s, 0) (0, x + y)).2 = _
      rw [show ((0 : ℝ), x + y) = (0, x) + (0, y) by simp, map_add]
      rfl
    have hmul : ∀ (c : ℝ) x, A i s (c • x) = c • A i s x := fun c x => by
      show (fderiv ℝ (H i) (s, 0) (0, c • x)).2 = _
      rw [show ((0 : ℝ), c • x) = c • ((0 : ℝ), x) by simp, map_smul]
      rfl
    conv_lhs => rw [hz, map_add, map_smul, map_smul, hadd, hmul, hmul]
  choose ξ hξ0 hξK using hξ
  -- the direction off the plane
  have hξre : ∀ i s, (A i s (ξ i)).re ≠ 0 := fun i s h => by
    refine hξK i (d i * s) (θ i s) ((fderiv ℝ (H i) (s, 0) (0, ξ i)).1 / r)
      ((A i s (ξ i)).im / r) (hθK i s) ?_
    have hz : (((fderiv ℝ (H i) (s, 0) (0, ξ i)).1 / r, ((A i s (ξ i)).im / r) • I) : ℝ × ℂ) =
        r⁻¹ • fderiv ℝ (H i) (s, 0) (0, ξ i) := by
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [A, div_eq_inv_mul] at h ⊢
      exact Or.inr h
    rw [hz]
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K i) (θ i s, 0)
    refine Eq.trans ?_ (D.map_smul r⁻¹ _).symm
    refine Eq.trans ?_
      (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => r⁻¹ • x) (hder i s (ξ i))).symm
    exact (inv_smul_smul₀ (β := EuclideanSpace ℝ (Fin 3))
      (ne_of_gt (show (0 : ℝ) < r from hr0)) _).symm
  set ξ₁ : Fin m → ℂ := fun i => σ i (ξ i)
  have hξ₁ : ∀ i, ξ₁ i ≠ 0 := fun i h => hξ0 i ((σ i).injective (h.trans (map_zero _).symm))
  set a₁ : Fin m → ℝ → ℂ := fun i s => A i s (ξ i)
  set b₁ : Fin m → ℝ → ℂ := fun i s => A i s (σ i (I * ξ₁ i))
  have hscale : ∀ i s (c : ℂ), normalDet (A i s (σ i c)) (A i s (σ i (I * c))) =
      Complex.normSq c * normalDet (a₀ i s) (b₀ i s) := fun i s c => by
    rw [hlin₁ i s c, hlin₁ i s (I * c), Complex.normSq_apply]
    simp only [normalDet, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.I_mul_re, Complex.I_mul_im, smul_eq_mul]
    ring
  have hd₁ : ∀ i s, 0 < normalDet (a₁ i s) (b₁ i s) := fun i s => by
    have := hscale i s (ξ₁ i)
    rw [hσσ] at this
    rw [this]
    exact mul_pos (Complex.normSq_pos.2 (hξ₁ i)) (hσdet i s)
  -- the stages
  set H₁ : Fin m → ℝ × ℂ → ℝ × ℂ := fun i p => H i (p.1, σ i p.2)
  set L : Fin m → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun i =>
    (ContinuousLinearMap.id ℝ ℝ).prodMap (σ i).toContinuousLinearMap
  have hH₁s : ∀ i, ContDiff ℝ ∞ (H₁ i) := fun i => (hHs i).comp (L i).contDiff
  have hH₁A : ∀ i s z, (fderiv ℝ (H₁ i) (s, 0) (0, z)).2 = A i s (σ i z) := fun i s z => by
    have h := HasFDerivAt.comp ((s, 0) : ℝ × ℂ) (g := H i) (f := L i)
      (g' := fderiv ℝ (H i) (s, 0))
      (by simpa [L] using ((hHs i).differentiable (by simp) (s, (0 : ℂ))).hasFDerivAt)
      (L i).hasFDerivAt
    show (fderiv ℝ (H i ∘ L i) (s, 0) (0, z)).2 = _
    rw [h.fderiv]
    simp [L, A]
  have hθd : ∀ i s, HasDerivAt (θ i) (deriv (θ i) s) s := fun i s =>
    ((hθ i).differentiable (by simp) s).hasDerivAt
  have hj1 : IsGermJoined τ₀ (fun i => K i ∘ H₁ i)
      fun i => K i ∘ normalModel (θ i) (a₀ i) (b₀ i) := by
    have hn : ∀ i, ContDiff ℝ ∞ (normalModel (θ i) (a₀ i) (b₀ i)) := fun i =>
      ((hθ i).comp contDiff_fst).prodMk
        (((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hAc i _).comp contDiff_fst)).add
          ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((hAc i _).comp contDiff_fst)))
    have h := isGermJoined_coord hK (τ₀ := τ₀) (θ := fun _ i => θ i) (θ' := fun _ i => deriv (θ i))
      (Ψ := fun v i p => (1 - v) • H₁ i p + v • normalModel (θ i) (a₀ i) (b₀ i) p)
      (fun i => ((contDiff_const.sub contDiff_fst).smul ((hH₁s i).comp contDiff_snd)).add
        (contDiff_fst.smul ((hn i).comp contDiff_snd)))
      (fun v i t w => by
        simp only [H₁, normalModel, hHp, hθp i t, hAp i (σ i 1) t, hAp i (σ i I) t, a₀, b₀]
        refine Prod.ext (by simp; ring) (by simp))
      (fun v i s => by
        simp only [H₁, normalModel, map_zero, hH0]
        refine Prod.ext (by simp; ring) (by simp))
      (fun _ i s => hθd i s) (fun _ _ i s => hθpos i s) fun v hv i s => by
        have hD : ∀ z, (fderiv ℝ (fun p => (1 - v) • H₁ i p +
            v • normalModel (θ i) (a₀ i) (b₀ i) p) (s, 0) (0, z)).2 = A i s (σ i z) := fun z => by
          have hd : HasFDerivAt (fun p => (1 - v) • H₁ i p +
              v • normalModel (θ i) (a₀ i) (b₀ i) p) _ ((s, 0) : ℝ × ℂ) :=
            (((hH₁s i).differentiable (by simp) _).hasFDerivAt.const_smul (1 - v)).add
              (((hn i).differentiable (by simp) _).hasFDerivAt.const_smul v)
          rw [hd.fderiv]
          simp only [add_apply, smul_apply, Prod.snd_add, Prod.smul_snd, hH₁A]
          rw [fderiv_normalModel (hθ i) (hAc i _) (hAc i _), ← hlin₁ i s z, ← add_smul,
            sub_add_cancel, one_smul]
        rw [hD, hD]
        exact (hσdet i s).ne'
    simpa using h
  have hj2 : IsGermJoined τ₀ (fun i => K i ∘ normalModel (θ i) (a₀ i) (b₀ i))
      fun i => K i ∘ normalModel (θ i) (a₁ i) (b₁ i) := by
    set c : ℝ → Fin m → ℂ := fun v i => Complex.exp (v • Complex.log (ξ₁ i))
    have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i := fun i =>
      (contDiff_fst.smul contDiff_const).cexp
    have h := isGermJoined_normalModel hK (τ₀ := τ₀) (θ := fun _ i => θ i)
      (θ' := fun _ i => deriv (θ i))
      (a := fun v i s => (c v i).re • a₀ i s + (c v i).im • b₀ i s)
      (b := fun v i s => (I * c v i).re • a₀ i s + (I * c v i).im • b₀ i s)
      (fun i => (hθ i).comp contDiff_snd)
      (fun i => ((Complex.reCLM.contDiff.comp (hc i)).smul ((hAc i _).comp contDiff_snd)).add
        ((Complex.imCLM.contDiff.comp (hc i)).smul ((hAc i _).comp contDiff_snd)))
      (fun i => ((Complex.reCLM.contDiff.comp (contDiff_const.mul (hc i))).smul
        ((hAc i _).comp contDiff_snd)).add
          ((Complex.imCLM.contDiff.comp (contDiff_const.mul (hc i))).smul
            ((hAc i _).comp contDiff_snd)))
      (fun _ i s => hθp i s) (fun v i s => by simp only [a₀, b₀, hAp i _ s])
      (fun v i s => by simp only [a₀, b₀, hAp i _ s]) (fun _ i s => hθd i s)
      (fun _ _ i s => hθpos i s) fun v _ i s => by
        rw [← hlin₁, ← hlin₁, hscale]
        exact (mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) (hσdet i s)).ne'
    convert h using 2 with i i
    · simp [c]
    · have h1 : c 1 i = ξ₁ i := by simp [c, Complex.exp_log (hξ₁ i)]
      simp only [h1, ← hlin₁, a₁, b₁, ξ₁, hσσ]
  have hj3 : IsGermJoined τ₀ (fun i => K i ∘ normalModel (θ i) (a₁ i) (b₁ i)) K :=
    isGermJoined_normalModel_self hK hθ hθpos hθp (fun i => hAc i _) (fun i => hAc i _)
      (fun i => hAp i _) (fun i => hAp i _) hξre hd₁
  have hT : IsTubes fun i (p : ℝ × ℂ) => S i (d i * p.1, σ i p.2) := isTubes_reparam hS hd σ
  refine ⟨d, σ, hd, hσ, hT, ((isGermJoined_shrink hT hr0).trans ?_).trans
    (hj2.trans hj3)⟩
  convert hj1 using 1
  funext i p
  show S i (d i * p.1, σ i (squeezeMix 0 r p.2)) = K i (H i (p.1, σ i p.2))
  rw [hHK]
  congr 2
  rcases hσ i with h | h <;> simp [h, squeezeMix, Complex.conj_ofReal]

end HandleCalculus
