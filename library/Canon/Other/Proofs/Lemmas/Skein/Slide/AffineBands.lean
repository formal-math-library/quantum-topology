import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Other.Proofs.Knot.Framed.Sphere

/-!
# Straight bands of a framed link in space

Narrow strips straight along the framings are embedded bands of a framed link in space. Their
longitudes are parallel copies that are shifts along the framings, with the framing numbers of
their components.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.SpatialFramedLink

open Skein.FrameParity Skein.WritheForm

variable (F : SpatialFramedLink)

/-- The strip straight along the framing of a component. -/
def straightBand (i : Fin F.numComponents) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  F.pushOff i q.2 q.1

lemma contDiff_straightBand (i : Fin F.numComponents) : ContDiff ℝ ∞ (F.straightBand i) :=
  ((F.smooth i).comp contDiff_fst).add
    (contDiff_snd.smul ((F.isFraming i).smooth.comp contDiff_fst))

/-- The derivative across a straight band is the framing. -/
lemma mfderiv_straightBand_snd (i : Fin F.numComponents) (t s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F.straightBand i) (t, s) ((0, 1) : ℝ × ℝ) = F.framing i t := by
  rw [mfderiv_eq_fderiv]
  have h := ((F.contDiff_straightBand i).differentiable
      (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt
    s (HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id s))
  refine (h.unique ?_)
  exact (((hasDerivAt_id s).smul_const (F.framing i t)).const_add (F.curve i t)).congr_deriv
    (one_smul _ _)

/-- Narrow straight strips are disjoint embedded bands. -/
theorem exists_isSmoothBand_straightBand :
    ∃ δ > 0, (∀ i, IsSmoothBand (𝓡 3) (F.straightBand i) δ) ∧
      ∀ i i' t t' s s', |s| ≤ δ → |s'| ≤ δ →
        F.straightBand i (t, s) = F.straightBand i' (t', s') → i = i' := by
  let G : Fin F.numComponents → (ℝ × ℝ) × (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun i z => F.straightBand i (z.1.2, z.2 0)
  have hper : ∀ i t s, F.straightBand i (t + 1, s) = F.straightBand i (t, s) := fun i t s => by
    simp [straightBand, pushOff, F.periodic i t, (F.isFraming i).periodic t]
  have hG : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    (F.contDiff_straightBand i).comp
      (contDiff_fst.snd.prodMk ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd))
  let c : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hd : ∀ i u t w, differential 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) (𝓡 3)
      (fun q => G i ((u, q.1), q.2)) (t, w) =
        (fderiv ℝ (F.straightBand i) (t, w 0)).comp c := fun i u t w =>
    mfderiv_eq_fderiv.trans
      ((((F.contDiff_straightBand i).differentiable (by simp) (c (t, w))).hasFDerivAt.comp (t, w)
        c.hasFDerivAt).fderiv)
  have hmid : ∀ i i' t t', F.straightBand i (t, 0) = F.straightBand i' (t', 0) →
      i = i' ∧ ∃ k : ℤ, t' = t + k := fun i i' t t' h =>
    F.eq_imp i i' t t' (by simpa [straightBand, pushOff] using h)
  have himm : ∀ i t, Injective (fderiv ℝ (F.straightBand i) (t, 0)) := fun i t => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨a, b⟩ := v
    have h₁ : fderiv ℝ (F.straightBand i) (t, 0) (1, 0) = deriv (F.curve i) t :=
      (((F.contDiff_straightBand i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (0 : ℝ)))).unique
        (((F.smooth i).differentiable (by simp) t).hasDerivAt.congr_of_eventuallyEq
          (.of_forall fun s => by simp [straightBand, pushOff, Function.comp]))
    have h₂ : fderiv ℝ (F.straightBand i) (t, 0) (0, 1) = F.framing i t := by
      rw [← F.mfderiv_straightBand_snd i t 0, mfderiv_eq_fderiv]
      rfl
    rw [show ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, h₁, h₂] at hv
    have hb : b = 0 := by
      by_contra hb
      refine (F.isFraming i).ne_smul_deriv t (-(a / b)) ?_
      have : F.framing i t = b⁻¹ • (b • F.framing i t) := by simp [hb]
      rw [this, eq_neg_of_add_eq_zero_right hv, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    subst hb
    simp only [zero_smul, add_zero] at hv
    simp [(smul_eq_zero.1 hv).resolve_right (F.deriv_ne_zero i t)]
  obtain ⟨δ, hδ, hδp⟩ := Skein.exists_radius (G := G) (fun i => (hG i).contMDiff)
    (fun i p w => by
      show F.straightBand i ((p + (0, 1) : ℝ × ℝ).2, w 0) = _
      rw [Prod.snd_add, hper])
    (fun u _ i j s t h => hmid i j s t h) fun u _ i t => by
      rw [hd]
      exact ((himm i t).comp fun v w h =>
        Prod.ext (congrArg Prod.fst h :) (funext fun j => by
          rw [Subsingleton.elim j 0]; exact (congrArg Prod.snd h :)))
  obtain ⟨hI, hJ⟩ := hδp 0 (left_mem_Icc.2 zero_le_one)
  have hn : ∀ s : ℝ, ‖(fun _ : Fin 1 => s)‖ = |s| := fun s =>
    (pi_norm_const s).trans (Real.norm_eq_abs s)
  refine ⟨δ, hδ, fun i => ⟨hδ, (F.contDiff_straightBand i).contMDiff, fun s t => hper i t s,
    fun t t' s s' hs hs' h => ?_, fun t s hs => ?_⟩, fun i i' t t' s s' hs hs' h =>
      (hJ i i' t t' (fun _ => s) (fun _ => s') (by rwa [hn]) (by rwa [hn]) h).1⟩
  · obtain ⟨-, hw, hk⟩ := hJ i i t t' (fun _ => s) (fun _ => s') (by rwa [hn]) (by rwa [hn]) h
    exact ⟨congrFun hw 0, hk⟩
  · have h := hI i t (fun _ => s) (by rwa [hn])
    rw [hd] at h
    intro v w hvw
    rw [mfderiv_eq_fderiv] at hvw
    have h' := @h (v.1, fun _ => v.2) (w.1, fun _ => w.2) hvw
    exact Prod.ext (congrArg Prod.fst h' :) (congrFun (congrArg Prod.snd h' :) 0)

/-- Within a straight band a shift along the framing, framed by the framing, has the framing
number of its component. -/
theorem hasPushOffLinking_pushOff {δ : ℝ} {i : Fin F.numComponents}
    (hb : IsSmoothBand (𝓡 3) (F.straightBand i) δ) {x : ℝ} (hx : |x| ≤ δ) :
    HasPushOffLinking (fun t => F.pushOff i x t) (F.framing i) (F.framingNumber i) := by
  have hxu : ∀ u : ℝ, |Real.smoothTransition u * x| ≤ δ := fun u => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans
      hx
  have hder : ∀ u t b c, fderiv ℝ (F.straightBand i) (t, Real.smoothTransition u * x) (b, c) =
      b • deriv (F.pushOff i (Real.smoothTransition u * x)) t + c • F.framing i t := by
    intro u t b c
    have h₁ : fderiv ℝ (F.straightBand i) (t, Real.smoothTransition u * x) (1, 0) =
        deriv (F.pushOff i (Real.smoothTransition u * x)) t :=
      (((F.contDiff_straightBand i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t)
          (hasDerivAt_const t (Real.smoothTransition u * x)))).deriv.symm
    rw [show ((b, c) : ℝ × ℝ) = b • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, h₁,
      ← F.mfderiv_straightBand_snd i t (Real.smoothTransition u * x), mfderiv_eq_fderiv]
    rfl
  have himm : ∀ u t, Injective (fderiv ℝ (F.straightBand i)
      (t, Real.smoothTransition u * x)) := fun u t => by
    have h := hb.immersion t _ (hxu u)
    rwa [mfderiv_eq_fderiv] at h
  have hcd : ContDiff ℝ ∞ (uncurry fun u t => F.pushOff i (Real.smoothTransition u * x) t) :=
    ((F.smooth i).comp contDiff_snd).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        ((F.isFraming i).smooth.comp contDiff_snd))
  refine (HasPushOffLinking.of_family
    (Γ := fun u t => F.pushOff i (Real.smoothTransition u * x) t)
    (W := fun _ => F.framing i) hcd ((F.isFraming i).smooth.comp contDiff_snd)
    (fun u t => hb.periodic _ t)
    (fun u s t h => (hb.injective s t _ _ (hxu u) (hxu u) h).2) (fun u t h => ?_)
    (fun u => ⟨(F.isFraming i).smooth, (F.isFraming i).periodic, fun t c h => ?_⟩) ?_) |>
    fun h => by simpa using h
  · have h0 := himm u t (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0)
      (by rw [hder, map_zero, one_smul, zero_smul, add_zero]; exact h)
    exact one_ne_zero (congrArg Prod.fst h0)
  · have h0 := himm u t (a₁ := (-c, (1 : ℝ))) (a₂ := 0)
      (by rw [hder, map_zero, one_smul, h, neg_smul, neg_add_cancel])
    exact one_ne_zero (congrArg Prod.snd h0)
  · have h0 : (fun t => F.pushOff i (Real.smoothTransition 0 * x) t) = F.curve i :=
      funext fun t => by simp [pushOff]
    rw [h0]
    exact F.hasPushOffLinking_framingNumber i

/-- Parallel copies on straight bands are shifts along the framings, framed by the framings. -/
theorem eventually_exists_parallel_copies (j : Fin F.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (P : FramedLink (𝓡 3) E3)
      (e : (Σ i, Fin (j i)) ≃ Fin (toSpatial P).numComponents),
      F.toFramedLink.IsParallelCopies j P ∧
      (∀ p, (toSpatial P).curve (e p) = parallelCurve F.curve F.framing ε p) ∧
      ∀ p, (toSpatial P).framing (e p) = F.framing p.1 := by
  classical
  obtain ⟨δ, hδ, hb, hd⟩ := F.exists_isSmoothBand_straightBand
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (j i : ℝ) * ε < δ :=
    eventually_all.2 fun i => ((continuous_const_mul (j i : ℝ)).tendsto' 0 0 (mul_zero _)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hsm
  let f := (Fintype.equivFin ((i : Fin F.numComponents) × Fin (j i))).symm
  let x : Fin (Fintype.card ((i : Fin F.numComponents) × Fin (j i))) → ℝ :=
    fun a => -(((f a).2 : ℕ) : ℝ) * ε
  have hx : ∀ a b, (f a).1 = (f b).1 → x a = x b → a = b := fun a b h₁ h₂ => by
    refine f.injective ?_
    have h₃ : ((f a).2 : ℕ) = (f b).2 := by
      exact_mod_cast neg_injective (mul_right_cancel₀ hε.ne' h₂)
    revert h₁ h₃
    generalize f a = p
    generalize f b = q
    obtain ⟨i, k⟩ := p
    obtain ⟨i', k'⟩ := q
    rintro (rfl : i = i') h₃
    obtain rfl : k = k' := Fin.ext h₃
    rfl
  have hxδ : ∀ a, |x a| < δ := fun a => by
    rw [abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_right ?_ hε.le).trans_lt (hsm (f a).1)
    exact_mod_cast (f a).2.isLt.le
  let P : FramedLink (𝓡 3) E3 :=
    ⟨_, _, isFramedLinkBand_bandLongitude hb hd (κ := fun a => (f a).1) hx hxδ⟩
  have hK : ∀ c t, F.toFramedLink.band c t = bandLongitude (𝓡 3) (F.straightBand c) 0 t :=
    fun c t => by
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq (F.mfderiv_straightBand_snd c t 0).symm)
      show F.curve c t = F.straightBand c (t, 0)
      simp [straightBand, pushOff]
  refine ⟨P, f.symm, ⟨F.straightBand, δ, hb, hd, hK, f, x, hx, hxδ, fun a t => rfl⟩,
    fun p => funext fun t => ?_, fun p => funext fun t => ?_⟩
  · show F.straightBand (f (f.symm p)).1 (t, x (f.symm p)) = _
    have hp : f (f.symm p) = p := f.apply_symm_apply p
    simp only [x]
    rw [hp]
    simp [straightBand, pushOff, parallelCurve]
  · exact (F.mfderiv_straightBand_snd _ t (x (f.symm p))).trans
      (congrArg (fun p : (i : Fin F.numComponents) × Fin (j i) => F.framing p.1 t)
        (f.apply_symm_apply p))

/-- For small distances parallels along the framings, framed by the framings, have the framing
numbers of their components. -/
theorem eventually_framingNumber_parallel (q : Fin F.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (G : SpatialFramedLink)
      (e : (Σ i, Fin (q i)) ≃ Fin G.numComponents),
      (∀ p, G.curve (e p) = parallelCurve F.curve F.framing ε p) →
      (∀ p, G.framing (e p) = F.framing p.1) →
      ∀ p, G.framingNumber (e p) = F.framingNumber p.1 := by
  obtain ⟨δ, hδ, hb, -⟩ := F.exists_isSmoothBand_straightBand
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (q i : ℝ) * ε < δ :=
    eventually_all.2 fun i => ((continuous_const_mul (q i : ℝ)).tendsto' 0 0 (mul_zero _)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hsm G e hc hf p
  refine G.framingNumber_eq_of_hasPushOffLinking _ ?_
  rw [hc, hf]
  refine F.hasPushOffLinking_pushOff (hb p.1) ?_
  rw [abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hε]
  refine (mul_le_mul_of_nonneg_right ?_ hε.le).trans (hsm p.1).le
  exact_mod_cast p.2.isLt.le

/-- Parallel copies on straight bands are shifts along the framings and have the framing numbers
of their components. -/
theorem exists_straight_copies (j : Fin F.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P : FramedLink (𝓡 3) E3, F.toFramedLink.IsParallelCopies j P ∧
      F.IsParallelLink j ε (toSpatial P).toLink ∧
      ∑ a, (toSpatial P).framingNumber a = ∑ i, (j i : ℤ) * F.framingNumber i := by
  filter_upwards [F.eventually_exists_parallel_copies j, F.eventually_framingNumber_parallel j]
    with ε ⟨P, e, hP, hc, hf⟩ hn
  refine ⟨P, hP, ⟨e, hc⟩, ?_⟩
  rw [← e.sum_comp, Fintype.sum_congr _ _ (hn _ e hc hf)]
  simp [Fintype.sum_sigma]

end Canon.SpatialFramedLink
