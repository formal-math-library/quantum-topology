import Canon.TangleGeneral.Higher.Proofs.Birth.ExtensionSmooth
import Canon.TangleGeneral.Higher.Proofs.Birth.LocalLevels

/-!
# Extending a locally smooth profile from a window

A profile which is only known, and smooth, on an open set of times and parameters with positive
third derivative extends to all of the line from a smoothly moving window inside that set: the
third derivative is cut off to one outside the window and integrated three times from a moving
time, where the first jets are those of the profile.  The extension is jointly smooth, has positive
third derivative, is the profile on the inner window and depends only on the profile on the set.

## Main definitions

* `TangleGeneral.Higher.windowThird`, `TangleGeneral.Higher.windowExtension`: the extension.
* `TangleGeneral.Higher.IsLocalProfile μ J`: the hypothesis on the profile.

## Main results

* `TangleGeneral.Higher.IsLocalProfile.isSmoothProfile_windowExtension`: joint smoothness.
* `TangleGeneral.Higher.IsLocalProfile.iteratedDeriv_windowExtension_pos`: the third derivative.
* `TangleGeneral.Higher.IsLocalProfile.windowExtension_eq`: it is the profile on the window.
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismLow.Sites (windowCutoff windowCutoff_eq_one windowCutoff_eq_zero primitiveFrom
  hasDerivAt_primitiveFrom)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ}

/-- A smooth profile is smooth along fibres. -/
theorem IsSmoothProfile.isSmoothAlongFibres {μ : ℝ × ExtSimplex l → ℝ} (h : IsSmoothProfile μ) :
    IsSmoothAlongFibres μ univ := by
  obtain ⟨G, hG, e⟩ := h
  exact (IsSmoothAlongFibres.of_contDiff_param hG continuous_subtype_val univ).congr isOpen_univ
    fun z _ ↦ (e z.1 z.2).symm

/-- A function of the parameter alone which is smooth is a smooth profile. -/
theorem isSmoothProfile_snd {u : ExtSimplex l → ℝ} (hu : ExtSimplex.IsSmooth u) :
    IsSmoothProfile fun z ↦ u z.2 := by
  obtain ⟨U, hU, e⟩ := hu
  exact ⟨fun q ↦ U q.2, hU.comp contDiff_snd, fun _ s ↦ e s⟩

/-- The derivatives in the first variable of a smooth function of a time and a parameter are
smooth in both. -/
theorem contDiff_iteratedDeriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ i, ContDiff ℝ ∞ fun q : ℝ × E ↦ iteratedDeriv i (fun X ↦ g (X, q.2)) q.1
  | 0 => by simpa using hg
  | i + 1 => by
    have h := contDiff_iteratedDeriv_slice hg i
    convert (contDiff_infty_iff_fderiv.1 h).2.clm_apply
      (contDiff_const (c := ((1 : ℝ), (0 : E)))) using 1
    funext q
    rw [iteratedDeriv_succ]
    exact (((h.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt
      (f := fun x ↦ (x, q.2)) q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

/-- The third derivative cut off to one outside the window. -/
def windowThird (μ : ℝ × ExtSimplex l → ℝ) (a' a b b' : C(ExtSimplex l, ℝ))
    (z : ℝ × ExtSimplex l) : ℝ :=
  windowCutoff a' a b b' z * iteratedDeriv 3 (fun X ↦ μ (X, z.2)) z.1 +
    (1 - windowCutoff a' a b b' z)

/-- The function with this third derivative and the jet of `μ` at the time `c`. -/
def windowExtension (μ : ℝ × ExtSimplex l → ℝ) (a' a c b b' : C(ExtSimplex l, ℝ))
    (z : ℝ × ExtSimplex l) : ℝ :=
  μ (c z.2, z.2) + primitiveFrom c (fun w ↦ deriv (fun X ↦ μ (X, w.2)) (c w.2) +
    primitiveFrom c (fun u ↦ iteratedDeriv 2 (fun X ↦ μ (X, u.2)) (c u.2) +
      primitiveFrom c (windowThird μ a' a b b') u) w) z

/-- **A profile known on an open set**: near each of its points it is a smooth function of the
time and the parameter, with positive third derivative in the time. -/
def IsLocalProfile (μ : ℝ × ExtSimplex l → ℝ) (J : Set (ℝ × ExtSimplex l)) : Prop :=
  IsOpen J ∧ ∀ z ∈ J, ∃ g : ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
    0 < iteratedDeriv 3 (fun X ↦ g (X, z.2.1)) z.1 ∧
    μ =ᶠ[𝓝 z] fun w ↦ g (w.1, w.2.1)

namespace IsLocalProfile

variable {μ : ℝ × ExtSimplex l → ℝ} {J : Set (ℝ × ExtSimplex l)} (h : IsLocalProfile μ J)
include h

/-- Near a point the derivatives are those of a smooth function. -/
theorem exists_derivative (i : ℕ) {z : ℝ × ExtSimplex l} (hz : z ∈ J) :
    ∃ g : ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      (fun w : ℝ × ExtSimplex l ↦ iteratedDeriv i (fun X ↦ μ (X, w.2)) w.1) =ᶠ[𝓝 z]
        fun w ↦ g (w.1, w.2.1) := by
  obtain ⟨g, hg, -, he⟩ := h.2 z hz
  refine ⟨_, contDiff_iteratedDeriv_slice hg i, ?_⟩
  filter_upwards [he.eventuallyEq_nhds] with w hw
  exact EventuallyEq.iteratedDeriv_eq i (((Continuous.prodMk_left w.2).tendsto w.1).eventually hw)

/-- In a member it is smooth. -/
theorem hasDerivAt_iteratedDeriv (i : ℕ) {X : ℝ} {s : ExtSimplex l} (hX : (X, s) ∈ J) :
    HasDerivAt (iteratedDeriv i fun Y ↦ μ (Y, s)) (iteratedDeriv (i + 1) (fun Y ↦ μ (Y, s)) X)
      X := by
  obtain ⟨g, hg, he⟩ := h.exists_derivative i hX
  have he' : iteratedDeriv i (fun Y ↦ μ (Y, s)) =ᶠ[𝓝 X] fun Y ↦ g (Y, s.1) :=
    ((Continuous.prodMk_left s).tendsto X).eventually he
  have hd : DifferentiableAt ℝ (fun Y ↦ g (Y, s.1)) X :=
    (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) X
  rw [iteratedDeriv_succ, he'.deriv_eq]
  exact hd.hasDerivAt.congr_of_eventuallyEq he'

/-- The third derivative is positive. -/
theorem third_pos {z : ℝ × ExtSimplex l} (hz : z ∈ J) :
    0 < iteratedDeriv 3 (fun X ↦ μ (X, z.2)) z.1 := by
  obtain ⟨g, -, h₃, he⟩ := h.2 z hz
  exact h₃.trans_eq
    (EventuallyEq.iteratedDeriv_eq 3 (eventually_of_mem
      ((Continuous.prodMk_left z.2).continuousAt.preimage_mem_nhds he) fun _ e ↦ e)).symm

/-- The jets at a smooth time in the set are smooth. -/
theorem isSmooth_jet {c : ExtSimplex l → ℝ} (hc : ExtSimplex.IsSmooth c)
    (hcJ : ∀ s, (c s, s) ∈ J) (i : ℕ) :
    ExtSimplex.IsSmooth fun s ↦ iteratedDeriv i (fun X ↦ μ (X, s)) (c s) := by
  obtain ⟨C, hC, hCc⟩ := hc
  refine isSmooth_of_eventuallyEq fun s₀ ↦ ?_
  obtain ⟨g, hg, he⟩ := h.exists_derivative i (hcJ s₀)
  refine ⟨fun w ↦ g (C w, w), hg.comp (hC.prodMk contDiff_id), ?_⟩
  have hcc : Continuous c := (hC.continuous.comp continuous_subtype_val).congr hCc
  filter_upwards [((hcc.prodMk continuous_id).tendsto s₀).eventually he] with s hs
  rw [hCc]
  exact hs.symm

variable {a' a c b b' : C(ExtSimplex l, ℝ)} (ha : ∀ s, a' s < a s) (hb : ∀ s, b s < b' s)
  (ha' : ExtSimplex.IsSmooth a') (has : ExtSimplex.IsSmooth a) (hc : ExtSimplex.IsSmooth c)
  (hbs : ExtSimplex.IsSmooth b) (hb' : ExtSimplex.IsSmooth b')
  (hJ : ∀ s, ∀ X ∈ Icc (a' s) (b' s), (X, s) ∈ J)
include ha hb

/-- The cut off third derivative is positive. -/
theorem windowThird_pos (hJ : ∀ s, ∀ X ∈ Icc (a' s) (b' s), (X, s) ∈ J) (z : ℝ × ExtSimplex l) :
    0 < windowThird μ a' a b b' z := by
  by_cases hz : z.1 ∈ Ioo (a' z.2) (b' z.2)
  · have h₁ : windowCutoff a' a b b' z ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩
    have h₂ := (convex_Ioi (0 : ℝ)) (show (0 : ℝ) < _ from
      h.third_pos (hJ z.2 z.1 (Ioo_subset_Icc_self hz))) (show (0 : ℝ) < 1 from one_pos)
      h₁.1 (sub_nonneg.2 h₁.2) (add_sub_cancel _ _)
    simpa [windowThird] using h₂
  · simp [windowThird, windowCutoff_eq_zero (x := z.1) (s := z.2) ha hb hz]

include ha' has hbs hb' hJ

/-- The cut off third derivative is jointly smooth. -/
theorem isSmoothProfile_windowThird : IsSmoothProfile (windowThird μ a' a b b') := by
  have hχ := isSmoothProfile_iff.1 (isSmoothProfile_windowCutoff ha hb ha' has hbs hb')
  refine isSmoothProfile_iff.2 (contDiff_iff_contDiffAt.2 fun q ↦ ?_)
  have hpt : Continuous fun q : ℝ × (Fin (l + 1) → ℝ) ↦
      (q.1, TangleGeneral.Generation.OpenCurve.simplexPoint q.2) :=
    continuous_fst.prodMk
      (TangleGeneral.Generation.OpenCurve.continuous_simplexPoint.comp continuous_snd)
  set z : ℝ × ExtSimplex l := (q.1, TangleGeneral.Generation.OpenCurve.simplexPoint q.2)
  by_cases hz : z ∈ J
  · obtain ⟨g, hg, he⟩ := h.exists_derivative 3 hz
    refine (((hχ.contDiffAt).mul (hg.comp (contDiff_fst.prodMk
      (TangleGeneral.Generation.OpenCurve.contDiff_simplexPoint_val.comp
        contDiff_snd))).contDiffAt).add
      ((contDiffAt_const (c := (1 : ℝ))).sub hχ.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [(hpt.tendsto q).eventually he] with w hw
    simp only [windowThird, Function.comp_apply] at hw ⊢
    rw [hw]
  · have hout : z.1 ∉ Icc (a' z.2) (b' z.2) := fun h' ↦ hz (hJ z.2 z.1 h')
    have hopen : ∀ᶠ w in 𝓝 z, w.1 ∉ Icc (a' w.2) (b' w.2) := by
      have hcl : IsClosed {w : ℝ × ExtSimplex l | w.1 ∈ Icc (a' w.2) (b' w.2)} :=
        (isClosed_le (a'.continuous.comp continuous_snd) continuous_fst).inter
          (isClosed_le continuous_fst (b'.continuous.comp continuous_snd))
      exact hcl.isOpen_compl.mem_nhds hout
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hpt.tendsto q).eventually hopen] with w hw
    simp [windowThird, windowCutoff_eq_zero ha hb fun h' ↦ hw (Ioo_subset_Icc_self h')]

include hc

/-- The jointly smooth function below the last primitive. -/
theorem isSmoothProfile_windowSecond (hcJ : ∀ s, (c s, s) ∈ J) :
    IsSmoothProfile fun u ↦ iteratedDeriv 2 (fun X ↦ μ (X, u.2)) (c u.2) +
      primitiveFrom c (windowThird μ a' a b b') u :=
  (isSmoothProfile_snd (h.isSmooth_jet hc hcJ 2)).add
    ((h.isSmoothProfile_windowThird ha hb ha' has hbs hb' hJ).primitive hc)

/-- The jointly smooth function below the first primitive. -/
theorem isSmoothProfile_windowFirst (hcJ : ∀ s, (c s, s) ∈ J) :
    IsSmoothProfile fun w ↦ deriv (fun X ↦ μ (X, w.2)) (c w.2) +
      primitiveFrom c (fun u ↦ iteratedDeriv 2 (fun X ↦ μ (X, u.2)) (c u.2) +
        primitiveFrom c (windowThird μ a' a b b') u) w := by
  have h₁ : ExtSimplex.IsSmooth fun s ↦ deriv (fun X ↦ μ (X, s)) (c s) := by
    simpa [iteratedDeriv_one] using h.isSmooth_jet hc hcJ 1
  exact (isSmoothProfile_snd h₁).add
    ((h.isSmoothProfile_windowSecond ha hb ha' has hc hbs hb' hJ hcJ).primitive hc)

/-- **The extension is jointly smooth.** -/
theorem isSmoothProfile_windowExtension (hcJ : ∀ s, (c s, s) ∈ J) :
    IsSmoothProfile (windowExtension μ a' a c b b') := by
  have h₀ : ExtSimplex.IsSmooth fun s ↦ μ (c s, s) := by simpa using h.isSmooth_jet hc hcJ 0
  exact (isSmoothProfile_snd h₀).add
    ((h.isSmoothProfile_windowFirst ha hb ha' has hc hbs hb' hJ hcJ).primitive hc)

/-- **The extension has positive third derivative.** -/
theorem iteratedDeriv_windowExtension_pos (hcJ : ∀ s, (c s, s) ∈ J) (z : ℝ × ExtSimplex l) :
    0 < iteratedDeriv 3 (fun X ↦ windowExtension μ a' a c b b' (X, z.2)) z.1 := by
  have hd : ∀ {f : ℝ × ExtSimplex l → ℝ} (u : ExtSimplex l → ℝ), IsSmoothProfile f →
      deriv (fun X ↦ u z.2 + primitiveFrom c f (X, z.2)) = fun X ↦ f (X, z.2) := fun u hf ↦
    funext fun X ↦
      ((hasDerivAt_primitiveFrom c hf.isSmoothAlongFibres (X, z.2)).const_add (u z.2)).deriv
  have h₁ := hd (fun s ↦ μ (c s, s)) (h.isSmoothProfile_windowFirst ha hb ha' has hc hbs hb' hJ hcJ)
  have h₂ := hd (fun s ↦ deriv (fun X ↦ μ (X, s)) (c s))
    (h.isSmoothProfile_windowSecond ha hb ha' has hc hbs hb' hJ hcJ)
  have h₃ := hd (fun s ↦ iteratedDeriv 2 (fun X ↦ μ (X, s)) (c s))
    (h.isSmoothProfile_windowThird ha hb ha' has hbs hb' hJ)
  rw [iteratedDeriv_succ', show (fun X ↦ windowExtension μ a' a c b b' (X, z.2)) = _ from rfl]
  simp only [windowExtension] at h₁ ⊢
  rw [h₁, iteratedDeriv_succ', h₂, iteratedDeriv_succ', h₃, iteratedDeriv_zero]
  exact h.windowThird_pos ha hb hJ z

omit ha' has hc hbs hb' in
/-- **On the inner window it is the profile.** -/
theorem windowExtension_eq {s : ExtSimplex l} (hcs : c s ∈ Icc (a s) (b s)) {X : ℝ}
    (hX : X ∈ Icc (a s) (b s)) : windowExtension μ a' a c b b' (X, s) = μ (X, s) := by
  have hsub : Icc (a s) (b s) ⊆ Icc (a' s) (b' s) := Icc_subset_Icc (ha s).le (hb s).le
  have key : ∀ (i : ℕ) (f : ℝ × ExtSimplex l → ℝ),
      (∀ t ∈ Icc (a s) (b s), f (t, s) = iteratedDeriv (i + 1) (fun Y ↦ μ (Y, s)) t) →
      ∀ x ∈ Icc (a s) (b s), iteratedDeriv i (fun Y ↦ μ (Y, s)) (c s) + primitiveFrom c f (x, s) =
        iteratedDeriv i (fun Y ↦ μ (Y, s)) x := fun i f hf x hx ↦ by
    have hu : uIcc (c s) x ⊆ Icc (a s) (b s) := ordConnected_Icc.uIcc_subset hcs hx
    have hint : ∫ t in c s..x, f (t, s) = ∫ t in c s..x,
        iteratedDeriv (i + 1) (fun Y ↦ μ (Y, s)) t :=
      intervalIntegral.integral_congr fun t ht ↦ hf t (hu ht)
    change _ + ∫ t in c s..x, f (t, s) = _
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ h.hasDerivAt_iteratedDeriv i (hJ s t (hsub (hu ht))))
      (ContinuousOn.intervalIntegrable fun t ht ↦
        (h.hasDerivAt_iteratedDeriv (i + 1) (hJ s t (hsub (hu ht)))).continuousAt
          |>.continuousWithinAt)]
    ring
  have h₂ := key 2 (windowThird μ a' a b b') fun t ht ↦ by
    simp [windowThird, windowCutoff_eq_one ha hb ht]
  have h₁ := key 1 (fun u ↦ iteratedDeriv 2 (fun Y ↦ μ (Y, u.2)) (c u.2) +
    primitiveFrom c (windowThird μ a' a b b') u) h₂
  simp only [iteratedDeriv_one] at h₁
  have h₀ := key 0 (fun u ↦ deriv (fun Y ↦ μ (Y, u.2)) (c u.2) +
    primitiveFrom c (fun w ↦ iteratedDeriv 2 (fun Y ↦ μ (Y, w.2)) (c w.2) +
      primitiveFrom c (windowThird μ a' a b b') w) u) fun t ht ↦
    (h₁ t ht).trans (by rw [iteratedDeriv_one])
  simpa [windowExtension] using h₀ X hX

end IsLocalProfile

end TangleGeneral.Higher
