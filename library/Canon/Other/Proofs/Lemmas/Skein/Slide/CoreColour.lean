import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator

/-!
# Coloured cores and meridians in the shell of a solid torus

The skein threading a polynomial along the turned core is that of the curve `(1, β)` of the shell,
and the skein threading two polynomials along the core and a small meridian about it is that of
their product.

## Main results

* `Canon.SolidTorus.threadEach_coreLink`
* `Canon.SolidTorus.threadEach_coreMeridian`
-/

noncomputable section

open Module Real Set Function Canon.Skein Canon.SkeinModule
open Canon.Skein.Torus (angleForm framedPoint tangentMap_framedPoint_of_radial)
open scoped Manifold ContDiff Topology Polynomial

namespace Canon.SolidTorus

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A single parallel of the core is isotopic to the core turned alike. -/
lemma isIsotopic_coverLink_parallel_one (β : ℤ) (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (coverLink (isCoverLink_parallel β (r := fun _ : Fin 1 => r)
      (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => w) fun _ => hw)).IsIsotopic
      (coreLink β) := by
  refine isIsotopic_coverLink (fun _ p => windingCurve 1 β ((1 - p.1) * r) p.2)
    (fun _ p => windingFraming β 0 (w * Complex.exp (-(p.1 : ℂ) * Complex.log w)) p.2)
    (fun i => ?_) (fun i => ?_)
    (fun u _ => isCoverLink_parallel β (r := fun _ : Fin 1 => (1 - u) * r)
      (fun _ _ _ => Subsingleton.elim _ _)
      (w := fun _ => w * Complex.exp (-(u : ℂ) * Complex.log w))
      fun _ => mul_ne_zero hw (Complex.exp_ne_zero _))
    (fun i t => ⟨by simp, by simp⟩) fun i t => ⟨by simp, ?_⟩
  · exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).prodMk
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).mul contDiff_const)).mul
        ((contDiff_turn β).comp contDiff_snd))
  · exact contDiff_const.prodMk ((contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
      contDiff_fst).neg.mul contDiff_const).cexp)).mul ((contDiff_turn β).comp contDiff_snd))
  · simp [windingFraming, Complex.exp_neg, Complex.exp_log hw, mul_inv_cancel₀ hw]

/-- Threading a polynomial along the turned core gives its value at the curve of the shell. -/
theorem threadEach_coreLink (β : ℤ) (P : R[X]) :
    threadEach orientation A (coreLink β) (fun _ => P) =
      LensSpace.shellMap R A (Polynomial.aeval (shearedCurve A β (1, 0)) P) := by
  have hd := deriv_shellRadius_neg (h := 1 / 2) (by norm_num)
  have hiso : ((Torus.curve 1 1 β isCoprime_one_left).flatLift.map contMDiff_shell shell_injective
      isOrientationPreserving_shell.injective_mfderiv).IsIsotopic (coreLink β) := by
    refine .trans _ _ _
        (FramedLink.isIsotopic_of_support_eq (L' := coverLink (isCoverLink_parallel β
      (r := fun _ : Fin 1 => shellRadius (1 / 2)) (fun _ _ _ => Subsingleton.elim _ _)
      (w := fun _ => ((deriv shellRadius (1 / 2) : ℝ) : ℂ))
      fun _ => Complex.ofReal_ne_zero.2 hd.ne)) ?_) (isIsotopic_coverLink_parallel_one _ _
        (Complex.ofReal_ne_zero.2 hd.ne))
    rw [Skein.Torus.support_map_flatLift_curve _ _ _ shell_angleCover_radial
      (hasDerivAt_shellRadius (by norm_num)).differentiableAt, support_coverLink,
      Skein.Torus.iUnion_fin_one]
    simp
  have h := (SkeinModule.isThreading_congr hiso).1
    ((SkeinAlgebra.isThreading_flatLift (oF := Skein.Torus.orientation) (A := A) (P := P)
      (Torus.curve 1 1 β isCoprime_one_left)).map contMDiff_shell shell_injective
        isOrientationPreserving_shell)
  refine (isThreading_iff_eq_threadEach.1 h).symm.trans ?_
  rw [shearedCurve, mul_one, zero_add, Skein.Torus.threaded_of_isCoprime A _ _ isCoprime_one_left]
  rfl

lemma isCoverLink_coreMeridian {ρ η w : ℝ} (hρ : 0 < ρ) (hw : η ≠ 0 ∨ w ≠ 0) :
    IsCoverLink ![windingCurve 1 0 0, windingCurve 0 1 ρ]
      ![windingFraming 0 0 1, windingFraming 1 η (w : ℂ)] := by
  have h0 := isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
    (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => (1 : ℂ)) fun _ => one_ne_zero
  have h1 := isCoverLink_meridian (r := ρ) (η := η) (w := w) hρ hw
  have hne : ∀ s t, cover (windingCurve 1 0 0 s) ≠ cover (windingCurve 0 1 ρ t) := fun s t h => by
    have h₂ : ((0 : ℝ) : ℂ) * turn 0 s = (ρ : ℂ) * turn 1 t := congrArg Prod.snd h
    rw [Complex.ofReal_zero, zero_mul, eq_comm, mul_eq_zero] at h₂
    exact h₂.elim (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t h => ?_,
    fun i t => ?_⟩
  · fin_cases i
    exacts [h0.smooth 0, h1.smooth 0]
  · fin_cases i
    exacts [h0.smooth_framing 0, h1.smooth_framing 0]
  · fin_cases i
    exacts [h0.periodic 0 t, h1.periodic 0 t]
  · fin_cases i
    exacts [h0.periodic_framing 0 t, h1.periodic_framing 0 t]
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, (h0.injective 0 0 s t h).2⟩
    · exact absurd h (hne s t)
    · exact absurd h.symm (hne t s)
    · exact ⟨rfl, (h1.injective 0 0 s t h).2⟩
  · fin_cases i
    exacts [h0.independent 0 t, h1.independent 0 t]

/-- The core and a meridian circle of radius `ρ` about it, framed along the core. -/
abbrev coreMeridian (ρ : ℝ) (hρ : 0 < ρ) : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  coverLink (isCoverLink_coreMeridian (η := 1) (w := 0) hρ (.inl one_ne_zero))

lemma tangentMap_tube_coreLink (t : ℝ) (i : Fin (coreLink 0).numComponents) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) tube ((coreLink 0).band i t) =
      coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 (((√2)⁻¹ : ℝ) : ℂ) t) := by
  let g : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, tubeFactor w.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_tubeFactor.comp contDiff_snd)
  show tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) tube
    (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover
      ⟨windingCurve 1 0 0 t, windingFraming 0 0 1 t⟩) = _
  rw [← tangentMap_comp_at _ (contMDiff_tube.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp)),
    show tube ∘ cover = cover ∘ g from rfl, tangentMap_comp_at _
      (contMDiff_cover.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover)
    (Bundle.TotalSpace.ext (by simp [g, tubeFactor, windingCurve, tangentMap]) (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g (windingCurve 1 0 0 t) (windingFraming 0 0 1 t) = _
  rw [mfderiv_eq_fderiv]
  have hT : HasFDerivAt tubeFactor ((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : DifferentiableAt ℝ (fun z : ℂ => (√(‖z‖ ^ 2 + 2))⁻¹) 0 :=
      (((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).add contDiff_const).sqrt fun z => by positivity).inv
        (fun z => by positivity) |>.differentiable (by simp) 0
    exact (h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by simp)
  have hd : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      (windingCurve 1 0 0 t) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := tubeFactor) (windingCurve 1 0 0 t)
      (by simpa [windingCurve] using hT) hasFDerivAt_snd)
  rw [hd.fderiv]
  refine Prod.ext rfl ?_
  show (√2)⁻¹ • ((1 : ℂ) * turn 0 t) = (((√2)⁻¹ : ℝ) : ℂ) * turn 0 t
  rw [one_mul, Complex.real_smul]

lemma tangentMap_shell_lower_meridian (t : ℝ)
    (i : Fin (Torus.curve 1 0 1 isCoprime_one_right).flatLift.numComponents) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shell ∘ lower (F := Torus))
        ((Torus.curve 1 0 1 isCoprime_one_right).flatLift.band i t) =
      coverPoint (windingCurve 0 1 (shellRadius (1 / 4)) t)
        (windingFraming 1 0 ((deriv (fun h => shellRadius (h / 2)) (1 / 2) : ℝ) : ℂ) t) := by
  have hfd : DifferentiableAt ℝ (fun h : ℝ => shellRadius (h / 2)) (1 / 2) :=
    DifferentiableAt.fun_comp' (1 / 2) (by
      rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num]
      exact (hasDerivAt_shellRadius
          (by norm_num)).differentiableAt) (differentiableAt_id.div_const 2)
  have hPS : ∀ (v : ℝ × ℝ) (h : openUnitInterval),
      (shell ∘ lower (F := Torus)) (Skein.Torus.angleCover (v, h)) = cover (angleForm 1 0 v,
        ((shellRadius ((h : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((angleForm 0 1 v : ℂ) * Complex.I)) := fun v h =>
    shell_angleCover_radial v ⟨(h : ℝ) / 2, by linarith [h.2.1], by linarith [h.2.2]⟩
  have hb : (Torus.curve 1 0 1 isCoprime_one_right).flatLift.band i t =
      framedPoint 1 ((0 : ℝ × ℝ) + t • ((2 * π * (0 : ℤ), 2 * π * (1 : ℤ)) : ℝ × ℝ)) (1 / 2) := by
    have h1 : Skein.Torus.line 1 0 1 t =
        Skein.Torus.angleMap 1 ((0 : ℝ × ℝ) + t • ((2 * π * (0 : ℤ), 2 * π * (1 : ℤ)) : ℝ × ℝ)) :=
            by
      simp [Skein.Torus.line, Skein.Torus.angleMap, Circle.exp_add, mul_comm t]
    have h2 : middleHeight = Skein.Torus.toHeight (1 / 2) :=
      Subtype.ext (Skein.Torus.coe_toHeight (by norm_num)).symm
    show (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
      (⟨Skein.Torus.line 1 0 1 t, 0⟩, ⟨middleHeight, (1 : ℝ)⟩) = _
    rw [h2, h1]
    rfl
  rw [hb, tangentMap_framedPoint_of_radial contMDiff_shell_lower hPS 1 _ (by norm_num) hfd]
  congr 1
  · simp [angleForm, windingCurve, turn]
    ring_nf
  · simp [angleForm, windingFraming, turn]
    ring_nf
    simp

/-- Threading two polynomials along the core and a meridian about it gives the value of their
product in the shell. -/
theorem threadEach_coreMeridian {ρ : ℝ} (hρ : 0 < ρ) (P Q : R[X]) :
    threadEach orientation A (coreMeridian ρ hρ) ![P, Q] =
      LensSpace.shellMap R A (Polynomial.aeval (shearedCurve A 0 (1, 0)) P *
        Polynomial.aeval (shearedCurve A 0 (0, 1)) Q) := by
  set γ := Torus.curve 1 0 1 isCoprime_one_right
  have hflat : threadEach (thickeningOrientation Skein.Torus.orientation) A γ.flatLift
      (fun _ => Q) = Polynomial.aeval (shearedCurve A 0 (0, 1)) Q := by
    refine (isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift γ)).symm.trans ?_
    rw [shearedCurve, zero_mul, add_zero, Skein.Torus.threaded_of_isCoprime A _ _
        isCoprime_one_right]
  have hd : Disjoint ((coreLink 0).map contMDiff_tube tube_injective
      isOrientationPreserving_tube.injective_mfderiv).image
      (γ.flatLift.map contMDiff_shell_lower (shell_injective.comp lower_injective)
        isOrientationPreserving_shell_lower.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact disjoint_range_shell_lower.mono (image_subset_range _ _) (image_subset_range _ _)
  rw [shellMap_mul, ← threadEach_coreLink, ← hflat]
  refine Eq.trans ?_ (threadEach_union_map (coreLink 0) γ.flatLift (fun _ => P) (fun _ => Q)
    contMDiff_tube tube_injective isOrientationPreserving_tube contMDiff_shell_lower
    (shell_injective.comp lower_injective) isOrientationPreserving_shell_lower
    disjoint_range_shell_lower hd)
  -- deform the radius and the framings
  set c := deriv (fun h => shellRadius (h / 2)) (1 / 2) with hc
  have hc0 : c < 0 := by
    have := (hasDerivAt_shellRadius (h := 1 / 4) (by norm_num)).comp_of_eq (1 / 2)
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 2) (by norm_num)
    rw [hc, show (fun h => shellRadius (h / 2)) = shellRadius ∘ fun x => id x / 2 from rfl,
      this.deriv]
    have := deriv_shellRadius_neg (h := 1 / 4) (by norm_num)
    rw [(hasDerivAt_shellRadius (h := 1 / 4) (by norm_num)).deriv] at this
    linarith
  let a : ℝ → ℝ := Real.smoothTransition
  let rad : ℝ → ℝ := fun u => (1 - a u) * shellRadius (1 / 4) + a u * ρ
  let X : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingCurve 1 0 0 p.2, fun p => windingCurve 0 1 (rad p.1) p.2]
  let W : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingFraming 0 0 ((((1 - a p.1) * (√2)⁻¹ + a p.1 : ℝ)) : ℂ) p.2,
      fun p => windingFraming 1 (a p.1) ((((1 - a p.1) * c : ℝ)) : ℂ) p.2]
  have hrad : ∀ u, 0 < rad u := fun u => by
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    rcases h1.eq_or_lt with h | h
    · simp only [rad, a, ← h, sub_zero, one_mul, zero_mul, add_zero]
      exact shellRadius_pos (by norm_num)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 h2) (shellRadius_pos (by norm_num)).le) (mul_pos h hρ)
  have hlink : ∀ u, IsCoverLink (fun i t => X i (u, t)) fun i t => W i (u, t) := fun u => by
    have h := isCoverLink_coreMeridian (η := a u) (w := (1 - a u) * c) (hrad u) (by
      rcases eq_or_ne (a u) 0 with h | h
      · exact .inr (by rw [h]; simpa using hc0.ne)
      · exact .inl h)
    have hs : ((((1 - a u) * (√2)⁻¹ + a u : ℝ)) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have h1 := Real.smoothTransition.nonneg u
      have h2 := Real.smoothTransition.le_one u
      have h3 : (0 : ℝ) < (√2)⁻¹ := by positivity
      simp only [a]
      rcases h2.eq_or_lt with h4 | h4
      · rw [h4]; norm_num
      · nlinarith [mul_pos (sub_pos.2 h4) h3]
    refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t e => ?_,
      fun i t => ?_⟩
    · fin_cases i
      exacts [h.smooth 0, h.smooth 1]
    · fin_cases i
      exacts [contDiff_windingFraming 0 0 ((((1 - a u) * (√2)⁻¹ + a u : ℝ)) : ℂ), h.smooth_framing
          1]
    · fin_cases i
      exacts [h.periodic 0 t, h.periodic 1 t]
    · fin_cases i
      · simp [W, windingFraming, turn_add_one]
      · exact h.periodic_framing 1 t
    · refine h.injective i j s t ?_
      fin_cases i <;> fin_cases j <;> exact e
    · fin_cases i
      · exact (isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
          (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => _) fun _ => hs).independent 0 t
      · exact h.independent 1 t
  have hradc : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => by
    fin_cases i
    · exact (contDiff_windingCurve _ _ _).comp contDiff_snd
    · exact (contDiff_const.mul (contDiff_const.mul contDiff_snd)).prodMk
        ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub hradc).mul contDiff_const).add
          (hradc.mul contDiff_const))).mul ((contDiff_turn 1).comp contDiff_snd))
  have hW : ∀ i, ContDiff ℝ ∞ (W i) := fun i => by
    fin_cases i
    · exact contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub hradc).mul contDiff_const).add hradc)).mul
          ((contDiff_turn 0).comp contDiff_snd))
    · exact hradc.prodMk ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub hradc).mul contDiff_const)).mul ((contDiff_turn 1).comp contDiff_snd))
  have hfam : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => coverPoint (X i p) (W i p) :=
    ⟨fun i => contMDiff_coverPoint (hX i) (hW i), fun u => (hlink u).isFramedLinkBand⟩
  have happ : Fin.append (fun _ : Fin (coreLink 0).numComponents => P)
      (fun _ : Fin γ.flatLift.numComponents => Q) = ![P, Q] := by
    funext i
    fin_cases i <;> rfl
  refine Eq.trans (Eq.trans ?_ (Eq.trans (hfam.threadEach_eq ![P, Q] 1 0) ?_))
    (congrArg _ happ).symm
  · have h1 : ∀ i t, (coreMeridian ρ hρ).band i t = coverPoint (X i (1, t)) (W i (1, t)) :=
      fun (i : Fin 2) t => by
        show coverPoint _ _ = _
        fin_cases i <;> simp [X, W, rad, a, windingCurve, windingFraming, Real.smoothTransition.one]
    exact threadEach_of_band_eq (o := orientation) (A := A) (K := hfam.member 1)
      (K' := coreMeridian ρ hρ) (Equiv.refl (Fin 2)) (fun _ => false) h1 ![P, Q]
  · have h0 : ∀ i t, Fin.append
        (fun i t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) tube
          ((coreLink 0).band i t))
        (fun i t => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (shell ∘ lower (F := Torus)) (γ.flatLift.band i t)) i t =
        coverPoint (X i (0, t)) (W i (0, t)) := fun (i : Fin 2) t => by
      fin_cases i
      · refine (tangentMap_tube_coreLink t _).trans ?_
        simp [X, W, a, Real.smoothTransition.zero]
      · refine (tangentMap_shell_lower_meridian t _).trans ?_
        simp [X, W, rad, a, hc, Real.smoothTransition.zero, γ]
    exact (threadEach_of_band_eq (o := orientation) (A := A) (K := hfam.member 0)
      (K' := ((coreLink 0).map contMDiff_tube tube_injective
          isOrientationPreserving_tube.injective_mfderiv).union
        (γ.flatLift.map contMDiff_shell_lower (shell_injective.comp lower_injective)
          isOrientationPreserving_shell_lower.injective_mfderiv) hd)
      (Equiv.refl (Fin 2)) (fun _ => false) h0 ![P, Q]).symm

/-- Any polynomial in a meridian acts on the colour `m` of the core by its value at the
eigenvalue. -/
theorem shellMap_colour_mul_aeval (m : ℤ) (Q : R[X]) :
    LensSpace.shellMap R A
        (Polynomial.aeval (shearedCurve A 0 (1, 0)) (Polynomial.Chebyshev.S R m) *
        Polynomial.aeval (shearedCurve A 0 (0, 1)) Q) =
      Q.eval (-((A ^ (2 * m + 2) : Rˣ) : R) - ((A ^ (-(2 * m + 2)) : Rˣ) : R)) •
        LensSpace.shellMap R A
          (Polynomial.aeval (shearedCurve A 0 (1, 0)) (Polynomial.Chebyshev.S R m)) := by
  set x := Polynomial.aeval (shearedCurve A 0 (1, 0)) (Polynomial.Chebyshev.S R m)
  set l := -((A ^ (2 * m + 2) : Rˣ) : R) - ((A ^ (-(2 * m + 2)) : Rˣ) : R)
  have hx : LensSpace.shellMap R A (x * shearedCurve A 0 (0, 1)) = l • LensSpace.shellMap R A x :=
    (filling_shellMap (R := R) (A := A) 0).meridian m
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, map_smul,
      Polynomial.eval_monomial]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, shellMap_mul, hx, map_smul, LinearMap.smul_apply, ← shellMap_mul,
        smul_comm, ih, smul_smul, pow_succ']
      ring_nf

end Canon.SolidTorus
