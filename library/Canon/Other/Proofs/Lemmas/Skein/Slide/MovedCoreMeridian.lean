import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreMeridianValue

/-!
# A meridian anywhere along a core with any constant framings

In the solid torus the core framed by a constant vector of the disc and a meridian at any angle
framed along the core in either direction are isotopic to the standard pair. So a polynomial
threaded along the meridian acts on a coloured core by its value at the eigenvalue.

## Main results

* `Canon.SolidTorus.threadEach_coverLink_core`
* `Canon.SolidTorus.threadEach_coverLink_movedCoreMeridian`
-/

noncomputable section

open Real Set Function Canon.Skein Canon.SkeinModule
open scoped Manifold ContDiff Polynomial

namespace Canon.SolidTorus

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A meridian at the angle `θ`, whose framing has a component along the core or one across it,
and the core with a constant framing form a link. -/
lemma isCoverLink_movedCoreMeridian {ρ θ η w : ℝ} {u : ℂ} (hρ : 0 < ρ) (hu : u ≠ 0)
    (hw : η ≠ 0 ∨ w ≠ 0) :
    IsCoverLink ![windingCurve 1 0 0, fun t => ((θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t]
      ![windingFraming 0 0 u, windingFraming 1 η (w : ℂ)] := by
  have h0 := isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
    (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu
  have h1 := isCoverLink_meridian (r := ρ) (η := η) (w := w) hρ hw
  have hcov : ∀ t, cover (((θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t) =
      (Circle.exp θ * (cover (windingCurve 0 1 ρ t)).1, (cover (windingCurve 0 1 ρ t)).2) :=
    fun t => Prod.ext (by simp [cover, Circle.exp_add]) (by simp [cover])
  have hne : ∀ s t,
      cover (windingCurve 1 0 0 s) ≠ cover (((θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t) :=
    fun s t h => by
    rw [hcov] at h
    have h₂ : ((0 : ℝ) : ℂ) * turn 0 s = (ρ : ℂ) * turn 1 t :=
      (congrArg Prod.snd h :)
    rw [Complex.ofReal_zero, zero_mul, eq_comm, mul_eq_zero] at h₂
    exact h₂.elim (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t h => ?_,
    fun i t => ?_⟩
  · fin_cases i
    exacts [h0.smooth 0, contDiff_const.add (h1.smooth 0)]
  · fin_cases i
    exacts [h0.smooth_framing 0, h1.smooth_framing 0]
  · fin_cases i
    · exact h0.periodic 0 t
    · exact ((hcov _).trans (by rw [h1.periodic 0 t])).trans (hcov t).symm
  · fin_cases i
    exacts [h0.periodic_framing 0 t, h1.periodic_framing 0 t]
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, (h0.injective 0 0 s t h).2⟩
    · exact absurd h (hne s t)
    · exact absurd h.symm (hne t s)
    · refine ⟨rfl, (h1.injective 0 0 s t ?_).2⟩
      have h' := ((hcov s).symm.trans h).trans (hcov t)
      exact Prod.ext (mul_left_cancel (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2
  · fin_cases i
    · exact h0.independent 0 t
    · show LinearIndependent ℝ
        ![deriv (fun t => ((θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t) t, _]
      rw [deriv_const_add]
      exact h1.independent 0 t

/-- The core with a constant framing by any vector of the disc is threaded as the core. -/
theorem threadEach_coverLink_core {u : ℂ} (hu : u ≠ 0) (P : R[X]) :
    threadEach orientation A (coverLink (isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
        (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu)) (fun _ => P) =
      threadEach orientation A (coreLink 0) fun _ => P := by
  obtain ⟨e, he⟩ := exists_equiv_threadEach_of_isIsotopic (o := orientation) (A := A)
    (isIsotopic_coverLink_parallel_one 0 0 hu)
  exact (he fun _ => P).symm

/-- A meridian at any angle, framed along the core in either direction and threaded by a
polynomial, multiplies the core of the colour `n` by the value at the eigenvalue. -/
theorem threadEach_coverLink_movedCoreMeridian {ρ θ η : ℝ} {u : ℂ} (hρ : 0 < ρ) (hu : u ≠ 0)
    (hη : η ≠ 0) (n : ℕ) (Q : R[X]) :
    threadEach orientation A
        (coverLink (isCoverLink_movedCoreMeridian (θ := θ) (w := 0) hρ hu (.inl hη)))
        ![Polynomial.Chebyshev.S R (n : ℤ), Q] =
      Q.eval (meridianValue A n) •
        threadEach orientation A (coreLink 0) fun _ => Polynomial.Chebyshev.S R (n : ℤ) := by
  let a : ℝ → ℝ := Real.smoothTransition
  let X : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingCurve 1 0 0 p.2,
      fun p => (((1 - a p.1) * θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ p.2]
  let W : Fin 2 → ℝ × ℝ → ℝ × ℂ :=
    ![fun p => windingFraming 0 0 (u * Complex.exp (-(a p.1 : ℂ) * Complex.log u)) p.2,
      fun p => windingFraming 1 ((1 - a p.1) * η + a p.1) ((a p.1 * (1 - a p.1) : ℝ) : ℂ) p.2]
  have hlink : ∀ s, IsCoverLink (fun i t => X i (s, t)) fun i t => W i (s, t) := fun s => by
    have h := isCoverLink_movedCoreMeridian (θ := (1 - a s) * θ) (η := (1 - a s) * η + a s)
      (w := a s * (1 - a s)) hρ
      (mul_ne_zero hu (Complex.exp_ne_zero (-(a s : ℂ) * Complex.log u))) (by
        rcases eq_or_ne (a s * (1 - a s)) 0 with h | h
        · refine .inl ?_
          rcases mul_eq_zero.1 h with h' | h'
          · simpa [h'] using hη
          · rw [show a s = 1 by linarith]
            norm_num
        · exact .inr h)
    convert h using 1 <;> funext i t <;> fin_cases i <;> rfl
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => by
    fin_cases i
    · exact (contDiff_windingCurve _ _ _).comp contDiff_snd
    · exact (((contDiff_const.sub ha).mul contDiff_const).prodMk contDiff_const).add
        ((contDiff_windingCurve _ _ _).comp contDiff_snd)
  have hW : ∀ i, ContDiff ℝ ∞ (W i) := fun i => by
    fin_cases i
    · exact contDiff_const.prodMk ((contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp ha).neg.mul contDiff_const).cexp)).mul
          ((contDiff_turn 0).comp contDiff_snd))
    · exact (((contDiff_const.sub ha).mul contDiff_const).add ha).prodMk
        ((Complex.ofRealCLM.contDiff.comp (ha.mul (contDiff_const.sub ha))).mul
          ((contDiff_turn 1).comp contDiff_snd))
  have hfam : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => coverPoint (X i p) (W i p) :=
    ⟨fun i => contMDiff_coverPoint (hX i) (hW i), fun s => (hlink s).isFramedLinkBand⟩
  refine (Eq.trans ?_
    ((hfam.threadEach_eq ![Polynomial.Chebyshev.S R (n : ℤ), Q] 0 1).trans ?_)).trans
      (threadEach_coreMeridian_colour hρ n Q)
  · refine (threadEach_of_band_eq (o := orientation) (A := A) (K := hfam.member 0)
      (K' := coverLink (isCoverLink_movedCoreMeridian (θ := θ) (w := 0) hρ hu (.inl hη)))
      (Equiv.refl (Fin 2)) (fun _ => false) (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩) _)
    · show coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 u t) =
        coverPoint (X 0 (0, t)) (W 0 (0, t))
      simp [X, W, a, Real.smoothTransition.zero]
    · show coverPoint (((θ, (0 : ℂ)) : ℝ × ℂ) + windingCurve 0 1 ρ t)
          (windingFraming 1 η ((0 : ℝ) : ℂ) t) =
        coverPoint (X 1 (0, t)) (W 1 (0, t))
      simp [X, W, a, Real.smoothTransition.zero]
  · refine (threadEach_of_band_eq (o := orientation) (A := A) (K := hfam.member 1)
      (K' := coreMeridian ρ hρ) (Equiv.refl (Fin 2)) (fun _ => false)
      (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩) _).symm
    · show coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 1 t) =
        coverPoint (X 0 (1, t)) (W 0 (1, t))
      simp [X, W, a, Real.smoothTransition.one, Complex.exp_neg, Complex.exp_log hu,
        mul_inv_cancel₀ hu]
    · show coverPoint (windingCurve 0 1 ρ t) (windingFraming 1 1 ((0 : ℝ) : ℂ) t) =
        coverPoint (X 1 (1, t)) (W 1 (1, t))
      simp [X, W, a, Real.smoothTransition.one]
      exact congrArg (coverPoint · _) (zero_add (windingCurve 0 1 ρ t)).symm

end Canon.SolidTorus

end
