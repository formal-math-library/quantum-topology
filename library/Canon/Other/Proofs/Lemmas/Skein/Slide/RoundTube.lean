import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.ShellCurves
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceForm
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A round solid torus in space

The open solid torus is carried onto space minus a vertical axis by turning a half plane round
the axis, so that the core becomes a horizontal circle and the first transverse direction points
upwards. The thin tube about the core is the image of the contraction `SolidTorus.tube`.

At a `4r`-th root of unity the colour `r - 1` of the tube has no value beside anything outside it;
at a `2r`-th root of unity with odd `r` the colour `r - 2` has the value of no tube at all.

## Main results

* `Canon.RoundTube.colour_union_eq_zero`
* `Canon.RoundTube.colour_union_eq_vacuum`: the colour `r - 2` is the vacuum for odd `r`
-/

noncomputable section

open Module Set Real Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.RoundTube

/-- The open solid torus turned round the vertical axis through `(3, 0, 0)`: the core is the
circle of radius `3 / 2` at the height `1 / 2`. -/
def spin (x : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + 3 / 2 * exp (x.2.im / 4) * (x.1 : ℂ).re, 3 / 2 * exp (x.2.im / 4) * (x.1 : ℂ).im,
    1 / 2 + 3 / 8 * x.2.re]

/-- The turned solid torus in the angle and the transverse coordinate. -/
def spinLift (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + 3 / 2 * exp (x.2.im / 4) * cos x.1, 3 / 2 * exp (x.2.im / 4) * sin x.1,
    1 / 2 + 3 / 8 * x.2.re]

/-- The formula of the turned solid torus in angle coordinates. -/
lemma spin_cover (x : ℝ × ℂ) : spin (SolidTorus.cover x) = spinLift x := by
  simp [spin, spinLift, SolidTorus.cover, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The turned solid torus is smooth. -/
lemma contMDiff_spin : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ spin := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContDiff ℝ ∞ fun p : ℂ × ℂ => (!₂[3 + 3 / 2 * exp (p.2.im / 4) * p.1.re,
      3 / 2 * exp (p.2.im / 4) * p.1.im, 1 / 2 + 3 / 8 * p.2.re] :
        EuclideanSpace ℝ (Fin 3)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact h.contMDiff.comp
    ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The turned solid torus is injective. -/
lemma spin_injective : Function.Injective spin := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ e
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  simp [spin] at e0 e1 e2
  have key : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hr : exp (w.im / 4) = exp (w'.im / 4) := by
    refine (mul_self_inj (exp_pos _).le (exp_pos _).le).1 ?_
    linear_combination (2 / 3 * (exp (w.im / 4) * (u : ℂ).re + exp (w'.im / 4) * (u' : ℂ).re)) * e0
      + (2 / 3 * (exp (w.im / 4) * (u : ℂ).im + exp (w'.im / 4) * (u' : ℂ).im)) * e1
      - exp (w.im / 4) ^ 2 * key u + exp (w'.im / 4) ^ 2 * key u'
  rw [← hr] at e0 e1
  refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Complex.ext e2 ?_)
  · exact mul_left_cancel₀ (by positivity) e0
  · exact mul_left_cancel₀ (by positivity) e1
  · have := exp_eq_exp.1 hr
    linarith

/-- The turned solid torus fills the complement of the axis. -/
lemma range_spin : range spin = {q | q 0 ≠ 3 ∨ q 1 ≠ 0} := by
  ext q
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩
    by_contra hc
    simp [spin] at hc
    exact Circle.coe_ne_zero u (Complex.ext (by simpa using hc.1) (by simpa using hc.2))
  · intro hq
    set z : ℂ := ⟨q 0 - 3, q 1⟩ with hz
    have hz0 : z ≠ 0 := fun h => by
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp [hz, sub_eq_zero] at h0 h1
      simp [h0, h1] at hq
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨(Circle.exp z.arg, ⟨(q 2 - 1 / 2) * (8 / 3), 4 * log (2 / 3 * ‖z‖)⟩), ?_⟩
    have hexp : exp (4 * log (2 / 3 * ‖z‖) / 4) = 2 / 3 * ‖z‖ := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), exp_log (by positivity)]
    ext i
    fin_cases i
    · show 3 + 3 / 2 * exp (4 * log (2 / 3 * ‖z‖) / 4) * ((Circle.exp z.arg : Circle) : ℂ).re = q 0
      rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.cos_arg hz0]
      field_simp
      simp [hz]
    · show 3 / 2 * exp (4 * log (2 / 3 * ‖z‖) / 4) * ((Circle.exp z.arg : Circle) : ℂ).im = q 1
      rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.sin_arg]
      field_simp
      simp [hz]
    · simp [spin]
      ring

/-- The velocities of the turned solid torus. -/
lemma fderiv_spinLift (x v : ℝ × ℂ) :
    fderiv ℝ spinLift x v =
      !₂[3 / 2 * exp (x.2.im / 4) * (v.2.im / 4 * cos x.1 - sin x.1 * v.1),
        3 / 2 * exp (x.2.im / 4) * (v.2.im / 4 * sin x.1 + cos x.1 * v.1), 3 / 8 * v.2.re] := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hs : ContDiff ℝ ∞ spinLift := by
    refine contDiff_euclidean.2 fun i => ?_
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    fin_cases i <;> simp [spinLift] <;> fun_prop
  refine ((hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)).unique ?_
  have ha : HasDerivAt (fun t : ℝ => x.1 + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have hb : HasDerivAt (fun t : ℝ => x.2.re + t * v.2.re) v.2.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add x.2.re
  have hc : HasDerivAt (fun t : ℝ => x.2.im + t * v.2.im) v.2.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add x.2.im
  have he := ((hc.div_const 4).exp).const_mul (3 / 2 : ℝ)
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
  suffices h : HasDerivAt (fun t : ℝ => spinLift (x + t • v) i)
      ((!₂[3 / 2 * exp (x.2.im / 4) * (v.2.im / 4 * cos x.1 - sin x.1 * v.1),
        3 / 2 * exp (x.2.im / 4) * (v.2.im / 4 * sin x.1 + cos x.1 * v.1), 3 / 8 * v.2.re] :
          EuclideanSpace ℝ (Fin 3)) i) 0 from h.hasFDerivAt.congr_fderiv (by ext; simp)
  fin_cases i
  · refine (((he.mul ha.cos).const_add 3).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    · simp; ring
    · simp [spinLift]
  · refine ((he.mul ha.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp; ring
    · simp [spinLift]
  · refine (((hb.const_mul (3 / 8)).const_add (1 / 2)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    · simp
    · simp [spinLift]

/-- The turned solid torus preserves the orientations. -/
theorem isOrientationPreserving_spin :
    IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) spin := by
  intro y
  obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover y
  refine PreservesOrientationAt.of_comp_right (f := SolidTorus.cover) (x := x)
    (o := SolidTorus.coverManifoldOrientation)
    (SolidTorus.preserves_orientation_cover x) ?_ (contMDiff_spin.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  rw [show spin ∘ SolidTorus.cover = spinLift from funext spin_cover]
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) spinLift x).toLinearMap
    SolidTorus.coverOrientation (euclideanOrientation 3)
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (ℝ × ℂ) := by
    rw [SolidTorus.finrank_cover, finrank_euclideanSpace_fin]
  rw [differential, mfderiv_eq_fderiv, SolidTorus.coverOrientation, euclideanOrientation,
    Basis.orientation, Basis.orientation,
    preservesOrientation_rayOfNeZero_iff _ _ h3
      (SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm)),
    Basis.det_self, one_mul, Basis.det_reindex, Basis.det_apply]
  refine lt_of_lt_of_eq (show (0 : ℝ) < 27 / 128 * exp (x.2.im / 4) ^ 2 by positivity) ?_
  rw [Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, frameMap, fderiv_spinLift, SolidTorus.coverBasis]
  linear_combination -(27 / 128 * exp (x.2.im / 4) ^ 2) * sin_sq_add_cos_sq x.1

/-- The tube about the round circle. -/
def tube (x : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) := spin (SolidTorus.tube x)

/-- The tube is smooth. -/
lemma contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube :=
  contMDiff_spin.comp SolidTorus.contMDiff_tube

/-- The tube is injective. -/
lemma tube_injective : Function.Injective tube := spin_injective.comp SolidTorus.tube_injective

/-- The tube preserves the orientations. -/
lemma isOrientationPreserving_tube :
    IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) tube :=
  isOrientationPreserving_spin.comp SolidTorus.isOrientationPreserving_tube
    (contMDiff_spin.mdifferentiable (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiable (by simp))

/-- The tube is the image of the transverse unit disc. -/
lemma range_tube : range tube = spin '' {x | ‖x.2‖ < 1} := by
  rw [show tube = spin ∘ SolidTorus.tube from rfl, range_comp]
  congr 1
  ext ⟨u, w⟩
  refine ⟨?_, fun (hw : ‖w‖ < 1) => ?_⟩
  · rintro ⟨x, hx⟩
    exact hx ▸ SolidTorus.norm_tube_snd_lt_one x
  · have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    refine ⟨(u, √(2 / (1 - ‖w‖ ^ 2)) • w), Prod.ext rfl ?_⟩
    have hs : ‖√(2 / (1 - ‖w‖ ^ 2)) • w‖ ^ 2 + 2 = 2 / (1 - ‖w‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt (by positivity)]
      field_simp
      ring
    show (√(‖√(2 / (1 - ‖w‖ ^ 2)) • w‖ ^ 2 + 2))⁻¹ • (√(2 / (1 - ‖w‖ ^ 2)) • w) = w
    rw [hs, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The closure of the tube is the image of the closed transverse unit disc. -/
lemma closure_range_tube : closure (range tube) = spin '' {x | ‖x.2‖ ≤ 1} := by
  have e : ∀ P : ℝ → Prop, {x : Circle × ℂ | P ‖x.2‖} = univ ×ˢ {w : ℂ | P ‖w‖} := fun P => by
    ext x; simp
  have hcl : {x : Circle × ℂ | ‖x.2‖ ≤ 1} = closure {x | ‖x.2‖ < 1} := by
    rw [e (· ≤ 1), e (· < 1), closure_prod_eq, closure_univ,
      show {w : ℂ | ‖w‖ < 1} = Metric.ball 0 1 by ext; simp,
      show {w : ℂ | ‖w‖ ≤ 1} = Metric.closedBall 0 1 by ext; simp,
      closure_ball _ one_ne_zero]
  have hK : IsCompact {x : Circle × ℂ | ‖x.2‖ ≤ 1} := by
    rw [e (· ≤ 1), show {w : ℂ | ‖w‖ ≤ 1} = Metric.closedBall 0 1 by ext; simp]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  refine Subset.antisymm (closure_minimal ?_ (hK.image contMDiff_spin.continuous).isClosed) ?_
  · rw [range_tube]
    exact image_mono fun x (hx : ‖x.2‖ < 1) => (hx.le : ‖x.2‖ ≤ 1)
  · rw [range_tube, hcl]
    exact image_closure_subset_closure_image contMDiff_spin.continuous

/-- Space away from the closed tube. -/
def outside : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(closure (range tube))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The tube misses the space away from it. -/
lemma disjoint_range_tube_outside :
    Disjoint (range tube) (range (Subtype.val : outside → EuclideanSpace ℝ (Fin 3))) :=
  disjoint_left.2 fun _ hx ⟨y, hy⟩ => y.2 (hy ▸ subset_closure hx)

/-- The shell about the round circle. -/
def shell (p : Torus × openUnitInterval) : EuclideanSpace ℝ (Fin 3) := spin (SolidTorus.shell p)

/-- The shell is smooth. -/
lemma contMDiff_shell : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ shell :=
  contMDiff_spin.comp SolidTorus.contMDiff_shell

/-- The shell is injective. -/
lemma shell_injective : Function.Injective shell :=
  spin_injective.comp SolidTorus.shell_injective

/-- The shell preserves the orientations. -/
lemma isOrientationPreserving_shell :
    IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      (standardOrientation 3) shell :=
  isOrientationPreserving_spin.comp SolidTorus.isOrientationPreserving_shell
    (contMDiff_spin.mdifferentiable (by simp))
    (SolidTorus.contMDiff_shell.mdifferentiable (by simp))

/-- The upper half of the shell lies in the tube. -/
lemma shell_comp_raise : shell ∘ Skein.raise (F := Torus) = tube ∘ SolidTorus.shell := by
  funext p
  exact congrArg spin (congrFun SolidTorus.shell_comp_raise p)

/-- The lower half of the shell lies away from the tube. -/
lemma shell_lower_mem (p : Torus × openUnitInterval) : shell (Skein.lower p) ∈ outside := by
  show shell (Skein.lower p) ∉ closure (range tube)
  rw [closure_range_tube]
  rintro ⟨x, hx : ‖x.2‖ ≤ 1, e⟩
  rw [spin_injective e, SolidTorus.norm_shell_snd] at hx
  refine hx.not_gt (Real.lt_sqrt_of_sq_lt ?_)
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  show 1 ^ 2 < (1 - (p.2 : ℝ) / 2) / ((p.2 : ℝ) / 2)
  rw [one_pow, lt_div_iff₀ (by linarith)]
  linarith

/-- A point away from the closed tube and off the axis lies on the lower half of the shell. -/
lemma exists_shell_lower_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ outside)
    (hax : q 0 ≠ 3 ∨ q 1 ≠ 0) : ∃ p, shell (Skein.lower p) = q := by
  obtain ⟨x, rfl⟩ := (range_spin ▸ hax : q ∈ range spin)
  have hx : 1 < ‖x.2‖ := not_le.1 fun h => hq (closure_range_tube ▸ ⟨x, h, rfl⟩)
  obtain ⟨⟨z, h⟩, rfl⟩ := (SolidTorus.range_shell ▸ (fun h0 => by simp [h0] at hx; linarith) :
    x ∈ range SolidTorus.shell)
  rw [SolidTorus.norm_shell_snd] at hx
  have hh : (h : ℝ) < 1 / 2 := by
    have h0 := h.2.1
    have := (Real.lt_sqrt zero_le_one).1 hx
    rw [one_pow, lt_div_iff₀ h0] at this
    linarith
  refine ⟨(z, ⟨2 * h, by linarith [h.2.1], by linarith⟩), ?_⟩
  refine congrArg (fun p => spin (SolidTorus.shell p)) (Prod.ext rfl (Subtype.ext ?_))
  show 2 * (h : ℝ) / 2 = h
  ring

/-- The lower half of the shell as a map to the space away from the tube. -/
def lowerShell (p : Torus × openUnitInterval) : outside :=
  ⟨shell (Skein.lower p), shell_lower_mem p⟩

/-- The lower half of the shell is smooth. -/
lemma contMDiff_lowerShell : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ lowerShell :=
  fun p => (ContMDiffWithinAt.subtypeVal_comp_iff _ lowerShell univ p).1
    ((contMDiff_shell.comp Skein.contMDiff_lower) p)

/-- The lower half of the shell is injective. -/
lemma lowerShell_injective : Function.Injective lowerShell := fun _ _ h =>
  Skein.lower_injective (shell_injective (congrArg Subtype.val h :))

/-- The lower half of the shell preserves the orientations. -/
lemma isOrientationPreserving_lowerShell :
    IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      ((standardOrientation 3).restrict outside) lowerShell := fun p =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    ((isOrientationPreserving_shell.comp
      (Skein.isOrientationPreserving_lower Skein.Torus.orientation)
      (contMDiff_shell.mdifferentiable (by simp))
      (Skein.contMDiff_lower.mdifferentiable (by simp))) p)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_lowerShell.mdifferentiableAt (by simp))

/-- Every link away from the tube is isotopic there to one on the lower half of the shell. -/
lemma exists_isotopic_lowerShell (L : FramedLink (𝓡 3) outside) :
    ∃ K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval),
      L.IsIsotopic (K.map contMDiff_lowerShell lowerShell_injective
        isOrientationPreserving_lowerShell.injective_mfderiv) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ q ∈ L.image, ‖(q : EuclideanSpace ℝ (Fin 3))‖ < N := by
    obtain ⟨N, hN⟩ :=
        ((FramedLink.isCompact_image L).image continuous_subtype_val).isBounded.exists_norm_le
    exact ⟨N + 1, fun q hq => (hN _ ⟨q, hq, rfl⟩).trans_lt (lt_add_one N)⟩
  have hk : ∀ t : ℝ, !₂[3, 0, N * sin (2 * π * t)] ∈ outside := fun t => by
    show _ ∉ closure (range tube)
    rw [closure_range_tube]
    rintro ⟨x, -, e⟩
    rcases (range_spin ▸ ⟨x, e⟩ : !₂[3, 0, N * sin (2 * π * t)] ∈
      {q : EuclideanSpace ℝ (Fin 3) | q 0 ≠ 3 ∨ q 1 ≠ 0}) with h | h <;> simp at h
  let k : Unit → ℝ → outside := fun _ t => ⟨_, hk t⟩
  have hks : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := fun j t => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ (k j) univ t).1 ?_
    refine (ContDiff.contMDiff ?_) t
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [k] <;> fun_prop
  obtain ⟨L', hiso, hL', hd⟩ := Skein.exists_isotopic_disjoint finrank_euclideanSpace_fin L hks
    (fun _ t => Subtype.ext (by simp [k, mul_add]))
    ((isOpen_lt continuous_norm continuous_const).preimage continuous_subtype_val)
    (show L.image ⊆ Subtype.val ⁻¹' {q | ‖q‖ < N} from hN)
  have : Nonempty (Torus × openUnitInterval) := ⟨((1, 1), middleHeight)⟩
  obtain ⟨K, hK⟩ := FramedLink.exists_map_eq_of_image_subset contMDiff_lowerShell
    lowerShell_injective (fun p => (isOrientationPreserving_lowerShell p).bijective) L'
    fun q hq => by
      by_cases hax : (q : EuclideanSpace ℝ (Fin 3)) 0 ≠ 3 ∨ (q : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0
      · obtain ⟨p, hp⟩ := exists_shell_lower_eq q.2 hax
        exact ⟨p, Subtype.ext hp⟩
      · push Not at hax
        have h2 : |(q : EuclideanSpace ℝ (Fin 3)) 2| < N :=
          (PiLp.norm_apply_le (q : EuclideanSpace ℝ (Fin 3)) 2).trans_lt (hL' hq)
        have hN0 : 0 < N := (abs_nonneg _).trans_lt h2
        obtain ⟨hl, hu⟩ := abs_lt.1 h2
        refine absurd ⟨arcsin ((q : EuclideanSpace ℝ (Fin 3)) 2 / N) / (2 * π), Subtype.ext ?_⟩
          ((hd ()).notMem_of_mem_left hq)
        ext i
        fin_cases i
        · simp [k, hax.1]
        · simp [k, hax.2]
        · simp only [k]
          rw [mul_div_cancel₀ _ two_pi_pos.ne', sin_arcsin (by rw [le_div_iff₀ hN0]; linarith)
            (by rw [div_le_one hN0]; exact hu.le)]
          simp [mul_div_cancel₀ _ hN0.ne']
  exact ⟨K, hK ▸ hiso⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (R A) in
/-- The skein of space given by a skein of the shell. -/
def skein : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule (standardOrientation 3) R A :=
  SkeinModule.map R A contMDiff_shell shell_injective isOrientationPreserving_shell

/-- The skein of the shell is that of the solid torus turned into space. -/
lemma skein_eq (x : SkeinAlgebra Skein.Torus.orientation R A) :
    skein R A x = SkeinModule.map R A contMDiff_spin spin_injective isOrientationPreserving_spin
      (LensSpace.shellMap R A x) := by
  refine LinearMap.congr_fun (SkeinModule.hom_ext (h := (SkeinModule.map R A contMDiff_spin
    spin_injective isOrientationPreserving_spin).comp (LensSpace.shellMap R A)) fun L => ?_) x
  show skein R A (SkeinAlgebra.mk _ R A L) = SkeinModule.map R A contMDiff_spin spin_injective
    isOrientationPreserving_spin (LensSpace.shellMap R A (SkeinAlgebra.mk _ R A L))
  rw [SolidTorus.shellMap_mk, SkeinModule.map_mk]
  refine (SkeinModule.map_mk contMDiff_shell shell_injective isOrientationPreserving_shell L).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image,
    show shell = spin ∘ SolidTorus.shell from rfl,
    tangentMap_comp (contMDiff_spin.mdifferentiable (by simp))
      (SolidTorus.contMDiff_shell.mdifferentiable (by simp))]
  rfl

/-- A skein beside the tube joined to a skein of the tube is a product in the shell. -/
lemma union_eq_skein_mul (a : SkeinAlgebra Skein.Torus.orientation R A)
    (K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
        contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
        disjoint_range_tube_outside (LensSpace.shellMap R A a)
        (SkeinModule.mk _ R A (K.map contMDiff_lowerShell lowerShell_injective
          isOrientationPreserving_lowerShell.injective_mfderiv)) =
      skein R A (a * SkeinAlgebra.mk _ R A K) := by
  induction a using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul, map_add]
  | hmk r L =>
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul,
      SkeinAlgebra.mk_mul_mk, SolidTorus.shellMap_mk, SkeinModule.union₂_mk]
    congr 1
    refine Eq.trans ?_ (SkeinModule.map_mk contMDiff_shell shell_injective
      isOrientationPreserving_shell (L.stack K)).symm
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [FramedLink.support_map, FramedLink.stack, FramedLink.support_union,
      FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
      FramedLink.support_map, image_union, image_image, image_image, image_image, image_image]
    have hv := (contMDiff_subtype_val (n := ∞) (I := 𝓡 3) (U := outside)).mdifferentiable (by simp)
    congr 1 <;> refine image_congr' fun v => ?_
    · have e := congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) f v)
        shell_comp_raise
      rw [tangentMap_comp (contMDiff_shell.mdifferentiable (by simp))
          (Skein.contMDiff_raise.mdifferentiable (by simp)),
        tangentMap_comp (contMDiff_tube.mdifferentiable (by simp))
          (SolidTorus.contMDiff_shell.mdifferentiable (by simp))] at e
      exact e.symm
    · have e := congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) f v)
        (show Subtype.val ∘ lowerShell = shell ∘ Skein.lower from rfl)
      rw [tangentMap_comp hv (contMDiff_lowerShell.mdifferentiable (by simp)),
        tangentMap_comp (contMDiff_shell.mdifferentiable (by simp))
          (Skein.contMDiff_lower.mdifferentiable (by simp))] at e
      exact e

/-- The circle above the tube is a round horizontal circle with a vertical framing. -/
lemma isSpaceKnot_upperCircle {z a : ℝ} (ha : a ≠ 0) :
    Skein.IsSpaceKnot (fun t => !₂[3 + 3 / 2 * cos (2 * π * t), -(3 / 2 * sin (2 * π * t)), z])
      fun _ => !₂[0, 0, a] := by
  refine ⟨contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop, contDiff_const,
    fun t => ⟨by simp [mul_add], rfl⟩, fun s t e => ?_, fun t => ?_⟩
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    simp at e0 e1
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := 2 * π * s)
      (θ := 2 * π * t)).1 (Real.Angle.cos_sin_inj e0.symm e1.symm)
    exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  · have ha' : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd : HasDerivAt
        (fun t => !₂[3 + 3 / 2 * cos (2 * π * t), -(3 / 2 * sin (2 * π * t)), z])
        !₂[-(3 * π * sin (2 * π * t)), -(3 * π * cos (2 * π * t)), 0] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact ((ha'.cos.const_mul (3 / 2 : ℝ)).const_add 3).hasFDerivAt.congr_fderiv
          (by ext; simp; ring)
      · exact (ha'.sin.const_mul (3 / 2 : ℝ)).neg.hasFDerivAt.congr_fderiv (by ext; simp; ring)
      · exact (hasDerivAt_const t z).hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    rcases eq_or_ne (sin (2 * π * t)) 0 with hs | hs
    · refine Skein.linearIndependent_pair_of_minor 1 2 ?_
      have hc : cos (2 * π * t) ≠ 0 := fun h => by
        simpa [hs, h] using sin_sq_add_cos_sq (2 * π * t)
      simp [hc, pi_ne_zero, ha]
    · refine Skein.linearIndependent_pair_of_minor 0 2 ?_
      simp [hs, pi_ne_zero, ha]

/-- The affine chart round the circle above the tube. -/
def upperChart : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[3 * p 0, -(3 * p 1), -(p 2 / 100)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[p 0 / 3, -(p 1 / 3), -(100 * p 2)]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

/-- A framed point of the solid torus turned into space. -/
lemma tangentMap_spin_coverPoint (x w : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) spin (SolidTorus.coverPoint x w) =
      Skein.spaceFramedPoint (spinLift x) (fderiv ℝ spinLift x w) := by
  rw [SolidTorus.coverPoint, ← tangentMap_comp_at _ (contMDiff_spin.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)),
    show spin ∘ SolidTorus.cover = spinLift from funext spin_cover]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) spinLift x w = fderiv ℝ spinLift x w
  rw [mfderiv_eq_fderiv]
  rfl

/-- A longitude pushed into the lower half of the shell is a trivial circle above the tube. -/
lemma skein_mul_longitude (y : SkeinAlgebra Skein.Torus.orientation R A) :
    skein R A (y * Skein.Torus.threaded A 1 0) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • skein R A y := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, smul_add]
  | hmk r L =>
  rw [smul_mul_assoc, map_smul, map_smul, smul_comm]
  congr 1
  conv_rhs => rw [← mul_one (SkeinAlgebra.mk Skein.Torus.orientation R A L)]
  rw [Skein.Torus.threaded_of_isCoprime A _ _ isCoprime_one_left, SkeinAlgebra.one_eq_mk,
    SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (shell ∘ Skein.raise) :=
    contMDiff_shell.comp Skein.contMDiff_raise
  let K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    L.map hf (shell_injective.comp Skein.raise_injective)
      ((isOrientationPreserving_shell.comp
        (Skein.isOrientationPreserving_raise Skein.Torus.orientation)
        (contMDiff_shell.mdifferentiable (by simp))
        (Skein.contMDiff_raise.mdifferentiable (by simp))).injective_mfderiv)
  have hr : (1 / 2 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  set z : ℝ := 1 / 2 + 3 / 8 * SolidTorus.shellRadius (1 / 2 / 2) with hz
  set c : ℝ := 3 / 8 * (deriv SolidTorus.shellRadius (1 / 2 / 2) * (1 / 2)) with hc
  have hcomp : HasDerivAt (fun h : ℝ => SolidTorus.shellRadius (h / 2))
      (deriv SolidTorus.shellRadius (1 / 2 / 2) * (1 / 2)) (1 / 2) :=
    HasDerivAt.comp (h₂ := SolidTorus.shellRadius) (h := fun h : ℝ => h / 2) (1 / 2 : ℝ)
      (SolidTorus.hasDerivAt_shellRadius hr).differentiableAt.hasDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 2)
  have hc0 : c < 0 := by
    have := SolidTorus.deriv_shellRadius_neg hr
    linarith
  have hz1 : 1 < z := by
    have : 3 / 2 < SolidTorus.shellRadius (1 / 2 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hbelow : ∀ q ∈ K.image, q 2 < 7 / 8 := fun q hq => by
    rw [FramedLink.image_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    rw [shell_comp_raise]
    have hn := (Complex.re_le_norm _).trans_lt
      (SolidTorus.norm_tube_snd_lt_one (SolidTorus.shell p))
    simp [tube, spin]
    linarith
  have hdis : ∀ {u a : ℝ} (ha : a ≠ 0) (hu : 1 < u),
      Disjoint (Skein.spaceKnot (isSpaceKnot_upperCircle (z := u) ha)).image K.image :=
    fun ha hu => disjoint_left.2 fun q hq hq' => by
      rw [Skein.image_spaceKnot] at hq
      obtain ⟨t, rfl⟩ := hq
      have := hbelow _ hq'
      simp at this
      linarith
  have hK : SkeinModule.mk (standardOrientation 3) R A K =
      skein R A (SkeinAlgebra.mk _ R A (L.stack (FramedLink.emptyLink _ _))) := by
    refine Eq.trans ?_ (SkeinModule.map_mk contMDiff_shell shell_injective
      isOrientationPreserving_shell _).symm
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [FramedLink.support_map, FramedLink.support_map, FramedLink.stack,
      FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      show (FramedLink.emptyLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        (Torus × openUnitInterval)).support = ∅ from iUnion_eq_empty.2 fun i => i.elim0,
      image_empty, union_empty, image_image, tangentMap_comp
        (contMDiff_shell.mdifferentiable (by simp))
        (Skein.contMDiff_raise.mdifferentiable (by simp))]
    rfl
  have ha : -(1 / 100 : ℝ) ≠ 0 := by norm_num
  have hd1 : Disjoint (Skein.spaceKnot (isSpaceKnot_upperCircle (z := z) ha)).image K.image :=
    hdis ha hz1
  have hd0 : Disjoint (Skein.spaceKnot (isSpaceKnot_upperCircle (z := z) hc0.ne)).image K.image :=
    hdis hc0.ne hz1
  rw [← hK, ← SkeinModule.mk_trivialCircleExtension
    (Skein.Torus.isTrivialCircleExtension_spaceKnot !₂[3, 0, z] upperChart
      (by simp [Matrix.det_fin_three, upperChart])
      (isSpaceKnot_upperCircle (z := z) ha) ?_ ?_ ?_ hd1)]
  · refine Eq.trans (SkeinModule.map_mk contMDiff_shell shell_injective
      isOrientationPreserving_shell _) ((SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_support_eq
          (L' := (Skein.spaceKnot (isSpaceKnot_upperCircle (z := z) hc0.ne)).union K hd0) ?_)).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (Skein.isIsotopic_spaceKnot_union
        (fun x : ℝ × ℝ => !₂[3 + 3 / 2 * cos (2 * π * x.2), -(3 / 2 * sin (2 * π * x.2)), z])
        (fun x : ℝ × ℝ => !₂[0, 0, (1 - x.1) * c + x.1 * -(1 / 100)]) ?_ ?_ (fun u hu => ?_)
        (fun u _ t h => ?_) (fun t => ⟨rfl, by simp⟩) (fun t => ⟨rfl, by simp⟩) hd0 hd1)))
    · rw [FramedLink.support_map, FramedLink.stack, FramedLink.support_union,
        FramedLink.support_union, image_union, union_comm, Skein.support_spaceKnot]
      congr 1
      · rw [FramedLink.support_map, Skein.Torus.flatLift_curve, Skein.Torus.support_angleLink,
          Skein.Torus.iUnion_fin_one, ← range_comp, ← range_comp]
        refine Eq.trans (congrArg range (funext fun t => ?_))
          ((Equiv.neg ℝ).surjective.range_comp _)
        simp only [Function.comp_apply, Equiv.neg_apply]
        rw [← tangentMap_comp_at _ (contMDiff_shell.mdifferentiableAt (by simp))
            (Skein.contMDiff_lower.mdifferentiableAt (by simp)),
          show shell ∘ Skein.lower = spin ∘ (SolidTorus.shell ∘ Skein.lower (F := Torus)) from rfl,
          tangentMap_comp_at _ (contMDiff_spin.mdifferentiableAt (by simp))
            ((SolidTorus.contMDiff_shell.comp Skein.contMDiff_lower).mdifferentiableAt (by simp)),
          Skein.Torus.tangentMap_framedPoint_of_radial
            (SolidTorus.contMDiff_shell.comp Skein.contMDiff_lower)
            (α := Skein.Torus.angleForm 1 0) (β := Skein.Torus.angleForm 0 1)
            (f := fun h => SolidTorus.shellRadius (h / 2))
            (fun v h => SolidTorus.shell_angleCover_radial v _) _ _ (z := (1 / 2 : ℝ))
            (by norm_num) hcomp.differentiableAt,
          tangentMap_spin_coverPoint, fderiv_spinLift, hcomp.deriv]
        congr 1 <;> ext i <;> fin_cases i <;>
          simp [spinLift, Skein.Torus.angleForm, hz, hc] <;> ring_nf
      · rw [FramedLink.support_map, FramedLink.support_map, image_image,
          tangentMap_comp (contMDiff_shell.mdifferentiable (by simp))
            (Skein.contMDiff_raise.mdifferentiable (by simp))]
        rfl
    · exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    · exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    · refine isSpaceKnot_upperCircle (z := z) (a := (1 - u) * c + u * -(1 / 100)) (ne_of_lt ?_)
      rcases hu.2.lt_or_eq with h | rfl
      · nlinarith [hu.1]
      · norm_num
    · exact hd1.notMem_of_mem_left (by rw [Skein.image_spaceKnot]; exact ⟨t, rfl⟩) h
  · intro t
    ext i
    fin_cases i <;> simp [upperChart, Skein.Closure.cn, Skein.Closure.sn] <;> ring
  · intro t
    ext i
    fin_cases i <;> simp [upperChart, Skein.vertical]
  · intro q hq h
    have h2 := hbelow _ h
    have := abs_lt.1 (hq 2)
    simp [upperChart] at h2
    linarith

/-- The value of a polynomial in the core is that polynomial at the value of a trivial circle. -/
lemma map_skein_aeval (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1) (p : R[X]) :
    ε (skein R A (aeval (Skein.Torus.threaded A 1 0) p)) =
      p.eval (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, eval_add]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul, eval_monomial]
    congr 1
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, SkeinAlgebra.one_eq_mk, ← hε]
      refine congrArg ε ((SkeinModule.map_mk contMDiff_shell shell_injective
        isOrientationPreserving_shell _).trans ?_)
      exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
        ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
    | succ n ih => rw [pow_succ, skein_mul_longitude, map_smul, ih, smul_eq_mul, ← pow_succ']

/-- At a `4r`-th root of unity the colour `r - 1` of a trivial circle has value zero, up to the
factor `A² - A⁻²`. -/
lemma eval_chebyshevS_eq_zero (A : Rˣ) {r : ℕ} (hA : A ^ (4 * r) = 1) :
    (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
      (Chebyshev.S R ((r : ℤ) - 1)).eval
        (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) = 0 := by
  rw [ProductToSum.mul_eval_chebyshevS,
    show 2 * ((r : ℤ) - 1) + 2 = 2 * (r : ℤ) by ring]
  refine mul_eq_zero_of_right _ (sub_eq_zero.2 (congrArg Units.val (mul_inv_eq_one.1 ?_)))
  rw [← zpow_neg, ← zpow_add, show 2 * (r : ℤ) + -(-(2 * r)) = ((4 * r : ℕ) : ℤ) by
    push_cast; ring, zpow_natCast, hA]

/-- A polynomial on the tube kills every skein away from it under a linear form on the skeins of
space with value one on the empty link, if it vanishes at the value of a trivial circle and beside
every curve of the shell, given that threaded curves span the skein algebra of the torus. -/
theorem union_eq_zero_of_forall
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1) (P : R[X])
    (hP0 : P.eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) = 0)
    (hP : ∀ G : SkeinModule SolidTorus.orientation R A →ₗ[R] R,
      (∀ a : ℤ, G (ProductToSum.coreColour (LensSpace.shellMap R A)
          (fun v => Skein.Torus.threaded A v.1 v.2) a) =
        (Chebyshev.S R a).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R))) →
      ∀ v : ℤ × ℤ, G (LensSpace.shellMap R A (aeval (Skein.Torus.threaded A 1 0) P *
        Skein.Torus.threaded A v.1 v.2)) = 0)
    (x : SkeinModule ((standardOrientation 3).restrict outside) R A) :
    ε (SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
        contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
        disjoint_range_tube_outside (LensSpace.shellMap R A
          (aeval (Skein.Torus.threaded A 1 0) P)) x) = 0 := by
  induction x using SkeinModule.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | hmk s L =>
    obtain ⟨K, hK⟩ := exists_isotopic_lowerShell L
    rw [map_smul, map_smul, SkeinModule.mk_eq_mk_of_isIsotopic hK, union_eq_skein_mul]
    refine smul_eq_zero_of_right _ ?_
    set S := aeval (Skein.Torus.threaded A 1 0) P
    let G := ε ∘ₗ SkeinModule.map R A contMDiff_spin spin_injective isOrientationPreserving_spin
    have hδ : -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) =
        -((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R) := by
      rw [zpow_two, show ((-2 : ℤ)) = -1 + -1 by norm_num, zpow_add, zpow_neg_one, Units.val_mul,
        Units.val_mul]
      ring
    have hG : ∀ a : ℤ, G (ProductToSum.coreColour (LensSpace.shellMap R A)
        (fun v => Skein.Torus.threaded A v.1 v.2) a) =
          (Chebyshev.S R a).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) :=
      fun a => by rw [← hδ, ← map_skein_aeval ε hε, skein_eq]; rfl
    have hv : ∀ v : ℤ × ℤ, ε (skein R A (S * Skein.Torus.threaded A v.1 v.2)) = 0 := fun v => by
      rw [skein_eq]
      exact hP G hG v
    have hmem : SkeinAlgebra.mk _ R A K ∈ Submodule.span R
        (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
          (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) := hspan ▸ Submodule.mem_top
    refine (LinearMap.mem_ker.1 (Submodule.span_le
      (p := LinearMap.ker ((ε ∘ₗ skein R A) ∘ₗ LinearMap.mulLeft R S)) |>.2 ?_ hmem) :)
    rintro _ (rfl | ⟨v, rfl⟩)
    · show ε (skein R A (S * 1)) = 0
      rw [mul_one, map_skein_aeval ε hε, hδ, hP0]
    · exact hv v

/-- At a `4r`-th root of unity the tube coloured `r - 1` kills every skein away from it under a
linear form on the skeins of space with value one on the empty link, given that threaded curves
span the skein algebra of the torus. -/
theorem colour_union_eq_zero
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1)
    (x : SkeinModule ((standardOrientation 3).restrict outside) R A) :
    ε (SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
        contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
        disjoint_range_tube_outside (LensSpace.shellMap R A
          (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R ((r : ℤ) - 1)))) x) = 0 := by
  have hfill := SolidTorus.filling_shellMap (R := R) (A := A) 0
  rw [show SolidTorus.shearedCurve (R := R) A 0 = fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2
    from funext fun v => by simp [SolidTorus.shearedCurve]] at hfill
  exact union_eq_zero_of_forall hspan ε hε _ (hreg _ (eval_chebyshevS_eq_zero A hA))
    (fun G hG => hfill.colour_eq_zero G hG hreg hr hA) x

/-- At a `2r`-th root of unity with `r = 2m + 3` the tube coloured `r - 2` has, beside every skein
away from it, the value of the empty tube. -/
theorem colour_union_eq_vacuum
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) = 1)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {m : ℕ} (hA : A ^ (2 * (2 * m + 3)) = 1)
    (x : SkeinModule ((standardOrientation 3).restrict outside) R A) :
    ε (SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
        contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
        disjoint_range_tube_outside (LensSpace.shellMap R A
          (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R (2 * m + 1 : ℕ) - 1))) x) = 0 := by
  have hfill := SolidTorus.filling_shellMap (R := R) (A := A) 0
  rw [show SolidTorus.shearedCurve (R := R) A 0 = fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2
    from funext fun v => by simp [SolidTorus.shearedCurve]] at hfill
  refine union_eq_zero_of_forall hspan ε hε _ ?_ (fun G hG v => ?_) x
  · refine hreg _ ?_
    rw [eval_sub, eval_one, mul_sub, ProductToSum.mul_eval_chebyshevS, mul_one, sub_eq_zero]
    set k : ℤ := ((2 * m + 1 : ℕ) : ℤ) with hk
    have h1 : (-1 : Rˣ) ^ k = -1 := by
      rw [hk, zpow_natCast]; exact Odd.neg_one_pow ⟨m, rfl⟩
    have h2 : ∀ z : ℤ, A ^ (z * (2 * (2 * m + 3) : ℕ) + 0) = 1 := fun z => by
      rw [add_zero, mul_comm, zpow_mul, zpow_natCast, hA, one_zpow]
    have h3 : A ^ (2 * k + 2) = A ^ (-2 : ℤ) := by
      rw [show 2 * k + 2 = 1 * ((2 * (2 * m + 3) : ℕ) : ℤ) + 0 + -2 by rw [hk]; push_cast; ring,
        zpow_add, h2, one_mul]
    have h4 : A ^ (-(2 * k + 2)) = A ^ (2 : ℤ) := by rw [zpow_neg, h3, zpow_neg, inv_inv]
    rw [h1, h3, h4]
    simp
  · rw [map_sub, map_one, sub_mul, one_mul, map_sub, map_sub,
      hfill.colour_eq_vacuum G hG hreg hA v, sub_self]

end Canon.RoundTube
