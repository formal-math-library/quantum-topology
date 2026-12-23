/-
Tests for `Canon.Published3.Knot.Framing`: framings of closed curves.
-/
import Canon.Published3.Knot.Framing
import Canon.Export.CGP.FramingHomotopy
import Canon.Export.Skein.NormalField
import Canon.Lemmas.Knot.PlaneFraming
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section

namespace Published3.ClosedCurve.FramingSanity

open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ v w : ℝ → F}

/-! ### First properties -/

/-- A framing vanishes nowhere. -/
theorem ne_zero (h : IsFraming γ v) (t : ℝ) : v t ≠ 0 :=
  (h.linearIndependent t).ne_zero 1

/-- A framed curve never stops. -/
theorem deriv_ne_zero (h : IsFraming γ v) (t : ℝ) : deriv γ t ≠ 0 :=
  (h.linearIndependent t).ne_zero 0

/-- A framing is nowhere tangent to the curve. -/
theorem ne_smul_deriv (h : IsFraming γ v) (t c : ℝ) : v t ≠ c • deriv γ t := fun hc =>
  (LinearIndependent.pair_iff' (deriv_ne_zero h t)).1 (h.linearIndependent t) c hc.symm

/-- Along a smooth closed curve that never stops, the framings are the smooth periodic fields
that are nowhere tangent to the curve. -/
theorem isFraming_iff (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (h0 : ∀ t, deriv γ t ≠ 0) :
    IsFraming γ v ↔ ContDiff ℝ ∞ v ∧ Function.Periodic v (2 * Real.pi) ∧
      ∀ t c : ℝ, v t ≠ c • deriv γ t :=
  ⟨fun h => ⟨h.contDiff, h.periodic, ne_smul_deriv h⟩, fun h => ⟨hγ, hper, h.1, h.2.1, fun t =>
    (LinearIndependent.pair_iff' (h0 t)).2 fun c hc => h.2.2 t c hc.symm⟩⟩

/-! ### The source's form: perpendicular fields -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c u : ℝ → E}

/-- **The source's framings.**  A smooth family of non-zero vectors perpendicular to a smooth
closed curve that never stops is a framing. -/
theorem isFraming_of_inner_eq_zero (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * Real.pi)) (h0 : ∀ t, deriv c t ≠ 0) (hu : ContDiff ℝ ∞ u)
    (huper : Function.Periodic u (2 * Real.pi)) (hu0 : ∀ t, u t ≠ 0)
    (hperp : ∀ t, inner ℝ (deriv c t) (u t) = 0) : IsFraming c u := by
  refine (isFraming_iff hc hper h0).2 ⟨hu, huper, fun t a ha => hu0 t ?_⟩
  have h1 := hperp t
  rw [ha, inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [ha, h1, zero_smul]
  · exact absurd (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)) (h0 t)

/-- **Every framing can be made perpendicular.**  Taking the tangential part away from a framing
leaves a framing that is perpendicular to the curve, as in the source. -/
theorem exists_perpendicular (h : IsFraming c u) :
    ∃ (a : ℝ → ℝ) (u' : ℝ → E), (∀ t, u' t = u t - a t • deriv c t) ∧ IsFraming c u' ∧
      ∀ t, inner ℝ (deriv c t) (u' t) = 0 := by
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 h.contDiff_curve).2
  have hn : ∀ t, inner ℝ (deriv c t) (deriv c t) ≠ 0 := fun t =>
    inner_self_ne_zero.2 (deriv_ne_zero h t)
  have hdper : Function.Periodic (deriv c) (2 * Real.pi) :=
    NormalBand.periodic_deriv h.periodic_curve
  have ha : ContDiff ℝ ∞ fun t => inner ℝ (deriv c t) (u t) / inner ℝ (deriv c t) (deriv c t) :=
    (hd.inner ℝ h.contDiff).div (hd.inner ℝ hd) hn
  refine ⟨fun t => inner ℝ (deriv c t) (u t) / inner ℝ (deriv c t) (deriv c t), _, fun t => rfl,
    (isFraming_iff h.contDiff_curve h.periodic_curve (deriv_ne_zero h)).2
      ⟨h.contDiff.sub (ha.smul hd), fun t => ?_, fun t a hta => ?_⟩, fun t => ?_⟩
  · simp only [hdper t, h.periodic t]
  · refine ne_smul_deriv h t (a + inner ℝ (deriv c t) (u t) / inner ℝ (deriv c t) (deriv c t)) ?_
    rw [add_smul, ← hta, sub_add_cancel]
  · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (hn t), sub_self]

end Inner

/-! ### The other notions of the library -/

/-- **The framed links of the library**: a family of fields along the components of a link in a
real normed space makes it a framed link exactly when every field is a framing of its
component. -/
theorem exists_framedLink_iff {n : ℕ} (L : Knot.Link 𝓘(ℝ, F) F n) (v : Fin n → ℝ → F) :
    (∃ K : Knot.FramedLink F n, K.toLink = L ∧ K.framing = v) ↔ ∀ i, IsFraming (L i) (v i) := by
  have key : ∀ i, IsFraming (L i) (v i) ↔ _ := fun i =>
    isFraming_iff (L.contDiff i) (L.periodic i) (L.deriv_ne_zero i)
  constructor
  · rintro ⟨K, rfl, rfl⟩ i
    exact (key i).2 ⟨K.contDiff_framing i, K.periodic_framing i, K.not_tangent i⟩
  · intro h
    exact ⟨Knot.FramedLink.withFraming L v (fun i => ((key i).1 (h i)).1)
      (fun i => ((key i).1 (h i)).2.1) fun i => ((key i).1 (h i)).2.2, rfl, rfl⟩

/-- **The normal fields of the library**: a framing is a periodic field along a smooth closed
curve which, put on the points of the curve, is a normal vector field along the curve. -/
theorem isFraming_iff_isNormalField :
    IsFraming γ v ↔ ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      Function.Periodic v (2 * Real.pi) ∧
      Export.IsNormalField 𝓘(ℝ, F) γ fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℝ, F) F) := by
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F).tangent ∞
      (fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℝ, F) F)) ↔ ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ v := by
    rw [← contMDiff_iff_contDiff, ← contMDiff_iff_contDiff]
    constructor
    · intro h
      exact ⟨fun t => (Bundle.contMDiffAt_totalSpace.1 (h t)).1, fun t => by
        simpa using (Bundle.contMDiffAt_totalSpace.1 (h t)).2⟩
    · rintro ⟨h1, h2⟩ t
      exact Bundle.contMDiffAt_totalSpace.2 ⟨h1 t, by simpa using h2 t⟩
  have hd : ∀ t, (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t (1 : ℝ) : F) = deriv γ t := fun t => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (f := γ)
  constructor
  · intro h
    exact ⟨h.contDiff_curve, h.periodic_curve, h.periodic, hsm.2 ⟨h.contDiff_curve, h.contDiff⟩,
      fun _ => rfl, fun t => by
        have h1 := h.linearIndependent t
        rw [← hd t] at h1
        exact h1⟩
  · rintro ⟨h1, h2, h3, h4, -, h5⟩
    refine ⟨h1, h2, (hsm.1 h4).2, h3, fun t => ?_⟩
    rw [← hd t]
    exact h5 t

/-- **Homotopy of framings**: a field that is homotopic, through framings, to a framing of a closed
curve is a framing of this curve. -/
theorem isFraming_of_isHomotopicThroughFramings (h : IsFraming γ v)
    (hvw : Export.IsHomotopicThroughFramings γ v w) : IsFraming γ w := by
  obtain ⟨G, hG, hper, hnt, -, rfl⟩ := hvw
  exact (isFraming_iff h.contDiff_curve h.periodic_curve (deriv_ne_zero h)).2
    ⟨hG.comp (contDiff_const.prodMk contDiff_id), hper 1, hnt 1⟩

/-! ### The plane circle -/

/-- The field `(cos t, sin t, 0)`, which points away from the centre, is a framing of the plane
circle. -/
theorem isFraming_radial : IsFraming Knot.unknotCurve Knot.unknotCurve :=
  (exists_framedLink_iff Knot.unknot fun _ => Knot.unknotCurve).1 ⟨Knot.radialCircle, rfl, rfl⟩ 0

/-- The constant vertical field is a framing of the plane circle. -/
theorem isFraming_vertical : IsFraming Knot.unknotCurve fun _ => EuclideanSpace.single 2 1 :=
  (exists_framedLink_iff Knot.unknot fun _ _ => EuclideanSpace.single 2 1).1
    ⟨Knot.verticalCircle, rfl, rfl⟩ 0

/-- The velocity is not a framing: it is tangent to the curve. -/
theorem not_isFraming_deriv : ¬ IsFraming γ (deriv γ) := fun h =>
  ne_smul_deriv h 0 1 (one_smul ℝ _).symm

/-- A curve that stands still has no framing. -/
theorem not_isFraming_const (p : F) : ¬ IsFraming (fun _ => p) v := fun h =>
  deriv_ne_zero h 0 (deriv_const 0 p)

/-- **A half twist is not a framing.**  The field that turns around the plane circle by half a
turn only is smooth and nowhere tangent to the circle, but it comes back as its own negative. -/
theorem not_isFraming_halfTwist :
    ¬ IsFraming Knot.unknotCurve fun t =>
      Real.cos (t / 2) • Knot.unknotCurve t + Real.sin (t / 2) • EuclideanSpace.single 2 1 := by
  intro h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) (h.periodic 0)
  have h2 : (0 + 2 * Real.pi) / 2 = Real.pi := by ring
  simp only [h2] at h1
  simp [Knot.unknotCurve] at h1
  norm_num at h1

end Published3.ClosedCurve.FramingSanity

end
