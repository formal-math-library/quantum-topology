/-
Tests for the skein algebra of the punctured plane.
-/
import Canon.Published3.Skein.PuncturedPlane
import Canon.Lemmas.Links3.Skein.PlaneOpensBracket
import Canon.Lemmas.Skein.PuncturedPlaneSign
import Canon.Lemmas.Topology.SqrtLoop

/-!
# Tests for the skein algebra of the punctured plane

* The plane without `n` points is the sphere with `n + 1` holes (`isPuncturedSurface`), and without
  three it is the sphere with four holes (`isPuncturedSurface_four`).
* The Kauffman bracket of `ℝ³` is a homomorphism from the skein algebra to the ring of
  coefficients (`exists_algHom_bracket`).  Without punctures it is an isomorphism
  (`bijective_algebraMap_empty`).
* The punctures are seen by the skein algebra: when `A + A⁻¹ = 1` there are characters that tell
  the small circles around them apart (`exists_characters`).
-/

namespace Published3.PuncturedPlaneSkein.Sanity

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

variable (P : Finset ℂ) {R : Type*} [CommRing R] (A : Rˣ)

/-! ### The surface -/

/-- The plane without `n` points is the Riemann sphere with `n + 1` points removed. -/
theorem isPuncturedSurface :
    Surface.IsPuncturedSurface (fun z : puncturedPlane P => ((z : ℂ) : OnePoint ℂ)) 0
      (P.card + 1) := by
  have hr : (range fun z : puncturedPlane P => ((z : ℂ) : OnePoint ℂ))ᶜ =
      insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' P) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [mem_compl_iff, mem_range, mem_insert_iff, OnePoint.coe_ne_infty, false_or,
        mem_image, OnePoint.coe_eq_coe]
      constructor
      · intro h
        by_contra hw
        exact h ⟨⟨w, fun hwP => hw ⟨w, hwP, rfl⟩⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩ ⟨y, hy⟩
        exact y.2 (hy ▸ hz)
  have hfin : ((fun z : ℂ => (z : OnePoint ℂ)) '' P).Finite := P.finite_toSet.image _
  refine ⟨Surface.isOfType_onePoint_complex,
    OnePoint.isOpenEmbedding_coe.comp (puncturedPlane P).isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩
  · rw [hr]
    exact hfin.insert _
  · rw [hr, ncard_insert_of_notMem _ hfin, ncard_image_of_injective _ OnePoint.coe_injective,
      ncard_coe_finset]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty _ hz

/-- The plane without three points is the sphere with four holes. -/
theorem isPuncturedSurface_four (h : P.card = 3) :
    Surface.IsPuncturedSurface (fun z : puncturedPlane P => ((z : ℂ) : OnePoint ℂ)) 0 4 := by
  simpa [h] using isPuncturedSurface P

/-! ### The bracket -/

/-- The Kauffman bracket of framed links of `ℝ³` is a homomorphism on the skein algebra of the
punctured plane. -/
theorem exists_algHom_bracket :
    ∃ φ : PuncturedPlaneSkein P R A →ₐ[R] R, ∀ L, φ (Skein.SkeinModule.mk _ _ _ L) =
      (L.map fun p => Skein.ComplexPlane.toSpace ((p.1 : ℂ), p.2)).bracket A :=
  PlaneBracket.exists_algHom_bracket_opens A PlaneBracket.preserves_toSpace_basisOneI _

/-- Without punctures the skein algebra is the ring of coefficients. -/
theorem bijective_algebraMap_empty : Bijective (algebraMap R (PuncturedPlaneSkein ∅ R A)) := by
  obtain ⟨φ, -⟩ := exists_algHom_bracket ∅ A
  exact ⟨LeftInverse.injective (g := φ) φ.commutes,
    PlaneBracket.surjective_algebraMap_opens_of_eq_top A
      PlaneBracket.preserves_toSpace_basisOneI
      (TopologicalSpace.Opens.ext (by simp [puncturedPlane]))⟩

/-! ### The punctures -/

variable {P}

/-- The circle of radius `r` around `q`. -/
def circle (q : ℂ) (r : ℝ) (h : ∀ w : Circle, q + r * w ∉ P) : C(Circle, puncturedPlane P) where
  toFun w := ⟨q + r * w, h w⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

variable {q : ℂ} {r : ℝ} (h : ∀ w : Circle, q + r * w ∉ P)

/-- The circle as a curve of the plane run by the angle. -/
theorem val_comp_circle_exp : (Subtype.val ∘ fun t : ℝ => circle q r h (Circle.exp t)) =
    fun t : ℝ => q + r * Complex.exp (t * Complex.I) :=
  funext fun t => by rw [← Circle.coe_exp]; rfl

/-- The circle is a smooth function of the angle. -/
theorem contMDiff_circle :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => circle q r h (Circle.exp t)) := by
  refine (ContMDiff.subtypeVal_comp_iff (puncturedPlane P) _).1 (contMDiff_iff_contDiff.2 ?_)
  rw [val_comp_circle_exp]
  exact contDiff_const.add (contDiff_const.mul
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))

/-- The circle is a regular curve. -/
theorem mfderiv_circle_ne_zero (hr : r ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => circle q r h (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (Subtype.val ∘ fun t : ℝ => circle q r h (Circle.exp t)) t = 0 := by
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_circle h).mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  have hd : HasDerivAt (fun s : ℝ => q + r * Complex.exp (s * Complex.I))
      (r * (Complex.exp (t * Complex.I) * Complex.I)) t := (h1.cexp.const_mul (r : ℂ)).const_add q
  rw [val_comp_circle_exp, mfderiv_eq_fderiv] at hcomp
  have h2 : deriv (fun s : ℝ => q + r * Complex.exp (s * Complex.I)) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, hcomp]
    rfl
  rw [hd.deriv] at h2
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr)
    (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) h2

/-- The circle is a simple curve. -/
theorem circle_injective (hr : r ≠ 0) : Injective (circle q r h) := fun _ _ hzw =>
  Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr)
    (add_left_cancel (congrArg Subtype.val hzw)))

/-- On the circle of radius `r` around `q` the function `z - q` is `r w`, where `w` runs through
the unit circle. -/
theorem coe_circle_sub (w : Circle) : ((circle q r h w : puncturedPlane P) : ℂ) - q = r * w :=
  add_sub_cancel_left _ _

/-- The function `z - q` has no continuous square root along a circle around `q`. -/
theorem not_hasSqrtOn_circle (hr : r ≠ 0) :
    ¬ HasSqrtOn (fun z : puncturedPlane P => (z : ℂ) - q) (range (circle q r h)) := by
  refine not_hasSqrtOn_of_half_period (γ := fun s => circle q r h (Circle.exp (2 * Real.pi * s)))
    (by fun_prop) (fun s => ⟨_, rfl⟩) (fun s => ?_) (fun s => ?_) (fun s => ?_)
  · rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · have e : 2 * Real.pi * (s + 1 / 2) = 2 * Real.pi * s + Real.pi := by ring
    rw [coe_circle_sub, coe_circle_sub, e, Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add,
      add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · rw [coe_circle_sub]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (Circle.coe_ne_zero _)

/-- The function `z - p` has a continuous square root along a circle around `q` of radius less than
the distance of `p` and `q`. -/
theorem hasSqrtOn_circle {p : ℂ} (hp : |r| < ‖q - p‖) :
    HasSqrtOn (fun z : puncturedPlane P => (z : ℂ) - p) (range (circle q r h)) := by
  have h0 : q - p ≠ 0 := norm_pos_iff.1 ((abs_nonneg r).trans_lt hp)
  have h1 : p - q ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p - q) two_pos
  obtain ⟨σ, hσ, hσ'⟩ := hasSqrtOn_of_neg_mem_slitPlane
    (u := fun z : puncturedPlane P => ((z : ℂ) - p) / (p - q)) (Y := range (circle q r h))
    (by fun_prop) (by
      rintro _ ⟨w, rfl⟩
      have e : -((((circle q r h w : puncturedPlane P) : ℂ) - p) / (p - q)) =
          1 + r * w / (q - p) := by
        rw [← coe_circle_sub h w]
        field_simp
        ring
      rw [e]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rwa [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        div_lt_one ((abs_nonneg r).trans_lt hp)])
  refine ⟨fun z => c * σ z, continuousOn_const.mul hσ, fun z hz => ?_⟩
  rw [mul_pow, hσ' z hz, hc]
  field_simp

/-- A point of the plane has a positive distance from the other points of a finite set. -/
theorem exists_radius (P : Finset ℂ) (q : ℂ) : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ P, p ≠ q → r < ‖q - p‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (P.erase q).finite_toSet.isClosed.isOpen_compl q (by simp)
  refine ⟨ε / 2, half_pos hε, fun p hp hpq => ?_⟩
  by_contra hr
  have hpb : p ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    linarith
  exact hball hpb (by simp [hp, hpq])

variable (P)

/-- When `A + A⁻¹ = 1`, there are characters of the skein algebra that tell the small circles
around the punctures apart. -/
theorem exists_characters (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ (χ : P → PuncturedPlaneSkein P R A →ₐ[R] R) (a : P → PuncturedPlaneSkein P R A),
      ∀ p q, χ p (a q) = if p = q then -1 else 1 := by
  choose r hr hP using exists_radius P
  have h : ∀ (q : P) (w : Circle), (q : ℂ) + r q * w ∉ P := fun q w hw => by
    have e : ‖(q : ℂ) - (q + r q * w)‖ = r q := by
      rw [sub_add_cancel_left, norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr q)]
    refine (hP q _ hw ?_).ne' e
    simp [(hr q).ne']
  have hne : ∀ (p : P) (z : puncturedPlane P), (z : ℂ) - p ≠ 0 := fun p z hz =>
    z.2 (by rw [sub_eq_zero.1 hz]; exact p.2)
  let o := planeOrientation.restrictOpens (puncturedPlane P)
  refine ⟨fun p => Skein.SkeinAlgebra.sqrtSignChar o R A (fun z => (z : ℂ) - p) (by fun_prop)
      (hne p) hA,
    fun q => Skein.curveClass o R A (range (circle q (r q) (h q))), fun p q => ?_⟩
  rw [Skein.SkeinAlgebra.sqrtSignChar_curveClass_range o R A _ _ _ hA _
    (circle_injective (h q) (hr q).ne') (contMDiff_circle (h q))
    (mfderiv_circle_ne_zero (h q) (hr q).ne') fun _ => BoundarylessManifold.isInteriorPoint]
  split_ifs with hpq
  · subst hpq
    rw [Skein.pieceSign_of_not_hasSqrtOn (not_hasSqrtOn_circle (h p) (hr p).ne')]
    simp
  · rw [Skein.pieceSign_of_hasSqrtOn (hasSqrtOn_circle (h q) ?_)]
    · simp
    · rw [abs_of_pos (hr q)]
      exact hP q p p.2 fun e => hpq (Subtype.ext e)

end

end Published3.PuncturedPlaneSkein.Sanity
