/-
Spheres with two ends and further holes, and the flat torus with the same holes.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Holes in a strip

Discs in the strip `0 < x < R` of the plane, apart from one another and from their translates by
the imaginary unit, are holes of a sphere and, for `R = 1`, of the flat torus.  The sphere has two
ends besides: the exponential `ζ ↦ exp (2πζ)` carries the strip to the part of the Riemann sphere
between them.

## Main definitions

* `StatementNotions.HoledTorus.Holes R ι`: the discs.
* `StatementNotions.HoledTorus.annulus`: the sphere with the two ends and the holes.
* `StatementNotions.HoledTorus.torus`: the torus with the holes.
-/

open Set Function Metric Topology OnePoint
open scoped Manifold
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus FurtherTheory.SMoveTorus

noncomputable section

namespace StatementNotions.HoledTorus

/-- Discs in the strip `0 < x < R`, apart from one another and from the translates by integral
multiples of the imaginary unit. -/
structure Holes (R : ℝ) (ι : Type) where
  /-- The strip is not empty. -/
  pos : 0 < R
  /-- The parametrised discs. -/
  disc : ι → ℂ → ℂ
  /-- They are continuous. -/
  continuousOn_disc : ∀ i, ContinuousOn (disc i) (closedBall 0 1)
  /-- They preserve orientation. -/
  preserves_disc : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, IsOrientationPreservingAt (disc i) z
  /-- They lie in the strip. -/
  mem_strip : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (disc i z).re ∈ Ioo 0 R
  /-- They are apart, with all translates. -/
  apart : ∀ i j, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ n : ℤ,
    disc i z = disc j w + n * Complex.I → i = j ∧ z = w

variable {R R' : ℝ} {ι ι' : Type}

/-- Holes in two strips side by side. -/
def Holes.append (H : Holes R ι) (H' : Holes R' ι') {S : ℝ} (h : R + R' = S) :
    Holes S (ι ⊕ ι') where
  pos := h ▸ add_pos H.pos H'.pos
  disc := Sum.elim H.disc fun i z => H'.disc i z + R
  continuousOn_disc := Sum.rec H.continuousOn_disc fun i =>
    (H'.continuousOn_disc i).add continuousOn_const
  preserves_disc := Sum.rec H.preserves_disc fun i z hz =>
    (isOrientationPreservingAt_add_right (R : ℂ) _).comp (H'.preserves_disc i z hz)
  mem_strip := by
    rintro (i | i) z hz
    · exact ⟨(H.mem_strip i z hz).1, (H.mem_strip i z hz).2.trans (by linarith [H'.pos])⟩
    · have hi := H'.mem_strip i z hz
      simp only [Sum.elim_inr, Complex.add_re, Complex.ofReal_re]
      exact ⟨add_pos hi.1 H.pos, by linarith [hi.2]⟩
  apart := by
    have key : ∀ i j, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ n : ℤ,
        H.disc i z ≠ H'.disc j w + R + n * Complex.I := fun i j z hz w hw n e => by
      have hre := congrArg Complex.re e
      simp at hre
      linarith [(H.mem_strip i z hz).2, (H'.mem_strip j w hw).1]
    rintro (i | i) (j | j) z hz w hw n e
    · obtain ⟨rfl, h'⟩ := H.apart i j z hz w hw n e
      exact ⟨rfl, h'⟩
    · exact absurd e (key i j z hz w hw n)
    · refine absurd ?_ (key j i w hw z hz (-n))
      simp only [Sum.elim_inr, Sum.elim_inl] at e
      rw [e]
      push_cast
      ring
    · simp only [Sum.elim_inr] at e
      obtain ⟨rfl, h'⟩ := H'.apart i j z hz w hw n (by linear_combination e)
      exact ⟨rfl, h'⟩

/-- One round hole of radius `1 / 10` in the strip `0 < x < 1 / 2`, about the point of height `y`
in its middle, with the parameter turned by `u`. -/
def roundHole (y : ℝ) (u : Circle) : Holes (1 / 2) Unit where
  pos := by norm_num
  disc _ z := 1 / 4 + y * Complex.I + u * z / 10
  continuousOn_disc _ := Continuous.continuousOn (by fun_prop)
  preserves_disc _ z _ := (BordismPresentation.GenusZero.isOrientationPreservingAt_affine
    (div_ne_zero u.coe_ne_zero (by norm_num : (10 : ℂ) ≠ 0)) (1 / 4 + y * Complex.I) z).congr
      (Filter.Eventually.of_forall fun w => by ring)
  mem_strip _ z hz := by
    have h := abs_le.1 ((Complex.abs_re_le_norm (u * z)).trans_eq
      (by rw [norm_mul, Circle.norm_coe, one_mul]))
    rw [mem_closedBall_zero_iff] at hz
    have e : (1 / 4 + y * Complex.I + u * z / 10 : ℂ).re = 1 / 4 + (u * z : ℂ).re / 10 := by
      rw [show (u * z / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) * (u * z) by push_cast; ring]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]
      norm_num
      ring
    rw [e]
    constructor <;> linarith [h.1, h.2]
  apart _ _ z hz w hw n e := by
    refine ⟨rfl, ?_⟩
    rw [mem_closedBall_zero_iff] at hz hw
    have e' : (u * (z - w) / 10 : ℂ) = n * Complex.I := by linear_combination e
    have hn := congrArg norm e'
    rw [norm_div, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I, Complex.norm_intCast,
      one_mul, mul_one, Complex.norm_ofNat] at hn
    have hlt : |(n : ℝ)| < 1 := by
      rw [← hn]
      linarith [norm_sub_le z w]
    obtain rfl : n = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hlt
    simpa [sub_eq_zero] using e'

/-! ### The exponential -/

/-- The exponential of the plane onto the punctured plane, of period the imaginary unit. -/
def expPoint (ζ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * ζ)

theorem norm_expPoint (ζ : ℂ) : ‖expPoint ζ‖ = Real.exp (2 * Real.pi * ζ.re) := by
  rw [expPoint, Complex.norm_exp]
  congr 1
  simp

theorem continuous_expPoint : Continuous expPoint :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_id)

theorem expPoint_eq_iff {ζ ξ : ℂ} : expPoint ζ = expPoint ξ ↔ ∃ n : ℤ, ζ = ξ + n * Complex.I := by
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine Complex.exp_eq_exp_iff_exists_int.trans (exists_congr fun n => ?_)
  rw [← mul_right_inj' h2 (b := ζ)]
  constructor <;> intro h <;> rw [h] <;> ring

theorem isOrientationPreservingAt_expPoint (ζ : ℂ) : IsOrientationPreservingAt expPoint ζ := by
  have h : HasDerivAt expPoint (Complex.exp (2 * Real.pi * ζ) * (2 * Real.pi * 1)) ζ :=
    ((hasDerivAt_id ζ).const_mul (2 * Real.pi : ℂ)).cexp
  refine Complex.isOrientationPreservingAt_of_hasDerivAt h (mul_ne_zero (Complex.exp_ne_zero _) ?_)
    (Filter.Eventually.of_forall fun _ => continuous_expPoint.continuousAt)
  rw [mul_one]
  exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero

theorem isOrientationPreservingAt_sub_half (ζ : ℂ) :
    IsOrientationPreservingAt (fun ξ : ℂ => ξ - 1 / 2) ζ :=
  (BordismPresentation.GenusZero.isOrientationPreservingAt_affine one_ne_zero (-(1 / 2)) ζ).congr
    (Filter.Eventually.of_forall fun ξ => by ring)

/-! ### The sphere -/

/-- The inversion of a finite point of the sphere is another finite point exactly when the
coordinates are inverse. -/
theorem invert_model_eq_iff {a b : ℂ} :
    StereoSphere.invert (StereoSphere.model (a : OnePoint ℂ)) =
      StereoSphere.model (b : OnePoint ℂ) ↔ a * b = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
    exact absurd (StereoSphere.model.injective (StereoSphere.invert_model_zero.symm.trans h))
      (OnePoint.infty_ne_coe b)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← OnePoint.coe_injective
        (StereoSphere.model.injective ((StereoSphere.invert_model ha).symm.trans h))]
      exact mul_inv_cancel₀ ha
    · rw [eq_inv_of_mul_eq_one_right h]
      exact StereoSphere.invert_model ha

/-- The discs of the sphere: the unit disc at the left end, the disc about infinity at the right
end, parametrised by `z ↦ -exp (2πR) / z`, and the images of the holes. -/
def annulusDisc (H : Holes R ι) : Bool ⊕ ι → ℂ → StereoSphere.S2
  | .inl false, z => StereoSphere.model (z : OnePoint ℂ)
  | .inl true, z => StereoSphere.invert
      (StereoSphere.model ((-Real.exp (-(2 * Real.pi * R)) * z : ℂ) : OnePoint ℂ))
  | .inr i, z => StereoSphere.model (expPoint (H.disc i z) : OnePoint ℂ)

variable (H : Holes R ι)

/-- The finite points of the discs. -/
theorem norm_expPoint_disc_mem (i : ι) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖expPoint (H.disc i z)‖ ∈ Ioo 1 (Real.exp (2 * Real.pi * R)) := by
  obtain ⟨h0, h1⟩ := H.mem_strip i z hz
  rw [norm_expPoint]
  refine ⟨Real.one_lt_exp_iff.2 (by positivity), Real.exp_lt_exp.2 ?_⟩
  gcongr

theorem continuousOn_annulusDisc (k : Bool ⊕ ι) :
    ContinuousOn (annulusDisc H k) (closedBall 0 1) := by
  have h : Continuous fun z : ℂ => StereoSphere.model (z : OnePoint ℂ) :=
    StereoSphere.model.continuous.comp OnePoint.continuous_coe
  rcases k with (_ | _) | i
  · exact h.continuousOn
  · exact (StereoSphere.invert.continuous.comp
      (h.comp (continuous_const.mul continuous_id))).continuousOn
  · exact h.comp_continuousOn (continuous_expPoint.comp_continuousOn (H.continuousOn_disc i))

/-- A point of the disc at the right end has no coordinate, or one of norm at least
`exp (2πR)`. -/
theorem exp_le_norm_of_right {v u : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1)
    (h : annulusDisc H (.inl true) v = StereoSphere.model (u : OnePoint ℂ)) :
    Real.exp (2 * Real.pi * R) ≤ ‖u‖ := by
  have hn := congrArg norm (invert_model_eq_iff.1 h)
  have he := Real.exp_pos (2 * Real.pi * R)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_one, Real.exp_neg] at hn
  rw [mem_closedBall_zero_iff] at hv
  field_simp at hn
  rw [← hn]
  exact mul_le_of_le_one_left (norm_nonneg u) hv

/-- The discs are injective and apart. -/
theorem annulusDisc_apart {k l : Bool ⊕ ι} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : annulusDisc H k z = annulusDisc H l w) :
    k = l ∧ z = w := by
  have hR : 1 < Real.exp (2 * Real.pi * R) := Real.one_lt_exp_iff.2 (by have := H.pos; positivity)
  have hcoe : ∀ {a b : ℂ}, StereoSphere.model (a : OnePoint ℂ) =
      StereoSphere.model (b : OnePoint ℂ) → a = b := fun e =>
    OnePoint.coe_injective (StereoSphere.model.injective e)
  have hz' := mem_closedBall_zero_iff.1 hz
  have hw' := mem_closedBall_zero_iff.1 hw
  rcases k with (_ | _) | i <;> rcases l with (_ | _) | j
  · exact ⟨rfl, hcoe h⟩
  · exact absurd (exp_le_norm_of_right H hw h.symm) (by linarith)
  · have := (norm_expPoint_disc_mem H j hw).1
    rw [← hcoe h] at this
    linarith
  · exact absurd (exp_le_norm_of_right H hz h) (by linarith)
  · refine ⟨rfl, mul_left_cancel₀ ?_ (hcoe (StereoSphere.invert.injective h))⟩
    exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  · exact absurd (exp_le_norm_of_right H hz h) (not_le.2 (norm_expPoint_disc_mem H j hw).2)
  · have := (norm_expPoint_disc_mem H i hz).1
    rw [hcoe h] at this
    linarith
  · exact absurd (exp_le_norm_of_right H hw h.symm) (not_le.2 (norm_expPoint_disc_mem H i hz).2)
  · obtain ⟨n, hn⟩ := expPoint_eq_iff.1 (hcoe h)
    obtain ⟨rfl, e⟩ := H.apart i j z hz w hw n hn
    exact ⟨rfl, e⟩

/-- The discs preserve orientation. -/
theorem preserves_annulusDisc (k : Bool ⊕ ι) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation
      (annulusDisc H k) z := by
  rcases k with (_ | _) | i
  · exact StereoSphere.preservesOrientationAt_model z
  · refine Surface.PreservesOrientationAt.comp_homeomorph
      (φ := fun z : ℂ => StereoSphere.model ((-Real.exp (-(2 * Real.pi * R)) * z : ℂ) : OnePoint ℂ))
      ((StereoSphere.preservesOrientationAt_model _).comp_right
        (g := fun z : ℂ => -Real.exp (-(2 * Real.pi * R)) * z) ?_) ?_
        StereoSphere.preserves_invert
    · exact (BordismPresentation.GenusZero.isOrientationPreservingAt_affine (neg_ne_zero.2
        (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))) 0 z).congr
          (Filter.Eventually.of_forall fun w => add_zero _)
    · exact (StereoSphere.model.continuous.comp (OnePoint.continuous_coe.comp
        (continuous_const.mul continuous_id))).continuousAt
  · exact (StereoSphere.preservesOrientationAt_model _).comp_right
      (g := fun z => expPoint (H.disc i z))
      ((isOrientationPreservingAt_expPoint _).comp (H.preserves_disc i z hz))

/-- **The sphere with two ends and the holes.** -/
abbrev annulus [Finite ι] : ParametrizedSurface where
  toExtendedSurface := StereoSphere.extended
  index := Bool ⊕ ι
  disc := annulusDisc H
  continuousOn_disc := continuousOn_annulusDisc H
  injOn_disc _ _ hz _ hw h := (annulusDisc_apart H hz hw h).2
  disjoint_disc _ _ hkl := disjoint_left.2 fun _ ⟨_, hz, e⟩ ⟨_, hw, e'⟩ =>
    hkl (annulusDisc_apart H hz hw (e.trans e'.symm)).1
  preserves_disc k _ hz := preserves_annulusDisc H k hz

/-! ### The torus -/

/-- The discs of the torus. -/
def torusDisc (H : Holes 1 ι) (i : ι) (z : ℂ) : Manifold.FlatTorus 2 :=
  torusPoint (H.disc i z - 1 / 2)

/-- The discs are injective and apart. -/
theorem torusDisc_apart (H : Holes 1 ι) {i j : ι} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : torusDisc H i z = torusDisc H j w) : i = j ∧ z = w := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  have hi := H.mem_strip i z hz
  have hj := H.mem_strip j w hw
  simp only [Complex.sub_re, sub_sub_sub_cancel_right, Complex.sub_im] at hm hn
  obtain rfl : m = 0 := by
    have h1 : (m : ℝ) < 1 := by linarith [hi.1, hj.2]
    have h2 : (-1 : ℝ) < m := by linarith [hi.2, hj.1]
    norm_cast at h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  refine H.apart i j z hz w hw (-n) (Complex.ext ?_ ?_)
  · simp
    push_cast at hm
    linarith
  · simp
    linarith

/-- **The flat torus with the holes**, with the line of the first winding class. -/
abbrev torus [Finite ι] (H : Holes 1 ι) : ParametrizedSurface where
  toExtendedSurface := oneHoled.toExtendedSurface
  index := ι
  disc := torusDisc H
  continuousOn_disc i := continuous_torusPoint.comp_continuousOn
    ((H.continuousOn_disc i).sub continuousOn_const)
  injOn_disc _ _ hz _ hw h := (torusDisc_apart H hz hw h).2
  disjoint_disc _ _ hij := disjoint_left.2 fun _ ⟨_, hz, e⟩ ⟨_, hw, e'⟩ =>
    hij (torusDisc_apart H hz hw (e.trans e'.symm)).1
  preserves_disc i z hz := (preservesOrientationAt_torusPoint _).comp_right
    (g := fun z => H.disc i z - 1 / 2)
    ((isOrientationPreservingAt_sub_half _).comp (H.preserves_disc i z hz))

end StatementNotions.HoledTorus

end
