/-
Tests for the angular velocity of a moving frame of three-space.
-/
import Canon.Lemmas.Links3.Manifold.AngularVelocity
import Canon.Published3.LieGroup.MaurerCartan.Sanity
import Canon.Published3.Manifold.AngularVelocity
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for the angular velocity of a moving frame

* A skew-symmetric endomorphism `a` of `ℝ³` is the cross product with its axial vector, the axial
  vector of the cross product with `w` is `w`, and the axial vector of a commutator is the cross
  product of the axial vectors.  A symmetric endomorphism has the axial vector zero.
* The components of the angular velocity of a moving orthonormal frame `f₀, f₁, f₂` are the inner
  products `⟪df₁, f₂⟫`, `⟪df₂, f₀⟫` and `⟪df₀, f₁⟫`, and a vector that is at rest in the frame moves
  by the cross product with the angular velocity.
* The angular velocity does not change when the moving frame is multiplied on the left by a
  constant.
* Examples: the frame `exp (t a)` has at all times the axial vector of `a` as angular velocity.  For
  the rotations about the third axis it is the third vector of the standard basis, also when
  the frame is turned by a constant rotation that moves this axis.
-/

namespace Published3.AngularVelocitySanity

open scoped Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

/-! ### The axial vector -/

variable {a b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- A skew-symmetric endomorphism is the cross product with its axial vector. -/
theorem apply_eq_cross (ha : ∀ v w, ⟪a v, w⟫ = -⟪v, a w⟫) (v : EuclideanSpace ℝ (Fin 3)) :
    a v = WithLp.toLp 2 ((axialVector a).ofLp ⨯₃ v.ofLp) :=
  apply_eq_cross_axialVector ha v

/-- The cross product with `w` has the axial vector `w`. -/
theorem axialVector_eq_of_cross {w : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), a v = WithLp.toLp 2 (w.ofLp ⨯₃ v.ofLp)) :
    axialVector a = w := by
  ext i
  fin_cases i
  · simp [axialVector, h, cross_apply]
    ring
  · simp [axialVector, h, cross_apply]
    ring
  · simp [axialVector, h, cross_apply]
    ring

/-- The axial vector of the commutator of two skew-symmetric endomorphisms is the cross product of
their axial vectors. -/
theorem axialVector_commutator (ha : ∀ v w, ⟪a v, w⟫ = -⟪v, a w⟫)
    (hb : ∀ v w, ⟪b v, w⟫ = -⟪v, b w⟫) :
    axialVector (a * b - b * a) =
      WithLp.toLp 2 ((axialVector a).ofLp ⨯₃ (axialVector b).ofLp) := by
  refine axialVector_eq_of_cross fun v => ?_
  show a (b v) - b (a v) = _
  rw [apply_eq_cross ha (b v), apply_eq_cross hb (a v), apply_eq_cross ha v, apply_eq_cross hb v,
    ← WithLp.toLp_sub]
  congr 1
  rw [leibniz_cross (axialVector a).ofLp, add_sub_cancel_right]

/-- A symmetric endomorphism has the axial vector zero. -/
theorem axialVector_eq_zero_of_symmetric (ha : ∀ v w, ⟪a v, w⟫ = ⟪v, a w⟫) :
    axialVector a = 0 := by
  have he : ∀ i j : Fin 3, a (EuclideanSpace.single j 1) i = a (EuclideanSpace.single i 1) j := by
    intro i j
    have h := ha (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  ext i
  fin_cases i
  · simp [axialVector, he 1 2]
  · simp [axialVector, he 2 0]
  · simp [axialVector, he 0 1]

/-! ### The angular velocity -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {g : M → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ} {x : M}

/-- The components of the angular velocity of a moving orthonormal frame `f₀, f₁, f₂` are
`⟪df₁, f₂⟫`, `⟪df₂, f₀⟫` and `⟪df₀, f₁⟫`. -/
theorem angularVelocity_inner (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (ho : ∀ y w w', ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) :
    angularVelocity J g x v =
      (let f : Fin 3 → M → EuclideanSpace ℝ (Fin 3) := fun i y =>
        (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single i 1)
      !₂[⟪mvfderiv J (f 1) x v, f 2 x⟫, ⟪mvfderiv J (f 2) x v, f 0 x⟫,
        ⟪mvfderiv J (f 0) x v, f 1 x⟫]) :=
  angularVelocity_eq_inner hg ho v

/-- A vector `g w` at rest in the moving orthonormal frame has the derivative `g (ω × w)`, with `ω`
the angular velocity. -/
theorem mvfderiv_frame (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (ho : ∀ y w w', ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) (w : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv J (fun y =>
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w) x v =
      (g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ((angularVelocity J g x v).ofLp ⨯₃ w.ofLp)) :=
  mvfderiv_frame_apply_eq_cross hg ho v w

/-- The angular velocity does not change when the moving frame is multiplied on the left by a
constant. -/
theorem angularVelocity_const_mul
    (c : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ) (hg : MDifferentiableAt J
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x) (v : TangentSpace J x) :
    angularVelocity J (fun y => c * g y) x v = angularVelocity J g x v := by
  rw [angularVelocity, MaurerCartanSanity.pullbackMaurerCartan_const_mul c hg, angularVelocity]

/-! ### Examples -/

/-- The endomorphism `v ↦ (-v₁, v₀, 0)`, the cross product with the third vector of the standard
basis. -/
def crossThird : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun v := !₂[-v 1, v 0, 0]
      map_add' v w := by ext i; fin_cases i <;> simp; ring
      map_smul' c v := by ext i; fin_cases i <;> simp }

/-- The axial vector of this endomorphism is the third vector of the standard basis. -/
theorem axialVector_crossThird : axialVector crossThird = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i
  · simp [axialVector, crossThird]
  · simp [axialVector, crossThird]
  · simp [axialVector, crossThird]
    norm_num

/-- The moving frame `exp (t a)` on the line. -/
def expFrame (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  let := NormedAlgebra.restrictScalars ℚ ℝ
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  (NormedSpace.isUnit_exp (t • a)).unit

/-- The moving frame `exp (t a)` is differentiable. -/
theorem mdifferentiableAt_expFrame (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (expFrame a) t := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 1
      (expFrame a) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_iff_contDiff.2
      ((contDiff_iff_contDiffAt.2 fun b => (NormedSpace.exp_analytic (𝕂 := ℝ) b).contDiffAt).comp
        (contDiff_id.smul (contDiff_const (c := a)))))
  exact h.mdifferentiableAt one_ne_zero

/-- The moving frame `exp (t a)` has at all times the axial vector of `a` as angular velocity. -/
theorem angularVelocity_expFrame (t : ℝ) :
    angularVelocity 𝓘(ℝ, ℝ) (expFrame a) t (1 : ℝ) = axialVector a := by
  have hd : fderiv ℝ (fun s : ℝ => NormedSpace.exp (s • a)) t 1 = NormedSpace.exp (t • a) * a :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) a t).deriv
  refine congrArg axialVector ((pullbackMaurerCartan_units_apply
    (mdifferentiableAt_expFrame t) (1 : ℝ)).trans ?_)
  refine (congrArg (fun r => (((expFrame a t)⁻¹ :
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * r) ?_).trans
        (Units.inv_mul_cancel_left (expFrame a t) a)
  exact (congrArg (fun T : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) => T 1)
    mfderiv_eq_fderiv).trans hd

/-- The rotation that permutes the vectors of the standard basis cyclically. -/
def cyclicTurn : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toContinuousLinearEquiv.toUnit

/-- The components are those in the moving frame: for the frame `exp (t a)` of the rotations about
the third axis, turned by a constant rotation that takes this axis to the first one, the angular
velocity is still the third vector of the standard basis. -/
theorem angularVelocity_cyclicTurn_mul (t : ℝ) :
    angularVelocity 𝓘(ℝ, ℝ) (fun s => cyclicTurn * expFrame crossThird s) t (1 : ℝ) =
      EuclideanSpace.single 2 1 :=
  ((angularVelocity_const_mul cyclicTurn (mdifferentiableAt_expFrame t) (1 : ℝ)).trans
    (angularVelocity_expFrame t)).trans axialVector_crossThird

end

end Published3.AngularVelocitySanity
