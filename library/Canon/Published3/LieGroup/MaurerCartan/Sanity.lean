/-
Tests for the Maurer–Cartan forms along a map and the three-form `Tr (g⁻¹ dg)³`.
-/
import Canon.Gauge.LieGaugeTransform
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Links3.LieGroup.MaurerCartan
import Canon.FurtherNotions.MaurerCartan
import Canon.Published3.LieGroup.MaurerCartan

/-!
# Tests for the Maurer–Cartan forms along a map

* The forms are the Maurer–Cartan forms of the group on the derivative of the map.
* The form `g⁻¹ dg` is the gauge transform of the zero connection by `g`.  It is zero for a constant
  map, and the same for `g` and for its left translate by an element of the group; the form
  `dg g⁻¹` is the same for `g` and for its right translates, and is minus the form `g⁻¹ dg` of the
  inverse map.
* For maps to the units of an algebra the forms are the products `g⁻¹ · dg` and `dg · g⁻¹` of the
  algebra.
* Examples: for the exponential of the line it is `dx`; at the origin of the plane, for the
  map `(s, t) ↦ 1 + i + s j + t k` to the quaternions, the two forms are different.
* The three-form of a map to a Lie group with a smooth representation is `24π²` times the pull-back
  of the Wess–Zumino three-form of the group.  For the unit quaternions with the trace of complex
  `2 × 2` matrices it is `-12` times the volume form of the sphere, which has volume `2π²`.
* The three-form is zero for maps to the units of a commutative algebra, and changes its sign
  when `g` is replaced by the inverse map.
-/

namespace Published3.MaurerCartanSanity

open scoped Manifold ContDiff Real Quaternion

universe u

noncomputable section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The forms `g⁻¹ dg` and `dg g⁻¹` are the values of the Maurer–Cartan forms of the group on the
derivative of `g`. -/
theorem pullbackMaurerCartan_eq_leftForm (g : M → G) (x : M) (v : TangentSpace J x) :
    pullbackMaurerCartan J I g x ![v] =
        FurtherNotions.MaurerCartan.leftForm (g x) (mfderiv J I g x v) ∧
      pullbackRightMaurerCartan J I g x ![v] =
        FurtherNotions.MaurerCartan.rightForm (g x) (mfderiv J I g x v) :=
  ⟨rfl, rfl⟩

/-- The form `g⁻¹ dg` is the gauge transform of the zero connection. -/
theorem pullbackMaurerCartan_eq_gaugeTransform [IsManifold J ∞ M] (g : C^∞⟮J, M; I, G⟯) (x : M)
    (v : TangentSpace J x) :
    pullbackMaurerCartan J I g x ![v] = LieGroup.gaugeTransform I J 0 g x v := by
  have h : (mfderiv I I (fun h : G => (g x)⁻¹ * h * g x) 1 (0 : E) : E) = 0 := map_zero _
  have h2 : ∀ a b : E, a = 0 → b = a + b := fun a b ha => by rw [ha, zero_add]
  exact h2 _ _ h

omit [LieGroup I ∞ G] in
/-- The form `g⁻¹ dg` of a constant map is zero. -/
theorem pullbackMaurerCartan_const (a : G) (x : M) :
    pullbackMaurerCartan J I (fun _ : M => a) x = 0 := by
  ext v
  show (mfderiv I I (fun h : G => a⁻¹ * h) a (mfderiv J I (fun _ : M => a) x (v 0)) : E) = 0
  rw [mfderiv_const]
  exact map_zero _

/-- The form `g⁻¹ dg` does not change when `g` is translated on the left by an element of the
group. -/
theorem pullbackMaurerCartan_const_mul (a : G) {g : M → G} {x : M}
    (hg : MDifferentiableAt J I g x) :
    pullbackMaurerCartan J I (fun y => a * g y) x = pullbackMaurerCartan J I g x := by
  ext v
  have h1 : mfderiv J I (fun y => a * g y) x =
      (mfderiv I I (fun h : G => a * h) (g x)).comp (mfderiv J I g x) :=
    mfderiv_comp (g := fun h : G => a * h) x (LieGroup.mdifferentiableAt_const_mul a (g x)) hg
  have h2 : (fun h : G => (g x)⁻¹ * h) = (fun h : G => (a * g x)⁻¹ * h) ∘ fun h : G => a * h := by
    funext h
    simp [mul_assoc]
  have h3 : mfderiv I I (fun h : G => (g x)⁻¹ * h) (g x) =
      (mfderiv I I (fun h : G => (a * g x)⁻¹ * h) (a * g x)).comp
        (mfderiv I I (fun h : G => a * h) (g x)) := by
    rw [h2]
    exact mfderiv_comp (g x) (LieGroup.mdifferentiableAt_const_mul _ _)
      (LieGroup.mdifferentiableAt_const_mul a (g x))
  show (mfderiv I I (fun h : G => (a * g x)⁻¹ * h) (a * g x)
      (mfderiv J I (fun y => a * g y) x (v 0)) : E) =
    mfderiv I I (fun h : G => (g x)⁻¹ * h) (g x) (mfderiv J I g x (v 0))
  rw [h1, h3]
  rfl

/-- The form `dg g⁻¹` is minus the form `g⁻¹ dg` of the inverse map. -/
theorem pullbackRightMaurerCartan_eq_neg {g : M → G} {x : M} (hg : MDifferentiableAt J I g x) :
    pullbackRightMaurerCartan J I g x = -pullbackMaurerCartan J I (fun y => (g y)⁻¹) x := by
  ext v
  have hi : MDifferentiableAt J I (fun y => (g y)⁻¹) x :=
    ((contMDiff_inv I ∞ (g x)).mdifferentiableAt (by simp)).comp x hg
  have h := LieGroup.mfderiv_mul_apply hg hi (v 0)
  have hc : (fun y => g y * (g y)⁻¹) = fun _ : M => (1 : G) := funext fun y => mul_inv_cancel (g y)
  rw [hc, mfderiv_const] at h
  have h' : (0 : E) = (mfderiv I I (fun a : G => a * (g x)⁻¹) (g x) (mfderiv J I g x (v 0)) : E) +
      (mfderiv I I (fun b : G => g x * b) (g x)⁻¹ (mfderiv J I (fun y => (g y)⁻¹) x (v 0)) : E) := h
  have h2 : (mfderiv I I (fun b : G => g x * b) (g x)⁻¹
      (mfderiv J I (fun y => (g y)⁻¹) x (v 0)) : E) =
        pullbackMaurerCartan J I (fun y => (g y)⁻¹) x v := by
    show _ = (mfderiv I I (fun b : G => ((g x)⁻¹)⁻¹ * b) (g x)⁻¹
      (mfderiv J I (fun y => (g y)⁻¹) x (v 0)) : E)
    rw [inv_inv]
  rw [h2] at h'
  exact eq_neg_of_add_eq_zero_left h'.symm

/-- The form `dg g⁻¹` does not change when `g` is translated on the right by an element of the
group. -/
theorem pullbackRightMaurerCartan_mul_const (a : G) {g : M → G} {x : M}
    (hg : MDifferentiableAt J I g x) :
    pullbackRightMaurerCartan J I (fun y => g y * a) x = pullbackRightMaurerCartan J I g x := by
  have hi : MDifferentiableAt J I (fun y => (g y)⁻¹) x :=
    ((contMDiff_inv I ∞ (g x)).mdifferentiableAt (by simp)).comp x hg
  have hga : MDifferentiableAt J I (fun y => g y * a) x :=
    (LieGroup.mdifferentiableAt_mul_const a (g x)).comp x hg
  rw [pullbackRightMaurerCartan_eq_neg hga, pullbackRightMaurerCartan_eq_neg hg,
    ← pullbackMaurerCartan_const_mul a⁻¹ hi]
  simp only [mul_inv_rev]

/-- For a map to the units of an algebra, a group of matrices for instance, the form `g⁻¹ dg` is
the product in the algebra of `g⁻¹` and the derivative of `g`. -/
theorem pullbackMaurerCartan_units {R : Type u} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : M → Rˣ} {x : M} (hg : MDifferentiableAt J 𝓘(ℝ, R) g x)
    (v : TangentSpace J x) : pullbackMaurerCartan J 𝓘(ℝ, R) g x ![v] =
      (((g x)⁻¹ : Rˣ) : R) * mvfderiv J (fun y => (g y : R)) x v :=
  pullbackMaurerCartan_units_apply hg v

/-- For a map to the units of an algebra the form `dg g⁻¹` is the product in the algebra of the
derivative of `g` and `g⁻¹`. -/
theorem pullbackRightMaurerCartan_units {R : Type u} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : M → Rˣ} {x : M} (hg : MDifferentiableAt J 𝓘(ℝ, R) g x)
    (v : TangentSpace J x) : pullbackRightMaurerCartan J 𝓘(ℝ, R) g x ![v] =
      mvfderiv J (fun y => (g y : R)) x v * (((g x)⁻¹ : Rˣ) : R) :=
  pullbackRightMaurerCartan_units_apply hg v

/-- For the exponential as a map of the line to `ℝˣ`, the form `g⁻¹ dg` is `dx`. -/
theorem pullbackMaurerCartan_exp (x v : ℝ) :
    pullbackMaurerCartan 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) LieGroup.expUnits x ![v] = v := by
  refine (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (LieGroup.expUnits x)⁻¹ (LieGroup.expUnits x)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) LieGroup.expUnits x v)).trans ?_
  refine (congrArg (fun r : ℝ => (((LieGroup.expUnits x)⁻¹ : ℝˣ) : ℝ) * r)
    (LieGroup.mfderiv_expUnits x v)).trans ?_
  rw [LieGroup.expUnits_inv_val, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero x), one_mul]

open LieGroup Quaternion in
/-- At the origin of the plane, the map `(s, t) ↦ 1 + i + s j + t k` to the non-zero quaternions has
`g⁻¹ dg (a, b) = (1 - i) (a j + b k) / 2`. -/
theorem pullbackMaurerCartan_quaternionPlane (a b : ℝ) :
    pullbackMaurerCartan 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlane 0 ![(a, b)] =
      ofFour 0 0 ((a + b) / 2) ((b - a) / 2) := by
  have h : ofFour (1 / 2) (-1 / 2) 0 0 * ofFour 0 0 a b =
      ofFour 0 0 ((a + b) / 2) ((b - a) / 2) := by
    ext <;> simp <;> ring
  exact (mfderiv_inv_mul_quaternionPlane (a, b)).trans h

open LieGroup Quaternion in
/-- For the same map `dg g⁻¹ (a, b) = (a j + b k) (1 - i) / 2`: the two forms are different. -/
theorem pullbackRightMaurerCartan_quaternionPlane (a b : ℝ) :
    pullbackRightMaurerCartan 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlane 0 ![(a, b)] =
      ofFour 0 0 ((a - b) / 2) ((a + b) / 2) := by
  have h : ofFour 0 0 a b * ofFour (1 / 2) (-1 / 2) 0 0 =
      ofFour 0 0 ((a - b) / 2) ((a + b) / 2) := by
    ext <;> simp <;> ring
  exact (mfderiv_mul_inv_quaternionPlane (a, b)).trans h

/-! ### The three-form -/

variable {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The three-form of a map to the units of a commutative algebra is zero. -/
theorem traceCubeForm_eq_zero_of_comm (hR : ∀ a b : R, a * b = b * a) (tr : R →L[ℝ] F)
    (g : M → Rˣ) (x : M) (u v w : TangentSpace J x) : traceCubeForm J tr g x ![u, v, w] = 0 := by
  rw [traceCubeForm_apply_of_trace fun a b => by rw [hR]]
  show (3 : ℝ) • tr (_ * (_ - _)) = 0
  rw [hR (pullbackMaurerCartan J 𝓘(ℝ, R) g x ![v]), sub_self, mul_zero, map_zero, smul_zero]

open Quaternion in
/-- For the group of non-zero quaternions, with the real part `q ↦ ⟪1, q⟫` as trace, the three-form
has at the identity the value `6 · Re (i j k) = -6` on the imaginary units `i, j, k`. -/
theorem traceCubeForm_quaternion_one :
    traceCubeForm 𝓘(ℝ, ℍ[ℝ]) (innerSL ℝ (1 : ℍ[ℝ])) (id : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ) 1
      ![ofFour 0 1 0 0, ofFour 0 0 1 0, ofFour 0 0 0 1] = -6 := by
  have h : ∀ q : ℍ[ℝ],
      pullbackMaurerCartan 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (id : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ) 1 ![q] = q := by
    intro q
    have h1 : (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : (ℍ[ℝ])ˣ => 1⁻¹ * h) 1 q : ℍ[ℝ]) = q :=
      (Units.mfderiv_mul_left_apply (𝕜 := ℝ) 1⁻¹ 1 q).trans (by
        rw [inv_one, Units.val_one]
        exact one_mul q)
    have h2 : mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (id : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ) 1 =
        ContinuousLinearMap.id ℝ _ := mfderiv_id
    show (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : (ℍ[ℝ])ˣ => 1⁻¹ * h) 1
      (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (id : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ) 1 q) : ℍ[ℝ]) = q
    rw [h2]
    exact h1
  refine (traceCubeForm_apply (J := 𝓘(ℝ, ℍ[ℝ])) (innerSL ℝ (1 : ℍ[ℝ]))
    (id : (ℍ[ℝ])ˣ → (ℍ[ℝ])ˣ) 1 (ofFour 0 1 0 0) (ofFour 0 0 1 0) (ofFour 0 0 0 1)).trans ?_
  simp only [h, innerSL_apply_apply, Quaternion.inner_def]
  simp
  norm_num

/-- For an algebra with a trace, the three-form changes its sign when the map is replaced by the
inverse map. -/
theorem traceCubeForm_inv {tr : R →L[ℝ] F} (htr : ∀ a b, tr (a * b) = tr (b * a)) {g : M → Rˣ}
    {x : M} (hg : MDifferentiableAt J 𝓘(ℝ, R) g x) (u v w : TangentSpace J x) :
    traceCubeForm J tr (fun y => (g y)⁻¹) x ![u, v, w] = -traceCubeForm J tr g x ![u, v, w] := by
  have h : ∀ y : TangentSpace J x, pullbackMaurerCartan J 𝓘(ℝ, R) (fun y => (g y)⁻¹) x ![y] =
      -((g x : R) * pullbackMaurerCartan J 𝓘(ℝ, R) g x ![y] * (((g x)⁻¹ : Rˣ) : R)) := by
    intro y
    have h1 : pullbackRightMaurerCartan J 𝓘(ℝ, R) g x ![y] =
        -pullbackMaurerCartan J 𝓘(ℝ, R) (fun y => (g y)⁻¹) x ![y] :=
      congrArg (fun T : TangentSpace J x [⋀^Fin 1]→L[ℝ] R => T ![y])
        (pullbackRightMaurerCartan_eq_neg hg)
    rw [pullbackRightMaurerCartan_units_apply hg] at h1
    rw [pullbackMaurerCartan_units_apply hg, Units.mul_inv_cancel_left, h1, neg_neg]
  rw [traceCubeForm_apply_of_trace htr, traceCubeForm_apply_of_trace htr]
  simp only [h]
  set a := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![u]
  set b := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![v]
  set c := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![w]
  have key : -((g x : R) * a * (((g x)⁻¹ : Rˣ) : R)) *
      (-((g x : R) * b * (((g x)⁻¹ : Rˣ) : R)) * -((g x : R) * c * (((g x)⁻¹ : Rˣ) : R)) -
        -((g x : R) * c * (((g x)⁻¹ : Rˣ) : R)) * -((g x : R) * b * (((g x)⁻¹ : Rˣ) : R))) =
      -((g x : R) * (a * (b * c - c * b)) * (((g x)⁻¹ : Rˣ) : R)) := by
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc, Units.inv_mul_cancel_left, mul_sub, sub_mul]
    abel
  rw [key, map_neg, htr, Units.inv_mul_cancel_left, smul_neg]

/-- **The Wess–Zumino three-form.**  Let `f` be a smooth representation of the Lie group `G` in an
algebra with a trace `τ`.  The three-form of `f ∘ g`, for a map `g` to `G`, is `24π²` times the
pull-back by `g` of the Wess–Zumino three-form of the trace form of `f`. -/
theorem traceCubeForm_eq_pullback_wessZuminoThreeForm [FiniteDimensional ℝ E]
    [BoundarylessManifold I G] (f : G →* R) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (τ : R →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {g : M → G} {x : M} (hg : MDifferentiableAt J I g x)
    (u v w : TangentSpace J x) :
    traceCubeForm J τ (fun y => f.toHomUnits (g y)) x ![u, v, w] = 24 * π ^ 2 *
      Manifold.pullback J I g (LieGroup.pullbackTraceForm I f hf τ hτ).wessZuminoThreeForm x
        ![u, v, w] := by
  have hfu : ContMDiff I 𝓘(ℝ, R) ∞ f.toHomUnits :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hf
  have hu : MDifferentiableAt J 𝓘(ℝ, R) (fun y => f.toHomUnits (g y)) x :=
    ((hfu (g x)).mdifferentiableAt (by simp)).comp x hg
  have hθ : ∀ y : TangentSpace J x, pullbackMaurerCartan J 𝓘(ℝ, R) (fun y => f.toHomUnits (g y)) x
      ![y] = f (g x)⁻¹ * mvfderiv I f (g x) (mfderiv J I g x y) := by
    intro y
    have h1 : (((f.toHomUnits (g x))⁻¹ : Rˣ) : R) = f (g x)⁻¹ := by
      rw [← map_inv]
      rfl
    have h2 : mvfderiv J (fun y => ((f.toHomUnits (g y) : Rˣ) : R)) x y =
        mvfderiv I f (g x) (mfderiv J I g x y) :=
      congrArg (fun T : TangentSpace J x →L[ℝ] R => T y)
        (mfderiv_comp (g := f) x ((hf (g x)).mdifferentiableAt (by simp)) hg)
    exact (pullbackMaurerCartan_units_apply hu y).trans (congrArg₂ (· * ·) h1 h2)
  have hp : Manifold.pullback J I g (LieGroup.pullbackTraceForm I f hf τ hτ).wessZuminoThreeForm x
      ![u, v, w] = (LieGroup.pullbackTraceForm I f hf τ hτ).wessZuminoThreeForm (g x)
        ![mfderiv J I g x u, mfderiv J I g x v, mfderiv J I g x w] := by
    rw [Manifold.pullback_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [traceCubeForm_apply_of_trace hτ, hp,
    LieGroup.wessZuminoThreeForm_pullbackTraceForm_apply]
  simp only [hθ, smul_eq_mul]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

section UnitQuaternions

open Metric Quaternion
open scoped Matrix.Norms.L2Operator

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere

/-- The unit quaternions as invertible complex `2 × 2` matrices, a map from the three-sphere. -/
def sphereMatrix (x : sphere (0 : ℍ[ℝ]) 1) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  ((Matrix.unitaryGroup (Fin 2) ℂ).subtype.comp unitaryHom).toHomUnits x

/-- For the three-sphere as the group `SU(2)` the three-form is `-12` times the volume form of the
sphere.  As the sphere has volume `2π²`, the winding number `(1/24π²) ∫ Tr (g⁻¹ dg)³` is `-1` for
the orientation of the volume form. -/
theorem traceCubeForm_sphereMatrix (x : sphere (0 : ℍ[ℝ]) 1) (u v w : TangentSpace (𝓡 3) x) :
    traceCubeForm (𝓡 3)
        (Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ))
        sphereMatrix x ![u, v, w] =
      -12 * Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates
        (Manifold.coordForm RadialCone.sphereForm) x ![u, v, w] := by
  refine (traceCubeForm_eq_pullback_wessZuminoThreeForm (I := 𝓡 3)
    ((Matrix.unitaryGroup (Fin 2) ℂ).subtype.comp unitaryHom) contMDiff_unitaryHom
    (Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ))
    (fun a b => by simp [Matrix.trace_mul_comm a b]) (g := id) mdifferentiableAt_id u v w).trans ?_
  have hid : Manifold.pullback (𝓡 3) (𝓡 3) id unitTrace.wessZuminoThreeForm x ![u, v, w] =
      unitTrace.wessZuminoThreeForm x ![u, v, w] := by
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  refine (congrArg (fun r : ℝ => 24 * π ^ 2 * r) hid).trans ?_
  rw [wessZuminoThreeForm_unitTrace]
  show 24 * π ^ 2 * (-(2 * π ^ 2)⁻¹ * _) = _
  rw [← mul_assoc]
  congr 1
  field_simp
  norm_num

end UnitQuaternions

end

end Published3.MaurerCartanSanity
