/-
Tests for one-parameter families of propagators.
-/
import Canon.Lemmas.Manifold3.KKT.Families.Slice
import Canon.Lemmas.Manifold3.KKT.Primitive.Existence
import Canon.Lemmas.Published5.PropagatorFamily.Directions
import Canon.Lemmas.Published5.PropagatorFamily.Frames
import Canon.Lemmas.Published5.PropagatorFamily.PerturbedFaces
import Canon.Lemmas.Published5.PropagatorFamily.Reparametrisation
import Canon.Lemmas.Published5.PropagatorFamily.RiseValue
import Canon.Lemmas.Published5.PropagatorFamily.StretchedFrames
import Canon.Lemmas.Published5.PropagatorFamily.TurnedFaces
import Canon.Lemmas.Published5.PropagatorFamily.TurnedValue
import Canon.Published5.PropagatorFamily

/-!
# Tests for one-parameter families of propagators

* Links: at each time a family that changes sign under the exchange of the two points is a
  propagator for the framing of that time (`isPropagator_slice_iff`); the propagators are the
  antisymmetric forms whose constant family is a family for a constant path of framings
  (`isPropagator_iff_constantFamily`).
* Property: the parameter of a family may be replaced by a smooth function of another one
  (`isPropagatorFamily_retime`).
* Examples: any two propagators for one framing of a rational homology sphere are joined by a family
  (`exists_isPropagatorFamily_joining`); on the three-sphere the Gauss map, turned near the origin,
  gives a family for framings that turn (`isPropagatorFamily_turnedForm`).
* Non-examples on the three-sphere: a form that does not follow the framings, framings that do not
  depend smoothly on the time, a form that is closed only at each time, and a form with a component
  along the line where a point is at infinity.
-/

noncomputable section

namespace Published5.PropagatorFamilySanity

open Set Manifold Manifold3.KKT
open Manifold.PropagatorSanity (pullSolid S sphereForm sphereForm_isPropagator sphereFrame
  sphereFrame_isStandardAtInfinity)
open scoped ContDiff

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M}
  {r : ℝ} {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : ℝ × M × M) → TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary value of a family is an extension with a given value. -/
theorem hasFamilyValue_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : ℝ × P → E} :
    HasFamilyValue η Q dom depth G ↔ ExtendsAs η Q dom depth (pullSolid G) :=
  extendsAs_pullSolid_iff.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary value at one time. -/
theorem HasFamilyValue.slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : ℝ × P → E}
    (h : HasFamilyValue η Q dom depth G) (t : ℝ)
    (hG : ∀ q ∈ dom, DifferentiableAt ℝ G (t, q)) :
    HasBoundaryValue (slice η t) Q dom depth fun q => G (t, q) := by
  refine (hasFamilyValue_iff.1 h).hasBoundaryValue_slice fun i q hq _ a b _ _ => ?_
  have hd : ∀ a : P, fderiv ℝ (fun q => G (t, q)) q a = fderiv ℝ G (t, q) (0, a) := fun a => by
    exact DFunLike.congr_fun
      ((hG q hq).hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).fderiv a
  rw [hd, hd, pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- Link: at each time a family of propagators is a propagator for the framing of that time exactly
if it changes sign under the exchange of the two points. -/
theorem isPropagator_slice_iff [T2Space M] (h : IsPropagatorFamily o e r τ η) (t : ℝ) :
    IsPropagator o e r (τ t) (slice η t) ↔ ∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 →
      ∀ a b a' b' : E, slice η t (y, x) ![((b, a) : E × E), ((b', a') : E × E)] =
        -slice η t (x, y) ![((a, b) : E × E), ((a', b') : E × E)] := by
  refine ⟨fun h => h.2.2.2.1, fun ha => ?_⟩
  have hU : IsOpen {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} := isOpen_pairs (e 0)
  have hV := hU.preimage (continuous_snd (X := ℝ))
  have hη : IsSmoothFormOn familyModel _ η := fun q hq =>
    contDiffWithinAt_formInChartB_of_contDiffOn hV hq (h.smooth q)
  have hι : ∀ p ∈ {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0},
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) familyModel ∞ (fun x : M × M => (t, x)) p :=
    fun p _ => (contMDiff_const.prodMk contMDiff_id) p
  refine ⟨h.standard t, ?_, ?_, ?_, fun x₀ => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [slice_eq_pullback]
    exact contDiffOn_formInChartB_of_forall (hη.pullback hU hι fun _ hp => hp)
  · intro p h1 h2 h3
    rw [slice_eq_pullback, hη.extDeriv_pullback hU hι (fun _ hp => hp) ⟨h1, h2, h3⟩]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, h.closed t p.1 p.2 h1 h2 h3]
    rfl
  · exact ha
  · exact HasFamilyValue.slice (h.diagonal x₀) t fun q hq =>
      (((contDiffAt_framedDirection_path h.smooth_framing x₀ (q := (t, q.1, q.2.2)) hq.1.1
        hq.2.1).differentiableAt (by simp)).comp (t, q)
          (f := fun q : ℝ × E × ℝ × E => (q.1, q.2.1, q.2.2.2)) (by fun_prop))
  · exact HasFamilyValue.slice (h.first_infinity x₀) t fun q _ =>
      (differentiable_firstDirection.comp differentiable_snd) (t, q)
  · exact HasFamilyValue.slice h.infinity t fun q _ =>
      (differentiable_infinityDirection.comp differentiable_snd) (t, q)
  · exact HasFamilyValue.slice h.first_faster t fun q _ =>
      (differentiable_fasterInfinityDirection.comp differentiable_snd) (t, q)

/-! ### A new parameter -/

omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary value of a family with a new parameter. -/
theorem HasFamilyValue.retime {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom O : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : ℝ × P → E} {φ : ℝ → ℝ}
    (h : HasFamilyValue η Q dom depth G) (hφ : ContDiff ℝ ∞ φ) (hQ : IsPolarMap e Q dom depth O)
    (hG : ∀ t, ∀ q ∈ dom, DifferentiableAt ℝ G (t, q)) :
    HasFamilyValue (pullback familyModel familyModel (retime φ) η) Q dom depth
      fun q => G (φ q.1, q.2) := by
  refine hasFamilyValue_iff.2 (((hasFamilyValue_iff.1 h).retime hφ hQ.mdifferentiableAt).congr_value
    fun _ q hq _ a b _ _ => ?_)
  have hd := (hG (φ q.1) q.2 hq).hasFDerivAt.comp q
    ((contDiff_retime hφ).differentiable (by simp) q).hasFDerivAt
  exact congrArg (fun L : ℝ × P →L[ℝ] E =>
    (solidAngleForm (G (φ q.1, q.2))).compContinuousLinearMap L ![a, b]) hd.fderiv.symm

/-- Property: the parameter of a family may be replaced by a smooth function of another one. -/
theorem isPropagatorFamily_retime [T2Space M] (h : IsPropagatorFamily o e r τ η) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : IsPropagatorFamily o e r (fun t => τ (φ t))
      (pullback familyModel familyModel (retime φ) η) := by
  have hV := (isOpen_pairs (e 0)).preimage (continuous_snd (X := ℝ))
  have hη : IsSmoothFormOn familyModel _ η := fun q hq =>
    contDiffWithinAt_formInChartB_of_contDiffOn hV hq (h.smooth q)
  have hr : ContMDiff familyModel familyModel ∞ (retime φ : ℝ × M × M → ℝ × M × M) :=
    contMDiff_retime hφ
  refine ⟨fun t => h.standard (φ t), fun i => ?_, ?_, fun t x y h₁ h₂ h₃ => ?_, fun x₀ => ?_,
    fun x₀ => ?_, fun x₀ => ?_, ?_, ?_, ?_⟩
  · exact (h.smooth_framing i).comp (f := fun q : ℝ × M => (φ q.1, q.2))
      ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun q hq => hq
  · exact contDiffOn_formInChartB_of_forall (hη.pullback hV (fun x _ => hr x) fun q hq => hq)
  · rw [hη.extDeriv_pullback hV (fun x _ => hr x) (fun q hq => hq)
      (show (t, x, y) ∈ _ from ⟨h₁, h₂, h₃⟩)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, retime, h.closed (φ t) x y h₁ h₂ h₃]
    rfl
  · exact HasFamilyValue.retime (h.diagonal x₀) hφ (isPolarMap_diagonal e x₀) fun t q hq =>
      (((contDiffAt_framedDirection_path h.smooth_framing x₀ (q := (t, q.1, q.2.2)) hq.1.1
        hq.2.1).differentiableAt (by simp)).comp (t, q)
          (f := fun q : ℝ × E × ℝ × E => (q.1, q.2.1, q.2.2.2)) (by fun_prop))
  · exact HasFamilyValue.retime (h.first_infinity x₀) hφ (isPolarMap_first (h.standard 0) x₀)
      fun t q _ => (differentiable_firstDirection.comp differentiable_snd) (t, q)
  · exact HasFamilyValue.retime (h.second_infinity x₀) hφ (isPolarMap_first (h.standard 0) x₀).swap
      fun t q _ => by fun_prop
  · exact HasFamilyValue.retime h.infinity hφ (isPolarMap_infinity (h.standard 0))
      fun t q _ => (differentiable_infinityDirection.comp differentiable_snd) (t, q)
  · exact HasFamilyValue.retime h.first_faster hφ (isPolarMap_faster (h.standard 0))
      fun t q _ => (differentiable_fasterInfinityDirection.comp differentiable_snd) (t, q)
  · exact HasFamilyValue.retime h.second_faster hφ (isPolarMap_faster (h.standard 0)).swap
      fun t q _ => (differentiable_fasterInfinityDirection.comp differentiable_snd).neg (t, q)

/-! ### Constant paths of framings -/

/-- A family with constant data is a family for the constant path. -/
theorem isPropagatorFamily_const [T2Space M] {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : IsFamily o e r τ directionForm η) : IsPropagatorFamily o e r (fun _ => τ) η where
  standard _ := h.frame
  smooth_framing i := (h.frame.2.2.2.1.contMDiffOn i).comp contMDiffOn_snd fun _ hq => hq
  smooth := h.smooth
  closed t x y := h.closed (t, x, y)
  diagonal x₀ := hasFamilyValue_iff.2 (extendsAs_diagonal h x₀)
  first_infinity x₀ := hasFamilyValue_iff.2 (extendsAs_firstInfinity h x₀)
  second_infinity x₀ := hasFamilyValue_iff.2 (extendsAs_secondInfinity h x₀)
  infinity := hasFamilyValue_iff.2 (extendsAs_infinity h)
  first_faster := hasFamilyValue_iff.2 (extendsAs_fasterInfinity h)
  second_faster := hasFamilyValue_iff.2 (extendsAs_secondFaster h)

/-- Link: the propagators for a framing are the forms that change sign under the exchange of the two
points and whose constant family is a family for the constant path. -/
theorem isPropagator_iff_constantFamily [T2Space M] {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} :
    IsPropagator o e r τ η ↔ IsPropagatorFamily o e r (fun _ => τ) (constantFamily η) ∧
      ∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ a b a' b' : E,
        η (y, x) ![((b, a) : E × E), ((b', a') : E × E)] =
          -η (x, y) ![((a, b) : E × E), ((a', b') : E × E)] :=
  ⟨fun h => ⟨isPropagatorFamily_const (isFamily_constantFamily h), h.2.2.2.1⟩, fun ⟨h, ha⟩ => by
    simpa only [slice_constantFamily] using (isPropagator_slice_iff h 0).2 (by
      simpa only [slice_constantFamily] using ha)⟩

/-- Property: on a rational homology sphere, any two propagators for one framing are joined by a
family. -/
theorem exists_isPropagatorFamily_joining {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {o : Manifold.Orientation (𝓡 3) M} {e : E → M} {r : ℝ}
    {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η₀ η₁ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : IsPropagator o e r τ η₀) (h₁ : IsPropagator o e r τ η₁) :
    ∃ η, IsPropagatorFamily o e r (fun _ => τ) η ∧ slice η 0 = η₀ ∧ slice η 1 = η₁ := by
  obtain ⟨μ, hμ⟩ := exists_isPrimitive hM h₀ h₁
  exact ⟨interpolation η₀ η₁ μ, isPropagatorFamily_const (isFamily_interpolation h₀ h₁ hμ),
    slice_interpolation_zero, slice_interpolation_one⟩

/-! ### The three-sphere -/

section Sphere

open PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Example: on the three-sphere the Gauss map, turned near the origin, gives a family for a path of
framings that is not constant. -/
theorem isPropagatorFamily_turnedForm :
    IsPropagatorFamily PropagatorWitnesses.orientation end₃ 1 turnedFrame turnedForm where
  standard := isStandardAtInfinity_turnedFrame
  smooth_framing := contMDiffOn_turnedFrame
  smooth := by
    rw [PropagatorWitnesses.end₃_zero]
    exact contDiffOn_formInChartB_of_forall isSmoothFormOn_turnedForm
  closed t x y h₁ h₂ h₃ := by
    rw [PropagatorWitnesses.end₃_zero] at h₂ h₃
    exact extDeriv_turnedForm ⟨h₁, h₂, h₃⟩
  diagonal x₀ := hasFamilyValue_iff.2 (extendsAs_turnedForm_diagonal x₀)
  first_infinity x₀ := hasFamilyValue_iff.2 (extendsAs_turnedForm_firstInfinity x₀)
  second_infinity x₀ := hasFamilyValue_iff.2 (extendsAs_turnedForm_secondInfinity x₀)
  infinity := hasFamilyValue_iff.2 extendsAs_turnedForm_infinity
  first_faster := hasFamilyValue_iff.2 extendsAs_turnedForm_fasterInfinity
  second_faster := hasFamilyValue_iff.2 extendsAs_turnedForm_secondFaster

/-- Non-example: Gauss's form, the same at all times, is no family for the turned frames, in which
the direction on the diagonal turns. -/
theorem not_isPropagatorFamily_turnedFrame : ¬ IsPropagatorFamily PropagatorWitnesses.orientation
    end₃ 1 turnedFrame (constantFamily sphereForm) := fun h => by
  have h₁ := hasFamilyValue_iff.1 (h.diagonal ((0 : E) : S))
  have h₂ := hasFamilyValue_iff.1 ((isPropagatorFamily_const
    (isFamily_constantFamily sphereForm_isPropagator)).diagonal ((0 : E) : S))
  have hq := mem_diagonalDomain_coe 0 0 (u := EuclideanSpace.single 0 1) (by simp)
  refine pullSolid_turned_ne_zero ((h₁.eq_of_mem_closure h₂ (i := 0) hq rfl
    ((isPolarMap_diagonal end₃ _).dense hq) rfl rfl).trans ?_)
  simp only [framedDirection_sphereFrame]
  rw [← constantDirectionValue_eq (G := fun q : E × ℝ × E => q.2.2) (by fun_prop)]
  exact (solidAngleForm _).map_coord_zero 0 (map_zero (fderiv ℝ (fun q : E × ℝ × E => q.2.2) _))

/-- Non-example: there is no family for framings that do not depend smoothly on the time. -/
theorem not_isPropagatorFamily_stretchedFrame (η : (p : ℝ × S × S) →
    TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ IsPropagatorFamily PropagatorWitnesses.orientation end₃ 1 stretchedFrame η := fun h =>
  not_contMDiffOn_stretchedFrame 0 (h.smooth_framing 0)

/-- Non-example: a form closed at each time that is not closed as a form of the time and the points
is no family. -/
theorem not_isPropagatorFamily_crossForm : ¬ IsPropagatorFamily PropagatorWitnesses.orientation
    end₃ 1 (fun _ => sphereFrame) (interpolation sphereForm sphereForm crossForm) := fun h => by
  obtain ⟨x, y, a, b, hxy, ha, hb⟩ := exists_slope_ne_zero
  have hp : ((x : S), (y : S)) ∈ {p : S × S | p.1 ≠ p.2 ∧ p.1 ≠ end₃ 0 ∧ p.2 ≠ end₃ 0} := by
    rw [PropagatorWitnesses.end₃_zero]
    exact ⟨fun h => hxy (OnePoint.coe_injective h), OnePoint.coe_ne_infty x,
      OnePoint.coe_ne_infty y⟩
  have hU : IsOpen {p : S × S | p.1 ≠ p.2 ∧ p.1 ≠ end₃ 0 ∧ p.2 ≠ end₃ 0} := isOpen_pairs (end₃ 0)
  have hη : IsSmoothFormOn ((𝓡 3).prod (𝓡 3))
      {p : S × S | p.1 ≠ p.2 ∧ p.1 ≠ end₃ 0 ∧ p.2 ≠ end₃ 0} sphereForm := fun q hq =>
    contDiffWithinAt_formInChartB_of_contDiffOn hU hq (sphereForm_isPropagator.2.1 q)
  have h₀ := (extDeriv_interpolation_self hU hη
    (fun p hp => sphereForm_isPropagator.2.2.1 p hp.1 hp.2.1 hp.2.2) isSmoothForm_crossForm
      (q := (0, (x : S), (y : S))) hp).symm.trans (h.closed 0 x y hp.1 hp.2.1 hp.2.2)
  have h₁ := extDeriv_timeWedge_apply isSmoothForm_crossForm (0, (x : S), (y : S)) (1, 0, 0)
    (0, a, 0) (0, 0, b)
  rw [h₀, extDeriv_crossForm_apply, one_mul, zero_mul, zero_mul, sub_zero, add_zero] at h₁
  exact mul_ne_zero two_ne_zero (mul_ne_zero ha hb) (neg_eq_zero.1 h₁.symm)

/-- Non-example: a closed component along the line that does not vanish where a point is at infinity
gives no family. -/
theorem not_isPropagatorFamily_riseForm : ¬ IsPropagatorFamily PropagatorWitnesses.orientation
    end₃ 1 (fun _ => sphereFrame) (interpolation sphereForm sphereForm riseForm) := fun h => by
  obtain ⟨-, y, -, b, -, -, hb⟩ := exists_slope_ne_zero
  have hu : (EuclideanSpace.single 0 1 : E) ≠ 0 := by simp
  have hq := mem_firstDomain_coe y y hu
  have hm := isPolarMap_first sphereFrame_isStandardAtInfinity (y : S)
  have h₁ := hasFamilyValue_iff.1 (h.first_infinity (y : S))
  have h₂ := h₁.eq_of_mem_closure (extendsAs_interpolation_self (sphereForm_isPropagator.2.2.2.2.1
    (y : S)).2 hm isSmoothForm_riseForm) (i := 0) (t := 0) (a := (1, 0)) (b := (0, 0, 0, b)) hq rfl
      (hm.dense hq) rfl rfl
  rw [constantDirectionValue_eq (differentiable_firstDirection _),
    ContinuousAlternatingMap.add_apply, left_eq_add, parameterWedge_apply, one_mul, zero_mul,
    sub_zero] at h₂
  exact hb ((pullback_riseForm_first y b hu).symm.trans h₂)

end Sphere

end Published5.PropagatorFamilySanity

end
