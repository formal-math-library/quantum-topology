/-
Tests for systems of local primitives.
-/
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Published2.PrimitiveSystem
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for systems of local primitives

* Link: functions on an open cover form a system exactly when they are primitives of one one-form.
* Existence: every holomorphic one-form has a system of local primitives.
* Example: the charts of a complex torus, local primitives of its form `dz`, though no function on
  the whole torus is a primitive of it.
* A single function on the whole surface is a system exactly when it is holomorphic.
* Non-examples: `z` and `2z`, both on the whole plane; sets that are not open or do not cover.
-/

namespace Published2.PrimitiveSystemSanity

open PrimitiveSystem HeegaardFloer Set Filter
open scoped Manifold Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} {U : ι → Set X} {F : ι → X → ℂ}

/-- A function whose differential vanishes near a point is constant near it. -/
theorem eventually_eq_of_hasMFDerivAt_zero {g : X → ℂ} {x : X}
    (h : ∀ᶠ y in 𝓝 x, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) g y (0 : ℂ →L[ℂ] ℂ)) : ∀ᶠ y in 𝓝 x, g y = g x := by
  set c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (c.open_target.mem_nhds (c.map_source hx))
      (c.symm.continuousAt (c.map_source hx) |>.preimage_mem_nhds (by rwa [c.left_inv hx])))
  have hd : ∀ z ∈ Metric.ball (c x) r, HasDerivAt (g ∘ c.symm) 0 z := fun z hz => by
    have h1 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) c.symm z _ :=
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (hball hz).1).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ c.symm) z (0 : ℂ →L[ℂ] ℂ) :=
      ((hball hz).2.comp z h1).congr_mfderiv (ContinuousLinearMap.zero_comp _)
    have h3 : HasFDerivAt (g ∘ c.symm) (0 : ℂ →L[ℂ] ℂ) z := hasMFDerivAt_iff_hasFDerivAt.1 h2
    simpa using h3.hasDerivAt
  filter_upwards [c.open_source.mem_nhds hx,
    (c.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with y hy hyr
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (c x) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
    hyr (Metric.mem_ball_self hr)
  simpa [c.left_inv hy, c.left_inv hx] using this

/-- Link. Functions on the sets of an open cover are a system of local primitives exactly when there
is a one-form of which they all are primitives. -/
theorem isPrimitiveSystem_iff : IsPrimitiveSystem U F ↔ (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
    ∃ η : ∀ x : X, TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ,
      ∀ i, ∀ x ∈ U i, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (F i) x (η x) := by
  constructor
  · intro h
    refine ⟨h.isOpen, h.iUnion_eq, ?_⟩
    choose i hi using fun x => mem_iUnion.1 (h.iUnion_eq ▸ mem_univ x)
    have hd : ∀ i, ∀ x ∈ U i, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (F i) x (mfderiv 𝓘(ℂ) 𝓘(ℂ) (F i) x) :=
      fun i x hx => ((h.mdifferentiableOn i x hx).mdifferentiableAt
        ((h.isOpen i).mem_nhds hx)).hasMFDerivAt
    refine ⟨fun x => mfderiv 𝓘(ℂ) 𝓘(ℂ) (F (i x)) x, fun j x hx => ?_⟩
    have hc := h.eventually_sub_eq j (i x) x ⟨hx, hi x⟩
    refine ((hd (i x) x (hi x)).add (hasMFDerivAt_const (F j x - F (i x) x) x)).congr_of_eventuallyEq
      ?_ |>.congr_mfderiv ?_
    · filter_upwards [hc] with y hy
      simp [← hy]
    · exact add_zero _
  · rintro ⟨ho, hu, η, hη⟩
    refine ⟨ho, hu, fun i x hx => (hη i x hx).mdifferentiableAt.mdifferentiableWithinAt,
      fun i j x hx => eventually_eq_of_hasMFDerivAt_zero (g := fun y => F i y - F j y) ?_⟩
    filter_upwards [(ho i).mem_nhds hx.1, (ho j).mem_nhds hx.2] with y hi hj
    exact ((hη i y hi).sub (hη j y hj)).congr_mfderiv (sub_self _)

/-- Property. Every holomorphic one-form `η`, one with a holomorphic coefficient `f` in every chart,
`η = f dz`, has a system of local primitives. -/
theorem exists_isPrimitiveSystem (η : ∀ x : X, TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ)
    (hη : ∀ p : X, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (chartAt ℂ p).target ∧
      ∀ x ∈ (chartAt ℂ p).source, ∀ v : TangentSpace 𝓘(ℂ) x,
        η x v = f (chartAt ℂ p x) • mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) x v) :
    ∃ (U : X → Set X) (F : X → X → ℂ), IsPrimitiveSystem U F ∧
      ∀ p, ∀ x ∈ U p, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (F p) x (η x) := by
  choose f hf hη using hη
  have hr : ∀ p : X, ∃ r > 0, Metric.ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target := fun p =>
    Metric.mem_nhds_iff.1 ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  choose r hr hball using hr
  choose G hG using fun p => ((hf p).mono (hball p)).isExactOn_ball
  set U : X → Set X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hd : ∀ p, ∀ x ∈ U p, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (G p ∘ chartAt ℂ p) x (η x) := by
    intro p x hx
    have h1 := (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p) hx.1).hasMFDerivAt
    have h2 := (hasMFDerivAt_iff_hasFDerivAt.2 (hG p _ hx.2).hasFDerivAt).comp x h1
    exact h2.congr_mfderiv (ContinuousLinearMap.ext fun v =>
      (mul_comm (G := ℂ) _ _).trans (hη p x hx.1 v).symm)
  refine ⟨U, fun p => G p ∘ chartAt ℂ p, isPrimitiveSystem_iff.2 ⟨fun p =>
    (chartAt ℂ p).continuousOn.isOpen_inter_preimage (chartAt ℂ p).open_source Metric.isOpen_ball,
    eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, mem_chart_source ℂ p, Metric.mem_ball_self (hr p)⟩,
    η, hd⟩, hd⟩

/-- Every point of the plane has other points near it. -/
theorem not_eventually_eq (a : ℂ) : ¬ ∀ᶠ z in 𝓝 a, z = a := fun h =>
  ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {a}ᶜ))).exists.elim
    fun _ hz => hz.2 hz.1

/-- Example. The charts of the torus of two angles are local primitives of its form `dz`. -/
theorem isPrimitiveSystem_angleTorus :
    IsPrimitiveSystem (fun p : AngleTorus => (chartAt ℂ p).source) fun p => chartAt ℂ p := by
  refine ⟨fun p => (chartAt ℂ p).open_source,
    eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, mem_chart_source ℂ p⟩, fun p =>
    mdifferentiableOn_atlas (chart_mem_atlas ℂ p), fun p q x hx => ?_⟩
  set t : ℂ := ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I
  have hw : ∀ y ∈ (chartAt ℂ p).source, AngleTorus.proj (chartAt ℂ p y + t) = y := fun y hy =>
    (AngleTorus.chart_symm_eq_proj p _).symm.trans ((chartAt ℂ p).left_inv hy)
  obtain ⟨b, hb⟩ := AngleTorus.eventually_chartAt_proj q (chartAt ℂ p x + t)
    ((hw x hx.1).symm ▸ hx.2)
  have hb' : ∀ᶠ y in 𝓝 x, chartAt ℂ q y = chartAt ℂ p y + t + b := by
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds hx.1,
      (((chartAt ℂ p).continuousAt hx.1).add continuousAt_const).eventually hb] with y hy h
    change chartAt ℂ q (AngleTorus.proj (chartAt ℂ p y + t)) = chartAt ℂ p y + t + b at h
    rwa [hw y hy] at h
  filter_upwards [hb'] with y hy
  rw [hy, hb'.self_of_nhds]
  ring

/-- Example. No holomorphic function on the whole torus is a primitive of this form: the constants
are the only holomorphic functions there. -/
theorem not_exists_primitive_angleTorus : ¬ ∃ f : AngleTorus → ℂ,
    IsPrimitiveSystem (fun p : Option AngleTorus => p.elim univ fun p => (chartAt ℂ p).source)
      fun p => p.elim f fun p => chartAt ℂ p := by
  rintro ⟨f, h⟩
  have hf : IsLocallyConstant f :=
    (mdifferentiableOn_univ.1 (h.mdifferentiableOn none)).isLocallyConstant
  set p : AngleTorus := AngleTorus.mk 1 1
  have h1 : ∀ᶠ y in 𝓝 p, chartAt ℂ p y = chartAt ℂ p p := by
    filter_upwards [h.eventually_sub_eq (some p) none p ⟨mem_chart_source ℂ p, mem_univ p⟩,
      hf.eventually_eq p] with y hy hy'
    have h2 : chartAt ℂ p y - f y = chartAt ℂ p p - f p := hy
    rwa [hy', sub_left_inj] at h2
  have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ p p), z = chartAt ℂ p p :=
    (chartAt ℂ p).map_nhds_eq (mem_chart_source ℂ p) ▸ h1
  exact not_eventually_eq _ h2

/-- Property. A function on the whole surface is a system by itself exactly when it is
holomorphic. -/
theorem isPrimitiveSystem_univ_iff (f : X → ℂ) :
    IsPrimitiveSystem (fun _ : Unit => univ) (fun _ => f) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  ⟨fun h => mdifferentiableOn_univ.1 (h.mdifferentiableOn ()), fun h => ⟨fun _ => isOpen_univ,
    iUnion_const _, fun _ => h.mdifferentiableOn, fun _ _ _ _ => by simp⟩⟩

/-- Non-example. The functions `z` and `2z` on the plane are primitives of the different forms `dz`
and `2dz`. -/
theorem not_isPrimitiveSystem : ¬ IsPrimitiveSystem (fun _ : Bool => (univ : Set ℂ))
    fun i z => if i then z else 2 * z := fun h => by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, z = 0 := by
    filter_upwards [h.eventually_sub_eq true false 0 ⟨mem_univ _, mem_univ _⟩] with z hz
    have h2 : z - 2 * z = 0 - 2 * 0 := hz
    linear_combination -h2
  exact not_eventually_eq 0 h1

/-- Non-example. The sets have to be open: constants on a point and on its complement are no
system. -/
theorem not_isPrimitiveSystem_point :
    ¬ IsPrimitiveSystem (fun i : Bool => if i then ({0} : Set ℂ) else {0}ᶜ) fun _ _ => 0 := fun h =>
  not_eventually_eq 0 ((h.isOpen true).mem_nhds rfl)

/-- Non-example. The sets have to cover the surface. -/
theorem not_isPrimitiveSystem_empty :
    ¬ IsPrimitiveSystem (fun _ : Unit => (∅ : Set ℂ)) fun _ _ => 0 := fun h => by
  have := h.iUnion_eq
  rw [iUnion_const] at this
  exact empty_ne_univ this

end Published2.PrimitiveSystemSanity
