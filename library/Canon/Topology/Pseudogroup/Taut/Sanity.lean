import Canon.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.TransversalC1
import Canon.Lemmas.Topology.Pseudogroup.CoorientableSmooth
import Canon.Lemmas.Topology.Pseudogroup.PlaneFoliations
import Canon.Lemmas.Topology.Pseudogroup.RootFoliation
import Canon.Lemmas.FurtherNotions.Taut.OneCurve
import Canon.Lemmas.FurtherNotions.Taut.ReebComponent
import Canon.Lemmas.FurtherNotions.Taut.Smoothing
import Canon.Lemmas.FurtherNotions.TopologicallyTaut
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Tests for co-orientable and taut foliations

Product foliations: `S² × S¹` by spheres is smooth, co-orientable and taut, with one transversal
through all leaves; the torus by circles shows that a curve in a leaf is no transversal.  In
`ℝ² × ℝ` no closed curve is transverse to the horizontal planes; in `ℝ² × (S¹ ⊔ ℝ)` only some
leaves meet a closed transversal, and in `ℝ² × (S¹ ⊔ S¹)` all do, but not one for all.  The
punctured plane foliated through the square root is not co-orientable.  Plane foliations with
cusped leaves, or with a slope that is not continuous, have no continuous tangent field; the one
by `y = c + x |x|` has one and is not smooth.  The foliation of `S² × S¹` by two Reeb components
is smooth and co-orientable but not taut; no taut foliation has a Reeb component.

The forms of the sources are given back: on a compact connected space a foliation is topologically
taut exactly when one closed transversal meets every leaf, and a taut one has such a transversal,
which crosses the leaves in one direction where a transverse orientation is given; with continuously
differentiable charts the two notions of tautness agree, and a foliation is taut exactly when one
`C¹` closed transversal meets every leaf, in dimension at least three an embedded circle;
a smooth foliation is co-orientable exactly when it has a vector field nowhere tangent to the
leaves; a foliation is smooth exactly when it is given by a maximal smooth foliated atlas.
-/

namespace Topology.Pseudogroup.TautSanity

open scoped _root_.Manifold _root_.Topology ContDiff
open Set Filter

/-- The model space of a line. -/
abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

/-- The line as a Euclidean space of dimension one. -/
noncomputable abbrev vec : ℝ ≃L[ℝ] Vec1 := coordOne

theorem vec_apply_zero (x : ℝ) : vec x 0 = x := rfl

theorem vec_zero_eq (y : Vec1) : vec (y 0) = y := coordOne_apply_zero y

theorem continuous_coord : Continuous fun y : Vec1 => y 0 := PiLp.continuous_apply 2 _ 0

/-! ### Curves of the circle -/

theorem finrank_complex : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

attribute [local instance] finrank_complex

theorem circleExp_comp_periodic {g : ℝ → ℝ} (h : ∀ t, g (t + 1) = g t + 2 * Real.pi) :
    Function.Periodic (Circle.exp ∘ g) 1 := fun t => by
  simp only [Function.comp_apply, h]
  exact Circle.periodic_exp (g t)

/-- Composed with the exponential of the circle, a function has zero velocity exactly where its
derivative is zero. -/
theorem mfderiv_circleExp_comp_eq_zero_iff {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) t (1 : ℝ) : Vec1) = 0 ↔ deriv g t = 0 := by
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g t) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) t :=
    he.comp t hg.mdifferentiableAt
  constructor
  · intro h
    have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ))
        ((Circle.exp ∘ g) t) :=
      (contMDiff_coe_sphere (m := 1) (E := ℂ) (n := 1)).mdifferentiableAt one_ne_zero
    have h1 := mfderiv_comp_apply t hv hc (1 : ℝ)
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp ∘ g) t (1 : ℝ) : ℂ)
        = Complex.exp ((g t : ℂ) * Complex.I) * (((deriv g t : ℝ) : ℂ) * Complex.I) := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := ℂ)
        (f := (fun z : Circle => (z : ℂ)) ∘ Circle.exp ∘ g) (x := t)).trans
        ((hg.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp).deriv
    rw [h2] at h1
    have h3 : Complex.exp ((g t : ℂ) * Complex.I) * (((deriv g t : ℝ) : ℂ) * Complex.I) = 0 :=
      h1.trans ((congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ))
        ((Circle.exp ∘ g) t)) h).trans (map_zero _))
    simpa [Complex.exp_ne_zero] using h3
  · intro h
    refine (mfderiv_comp_apply t he hg.mdifferentiableAt (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv]
    exact (congrArg _ ((fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := g) (x := t)).trans h)).trans
      (map_zero _)

/-- The curve once around the circle. -/
noncomputable def loop : ℝ → Circle := Circle.exp ∘ fun t => 2 * Real.pi * t

theorem continuous_loop : Continuous loop := by
  unfold loop; fun_prop

theorem periodic_loop : Function.Periodic loop 1 := circleExp_comp_periodic fun t => by ring

theorem injOn_circleExp_comp {g : ℝ → ℝ} (hc : Continuous g) (hg : StrictMono g) (t : ℝ) :
    ∃ δ > 0, InjOn (Circle.exp ∘ g) (Ioo (t - δ) (t + δ)) := by
  have h : ∀ᶠ s in 𝓝 t, |g s - g t| < Real.pi :=
    (hc.tendsto t).eventually (Metric.ball_mem_nhds _ Real.pi_pos)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun a ha b hb' hab => hg.injective ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hab
  have ha' := abs_lt.1 (hb (show dist a t < δ by
    rw [Real.dist_eq, abs_lt]; constructor <;> [linarith [ha.1]; linarith [ha.2]]))
  have hb'' := abs_lt.1 (hb (show dist b t < δ by
    rw [Real.dist_eq, abs_lt]; constructor <;> [linarith [hb'.1]; linarith [hb'.2]]))
  have h1 : |(k : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
    rw [abs_lt]; constructor <;> linarith
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_of_pos_right Real.two_pi_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  simpa [h1] using hk

/-! ### Product foliations -/

section Product

variable {n : ℕ} {L C : Type*} [TopologicalSpace L] [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) L] [ChartedSpace Vec1 C]
  [T2Space L] [T2Space C] [SecondCountableTopology L] [SecondCountableTopology C]

variable (n L C) in
/-- The foliation of `L × C` by the slices `L × {c}`. -/
noncomputable abbrev slices : CodimensionFoliation n 1 (L × C) :=
  productFoliation (EuclideanSpace ℝ (Fin (n - 1))) Vec1 L C

/-- A continuous closed curve that is locally injective on the second factor is a closed
transversal of the slices. -/
theorem isClosedTransversal_slices {l : ℝ → L} {c : ℝ → C} (hl : Continuous l)
    (hc : Continuous c) (hlp : Function.Periodic l 1) (hcp : Function.Periodic c 1)
    (hinj : ∀ t, ∃ δ > 0, InjOn c (Ioo (t - δ) (t + δ))) :
    IsClosedTransversal (slices n L C) fun t => (l t, c t) := by
  refine ⟨hl.prodMk hc, fun t => Prod.ext (hlp t) (hcp t), fun t φ hφ ht => ?_⟩
  obtain ⟨k, -, he⟩ := eventually_snd_eq_productFoliation hφ ht
  obtain ⟨δ₀, hδ₀, hinj⟩ := hinj t
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.1
    (((hl.prodMk hc).tendsto t).eventually (he.and (φ.open_source.mem_nhds ht)))
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  have hJ : ∀ s ∈ Ioo (t - min δ₀ δ₁) (t + min δ₀ δ₁),
      s ∈ Ioo (t - δ₀) (t + δ₀) ∧ (c s ∈ k.source ∧ (φ (l s, c s)).2 = k (c s)) ∧
        (l s, c s) ∈ φ.source := fun s hs => by
    refine ⟨⟨?_, ?_⟩, hb ?_⟩
    · linarith [hs.1, min_le_left δ₀ δ₁]
    · linarith [hs.2, min_le_left δ₀ δ₁]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right δ₀ δ₁]
  refine ContinuousOn.strictMonoOn_of_injOn_Ioo
    (by linarith [lt_min hδ₀ hδ₁]) ?_ fun a ha b hb' hab => ?_
  · exact continuous_coord.comp_continuousOn (continuous_snd.comp_continuousOn
      (φ.continuousOn.comp (hl.prodMk hc).continuousOn fun s hs => (hJ s hs).2.2))
  · refine hinj (hJ a ha).1 (hJ b hb').1 (k.injOn (hJ a ha).2.1.1 (hJ b hb').2.1.1 ?_)
    rw [← (hJ a ha).2.1.2, ← (hJ b hb').2.1.2, ← vec_zero_eq (φ (l a, c a)).2,
      ← vec_zero_eq (φ (l b, c b)).2]
    exact congrArg vec hab

/-- A closed curve lying in a slice is not a closed transversal. -/
theorem not_isClosedTransversal_const (l : ℝ → L) (c : C) :
    ¬ IsClosedTransversal (slices n L C) fun t => (l t, c) := by
  intro h
  set f := chartAt (EuclideanSpace ℝ (Fin (n - 1))) (l 0)
  set g := chartAt Vec1 c
  obtain ⟨δ, hδ, hm⟩ := h.2.2 0 (f.prod g) (prod_mem_charts_productFoliation f g)
    ⟨mem_chart_source _ _, mem_chart_source _ _⟩
  have h1 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := by constructor <;> linarith
  have h2 : δ / 2 ∈ Ioo (0 - δ) (0 + δ) := by constructor <;> linarith
  rcases hm with hm | hm
  · have h3 := hm h1 h2 (by linarith)
    exact lt_irrefl _ h3
  · have h3 := hm h1 h2 (by linarith)
    exact lt_irrefl _ h3

/-- No closed transversal meets a slice over a domain of a chart of the second factor that is
open and closed: the coordinate along the curve would have a maximum. -/
theorem no_transversal_of_isClopen {g : OpenPartialHomeomorph C Vec1} (hg : IsClopen g.source)
    {γ : ℝ → L × C} (hγ : IsClosedTransversal (slices n L C) γ) (t₀ : ℝ) :
    (γ t₀).2 ∉ g.source := by
  intro h₀
  have hall : ∀ s, (γ s).2 ∈ g.source := fun s => by
    have := (hg.preimage (continuous_snd.comp hγ.1)).eq_univ ⟨t₀, h₀⟩
    exact (Set.eq_univ_iff_forall.1 this) s
  have hh : Continuous fun s => (g (γ s).2) 0 :=
    continuous_coord.comp (g.continuousOn.comp_continuous (continuous_snd.comp hγ.1) hall)
  obtain ⟨t, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one' ℝ)) hh.continuousOn
  have hmax' : ∀ s, (g (γ s).2) 0 ≤ (g (γ t).2) 0 := fun s => by
    obtain ⟨u, hu, he⟩ := (show Function.Periodic (fun r => (g (γ r).2) 0) 1 from
      fun r => by simp only [hγ.2.1 r]).exists_mem_Ico₀ one_pos s
    rw [he]
    exact hmax (Ico_subset_Icc_self hu)
  obtain ⟨δ, hδ, hm⟩ := hγ.2.2 t
    ((chartAt (EuclideanSpace ℝ (Fin (n - 1))) (γ t).1).prod g)
    (prod_mem_charts_productFoliation _ _) ⟨mem_chart_source _ _, hall t⟩
  have h0 : t ∈ Ioo (t - δ) (t + δ) := by constructor <;> linarith
  have h1 : t + δ / 2 ∈ Ioo (t - δ) (t + δ) := by constructor <;> linarith
  have h2 : t - δ / 2 ∈ Ioo (t - δ) (t + δ) := by constructor <;> linarith
  rcases hm with hm | hm
  · exact (hm h0 h1 (by linarith)).not_ge (hmax' _)
  · exact (hm h2 h0 (by linarith)).not_ge (hmax' _)

variable [IsManifold (𝓡 (n - 1)) ∞ L] [IsManifold (𝓡 1) ∞ C]

omit [T2Space L] [T2Space C] [SecondCountableTopology L] [SecondCountableTopology C]
  [IsManifold (𝓡 (n - 1)) ∞ L] [IsManifold (𝓡 1) ∞ C] in
theorem contMDiffOn_prod_chart {f : OpenPartialHomeomorph L (EuclideanSpace ℝ (Fin (n - 1)))}
    {g : OpenPartialHomeomorph C Vec1}
    (hf : ContMDiffOn (𝓡 (n - 1)) (𝓡 (n - 1)) ∞ f f.source)
    (hf' : ContMDiffOn (𝓡 (n - 1)) (𝓡 (n - 1)) ∞ f.symm f.target)
    (hg : ContMDiffOn (𝓡 1) (𝓡 1) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 1) (𝓡 1) ∞ g.symm g.target) :
    ContMDiffOn ((𝓡 (n - 1)).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) ∞
        (f.prod g) (f.prod g).source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) ((𝓡 (n - 1)).prod (𝓡 1)) ∞
        (f.prod g).symm (f.prod g).target :=
  ⟨(hf.comp contMDiff_fst.contMDiffOn fun _ h => h.1).prodMk_space
      (hg.comp contMDiff_snd.contMDiffOn fun _ h => h.2),
    (hf'.comp contDiff_fst.contMDiff.contMDiffOn fun _ h => h.1).prodMk
      (hg'.comp contDiff_snd.contMDiff.contMDiffOn fun _ h => h.2)⟩

variable (n L C) in
/-- The foliation by slices of a product of smooth manifolds is smooth. -/
theorem isSmoothFoliation_slices :
    IsSmoothFoliation ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L C) := fun p =>
  ⟨_, prod_mem_charts_productFoliation (chartAt _ p.1) (chartAt _ p.2),
    ⟨mem_chart_source _ _, mem_chart_source _ _⟩,
    contMDiffOn_prod_chart contMDiffOn_chart contMDiffOn_chart_symm contMDiffOn_chart
      contMDiffOn_chart_symm⟩

/-- A continuously differentiable closed curve whose velocity has non-zero second component is a
closed transversal of the slices. -/
theorem isC1ClosedTransversal_slices {l : ℝ → L} {c : ℝ → C}
    (hl : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n - 1)) 1 l) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 c)
    (hlp : Function.Periodic l 1) (hcp : Function.Periodic c 1)
    (hv : ∀ t, (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t (1 : ℝ) : Vec1) ≠ 0) :
    IsC1ClosedTransversal ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L C) fun t => (l t, c t) := by
  refine ⟨(isSmoothFoliation_slices n L C).hasContinuousTangentField, hl.prodMk hc,
    fun t => Prod.ext (hlp t) (hcp t), fun t φ hφ hC1 ht => ?_⟩
  rintro ⟨v, hv'⟩
  set q := φ (l t, c t) with hq
  set P := fun u : EuclideanSpace ℝ (Fin (n - 1)) => φ.symm (u, q.2) with hP
  have hqt : q ∈ φ.target := φ.map_source ht
  have hPq : P q.1 = (l t, c t) := φ.left_inv ht
  obtain ⟨k, hk, he⟩ := eventually_snd_eq_productFoliation hφ ht
  have hcont : ContinuousAt P q.1 := (φ.continuousAt_symm hqt).comp
    (f := fun u => (u, q.2)) (continuous_id.prodMk continuous_const).continuousAt
  have htgt : ∀ᶠ u in 𝓝 q.1, (u, q.2) ∈ φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (φ.open_target.mem_nhds hqt)
  have hconst : (fun u => (P u).2) =ᶠ[𝓝 q.1] fun _ => c t := by
    have hcont' : Tendsto P (𝓝 q.1) (𝓝 (l t, c t)) := hPq ▸ hcont.tendsto
    filter_upwards [hcont'.eventually he, htgt] with u hu hu'
    refine k.injOn hu.1 hk ?_
    rw [← hu.2, ← he.self_of_nhds.2, φ.right_inv hu']
  have h1 := mfderiv_comp_apply q.1
    (mdifferentiableAt_snd (I := 𝓡 (n - 1)) (I' := 𝓡 1) (x := P q.1)) (hC1.1 q hqt).1 v
  have h2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) (𝓡 1) (Prod.snd ∘ P) q.1 v :
      Vec1) = 0 := by
    rw [show Prod.snd ∘ P = fun u => (P u).2 from rfl, hconst.mfderiv_eq, mfderiv_const]
    rfl
  have h3 := mfderiv_prodMk ((hl.mdifferentiableAt one_ne_zero (x := t)))
    (hc.mdifferentiableAt one_ne_zero (x := t))
  refine hv t ?_
  have h4 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t (1 : ℝ) : Vec1) =
      ((mfderiv 𝓘(ℝ, ℝ) ((𝓡 (n - 1)).prod (𝓡 1)) (fun s => (l s, c s)) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n - 1)) × Vec1)).2 := by
    rw [h3]; rfl
  rw [h4, ← hv']
  rw [mfderiv_snd] at h1
  exact h1.symm.trans h2

/-- A velocity with zero second component lies in the tangent plane of the slice. -/
theorem not_isC1ClosedTransversal_of_velocity_eq_zero {l : ℝ → L} {c : ℝ → C} {t : ℝ}
    (hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) l t) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) c t)
    (hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t (1 : ℝ) : Vec1) = 0) :
    ¬ IsC1ClosedTransversal ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L C) fun s => (l s, c s) := by
  intro h
  set f := chartAt (EuclideanSpace ℝ (Fin (n - 1))) (l t) with hf
  set g := chartAt Vec1 (c t) with hg
  have hsm := contMDiffOn_prod_chart (n := n) (f := f) (g := g) contMDiffOn_chart
    contMDiffOn_chart_symm contMDiffOn_chart contMDiffOn_chart_symm
  have ht : (l t, c t) ∈ (f.prod g).source := ⟨mem_chart_source _ _, mem_chart_source _ _⟩
  refine h.2.2.2 t _ (prod_mem_charts_productFoliation f g)
    (isLeafwiseC1Chart_of_contMDiffOn (hsm.1.of_le (by simp)) (hsm.2.of_le (by simp))) ht ?_
  have hfd : MDifferentiableAt (𝓡 (n - 1)) (𝓡 (n - 1)) f (l t) :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt
      (f.open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 (n - 1)) (𝓡 (n - 1)) f.symm (f (l t)) :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (f.open_target.mem_nhds (f.map_source (mem_chart_source _ _)))).mdifferentiableAt (by simp)
  set v : EuclideanSpace ℝ (Fin (n - 1)) := mfderiv 𝓘(ℝ, ℝ) (𝓡 (n - 1)) (f ∘ l) t (1 : ℝ) with hv'
  refine ⟨v, ?_⟩
  have hl' : (f.symm ∘ f ∘ l) =ᶠ[𝓝 t] l := (hl.continuousAt.eventually
    (f.open_source.mem_nhds (mem_chart_source _ _))).mono fun s hs => f.left_inv hs
  have h1 : (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) f.symm (f (l t)) v : EuclideanSpace ℝ (Fin (n - 1)))
      = mfderiv 𝓘(ℝ, ℝ) (𝓡 (n - 1)) l t (1 : ℝ) := by
    rw [← hl'.mfderiv_eq]
    exact (mfderiv_comp_apply t (g := f.symm) (f := f ∘ l) hsd (hfd.comp t hl) (1 : ℝ)).symm
  have h2 := mfderiv_prodMk hsd (mdifferentiableAt_const (I := 𝓡 (n - 1)) (I' := 𝓡 1)
    (x := f (l t)) (c := g.symm (g (c t))))
  have h3 := mfderiv_prodMk hl hc
  rw [mfderiv_const] at h2
  exact (DFunLike.congr_fun h2 v).trans ((Prod.ext h1 hv.symm).trans
    (DFunLike.congr_fun h3 (1 : ℝ)).symm)

end Product

/-! ### Co-orientation of products with the circle and the line -/

/-- The exponential of the circle in the coordinate of `Vec1`. -/
noncomputable def expVec (y : Vec1) : Circle := Circle.exp (y 0)

theorem isLocalHomeomorph_expVec (c : Circle) :
    ∃ g : OpenPartialHomeomorph Circle Vec1, c ∈ g.source ∧ ∀ z ∈ g.source, expVec (g z) = z := by
  obtain ⟨e, he, hfun⟩ := isLocalHomeomorph_circleExp (Complex.arg (c : ℂ))
  refine ⟨e.symm.trans vec.toHomeomorph.toOpenPartialHomeomorph, ?_, fun z hz => ?_⟩
  · refine ⟨?_, mem_univ _⟩
    have h := e.map_source he
    rwa [← hfun, Circle.exp_arg] at h
  · show Circle.exp (vec (e.symm z) 0) = z
    rw [vec_apply_zero, hfun]
    exact e.right_inv hz.1

/-- The slices of a product with the circle are co-oriented by the circle. -/
theorem isCoorientable_slices_circle (n : ℕ) (L : Type*) [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) L] [T2Space L] [SecondCountableTopology L] :
    IsCoorientable (slices n L Circle) := by
  refine ⟨{φ | ∃ (f : OpenPartialHomeomorph L (EuclideanSpace ℝ (Fin (n - 1))))
      (g : OpenPartialHomeomorph Circle Vec1),
        (∀ z ∈ g.source, expVec (g z) = z) ∧ φ = f.prod g}, ?_, fun p => ?_, ?_⟩
  · rintro _ ⟨f, g, -, rfl⟩
    exact prod_mem_charts_productFoliation f g
  · obtain ⟨g, hg, hgi⟩ := isLocalHomeomorph_expVec p.2
    exact ⟨_, ⟨chartAt _ p.1, g, hgi, rfl⟩, mem_chart_source _ _, hg⟩
  rintro φ ⟨f, g, hg, rfl⟩ ψ ⟨f', g', hg', rfl⟩ z hz
  set T := (f.prod g).symm.trans (f'.prod g') with hT
  have hexp : ∀ p ∈ T.source, ∃ k : ℤ, (T p).2 0 = p.2 0 + k * (2 * Real.pi) := fun p hp => by
    have h1 : p.2 ∈ g.target := hp.1.2
    have h2 : g.symm p.2 ∈ g'.source := hp.2.2
    refine Circle.exp_eq_exp.1 ?_
    show expVec (g' (g.symm p.2)) = expVec p.2
    rw [hg' _ h2]
    exact ((hg _ (g.map_target h1)).symm).trans (congrArg expVec (g.right_inv h1))
  have hcont : ContinuousAt (fun p => (T p).2 0 - p.2 0) z :=
    (continuous_coord.continuousAt.comp (continuous_snd.continuousAt.comp (T.continuousAt hz))).sub
      (continuous_coord.comp continuous_snd).continuousAt
  refine ⟨_, inter_mem (T.open_source.mem_nhds hz)
    (hcont.eventually (Metric.ball_mem_nhds _ Real.pi_pos)), fun p hp q hq hpq => ?_⟩
  obtain ⟨i, hi⟩ := hexp p hp.1
  obtain ⟨j, hj⟩ := hexp q hq.1
  have h1 : |((T p).2 0 - p.2 0) - ((T z).2 0 - z.2 0)| < Real.pi := hp.2
  have h2 : |((T q).2 0 - q.2 0) - ((T z).2 0 - z.2 0)| < Real.pi := hq.2
  rw [hi] at h1
  rw [hj] at h2
  have h3 : |((i - j : ℤ) : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
    push_cast
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_of_pos_right Real.two_pi_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h3
  rw [hi, hj, h3]
  linarith

/-- The circle through each point is a closed transversal of the slices, topologically and
continuously differentiably. -/
theorem transversal_circle {n : ℕ} {L : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) L] [T2Space L] [SecondCountableTopology L]
    [IsManifold (𝓡 (n - 1)) ∞ L] (l : L) :
    IsClosedTransversal (slices n L Circle) (fun t => (l, loop t)) ∧
      IsC1ClosedTransversal ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L Circle)
        fun t => (l, loop t) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine ⟨isClosedTransversal_slices continuous_const continuous_loop (fun _ => rfl) periodic_loop
      fun t => injOn_circleExp_comp (by fun_prop)
        (fun a b h => mul_lt_mul_of_pos_left h Real.two_pi_pos) t,
    isC1ClosedTransversal_slices contMDiff_const
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff) (fun _ => rfl)
      periodic_loop fun t h => ?_⟩
  have h' := (mfderiv_circleExp_comp_eq_zero_iff (hd t).differentiableAt).1 h
  rw [(hd t).deriv] at h'
  exact Real.two_pi_pos.ne' h'

/-! ### The product of the sphere and the circle -/

/-- The two-sphere. -/
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 - 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : PreconnectedSpace Sphere2 :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
    (by
      rw [← Module.finrank_eq_rank]
      norm_num) _ _)

/-- The foliation of `S² × S¹` by spheres. -/
noncomputable abbrev spheres : CodimensionFoliation 3 1 (Sphere2 × Circle) :=
  slices 3 Sphere2 Circle

/-- The foliation of `S² × S¹` by spheres is smooth, has a continuous tangent plane field, is
co-orientable and is taut in both senses, and one closed transversal meets all its leaves. -/
theorem spheres_taut :
    IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) spheres ∧
      HasContinuousTangentField ((𝓡 2).prod (𝓡 1)) spheres ∧ IsCoorientable spheres ∧
      IsTopologicallyTaut spheres ∧ IsTaut ((𝓡 2).prod (𝓡 1)) spheres ∧
      ∃ γ, IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1)) spheres γ ∧
        ∀ y, ∃ t, γ t ∈ leaf spheres y := by
  have hsm := isSmoothFoliation_slices 3 Sphere2 Circle
  have hleaf : ∀ p : Sphere2 × Circle, ∀ l : Sphere2, ∃ t, (l, loop t) ∈ leaf spheres p := by
    intro p l
    refine ⟨Complex.arg (p.2 : ℂ) / (2 * Real.pi), ?_⟩
    rw [leaf_productFoliation]
    show Circle.exp (2 * Real.pi * _) = p.2
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have l₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨hsm, hsm.hasContinuousTangentField, isCoorientable_slices_circle 3 Sphere2,
    fun p => ⟨_, (transversal_circle p.1).1, hleaf p p.1⟩,
    ⟨hsm.hasContinuousTangentField, fun p => ⟨_, (transversal_circle p.1).2, hleaf p p.1⟩⟩,
    ⟨_, (transversal_circle l₀).2, fun p => hleaf p l₀⟩⟩

/-- A curve once around is a closed transversal of period `1`; one that needs period `2` is
not. -/
theorem not_isClosedTransversal_half_speed (l : Sphere2) :
    ¬ IsClosedTransversal spheres (fun t => (l, Circle.exp (Real.pi * t))) ∧
      ¬ IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1)) spheres
        (fun t => (l, Circle.exp (Real.pi * t))) := by
  have key : ¬ Function.Periodic (fun t : ℝ => (l, Circle.exp (Real.pi * t))) 1 := fun h => by
    have h1 := congrArg (fun p : Sphere2 × Circle => (p.2 : ℂ)) (h 0)
    norm_num [Complex.exp_pi_mul_I] at h1
  exact ⟨fun h => key h.2.1, fun h => key h.2.2.1⟩

/-- The closed curve `exp (2πt - sin (2πt))` around the circle stops at `t = 0` without turning
back: it is topologically transverse to the spheres and is no `C¹` transversal. -/
theorem topological_not_C1_transversal (l : Sphere2) :
    IsClosedTransversal spheres
        (fun t => (l, Circle.exp (2 * Real.pi * t - Real.sin (2 * Real.pi * t)))) ∧
      ¬ IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1)) spheres
        (fun t => (l, Circle.exp (2 * Real.pi * t - Real.sin (2 * Real.pi * t)))) := by
  set g : ℝ → ℝ := fun t => 2 * Real.pi * t - Real.sin (2 * Real.pi * t) with hg
  have hmono : StrictMono g := fun a b h => by
    have h0 : 0 < 2 * Real.pi * b - 2 * Real.pi * a := by
      have := mul_lt_mul_of_pos_left h Real.two_pi_pos
      linarith
    have h1 : |Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)| <
        2 * Real.pi * b - 2 * Real.pi * a := by
      rw [Real.sin_sub_sin]
      set u := (2 * Real.pi * b - 2 * Real.pi * a) / 2 with hu
      have h2 : |Real.sin u| < u := by
        simpa [abs_of_pos (show 0 < u by positivity)] using
          Real.abs_sin_lt_abs (show u ≠ 0 by positivity)
      rw [abs_mul, abs_mul, abs_two]
      have h3 := mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg (Real.sin u)))
        (Real.abs_cos_le_one ((2 * Real.pi * b + 2 * Real.pi * a) / 2))
      linarith
    have := (abs_lt.1 h1).2
    simp only [hg]
    linarith
  have hper : Function.Periodic (Circle.exp ∘ g) 1 := circleExp_comp_periodic fun t => by
    simp only [hg, mul_add, mul_one, Real.sin_add_two_pi]
    ring
  refine ⟨isClosedTransversal_slices continuous_const (by fun_prop) (fun _ => rfl) hper
      fun t => injOn_circleExp_comp (by fun_prop) hmono t, ?_⟩
  have hd : HasDerivAt g 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    simpa [hg] using h1.fun_sub h1.sin
  have he : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 1 (Circle.exp ∘ g) 0 :=
    (contMDiff_circleExp.comp (show ContDiff ℝ 1 g by fun_prop).contMDiff).contMDiffAt
  exact not_isC1ClosedTransversal_of_velocity_eq_zero (t := 0) mdifferentiableAt_const
    (he.mdifferentiableAt one_ne_zero)
    ((mfderiv_circleExp_comp_eq_zero_iff hd.differentiableAt).2 hd.deriv)

noncomputable local instance : ChartedSpace (EuclideanSpace ℝ (Fin (2 - 1))) Circle :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)

local instance : IsManifold (𝓡 (2 - 1)) ∞ Circle :=
  inferInstanceAs (IsManifold (𝓡 1) ∞ Circle)

/-- In the torus foliated by circles, a circle in a leaf is no transversal. -/
theorem circle_in_leaf :
    ¬ IsClosedTransversal (slices 2 Circle Circle) (fun t => (loop t, (1 : Circle))) ∧
      ¬ IsC1ClosedTransversal ((𝓡 1).prod (𝓡 1)) (slices 2 Circle Circle)
        (fun t => (loop t, (1 : Circle))) := by
  refine ⟨not_isClosedTransversal_const (n := 2) loop 1,
    not_isC1ClosedTransversal_of_velocity_eq_zero (n := 2) (t := 0)
      ((contMDiff_circleExp (m := 1)).comp
        (contDiff_const.mul contDiff_id).contMDiff |>.mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const ?_⟩
  rw [mfderiv_const]
  rfl

/-! ### Where transversals are missing -/

theorem isClopen_chartAt_inr (y : Vec1) :
    IsClopen (chartAt Vec1 (Sum.inr y : Circle ⊕ Vec1)).source := by
  rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source,
    chartAt_self_eq]
  simpa using ⟨isClosed_range_inr, isOpen_range_inr⟩

/-- No continuously differentiable closed transversal meets a slice over a domain of a smooth
chart of the second factor that is open and closed: at a maximum of the coordinate its velocity
would be tangent to the slice. -/
theorem no_C1_transversal_of_isClopen {n : ℕ} {L C : Type*} [TopologicalSpace L]
    [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) L] [ChartedSpace Vec1 C]
    [T2Space L] [T2Space C] [SecondCountableTopology L] [SecondCountableTopology C]
    [IsManifold (𝓡 (n - 1)) ∞ L] [IsManifold (𝓡 1) ∞ C] {g : OpenPartialHomeomorph C Vec1}
    (hg : IsClopen g.source) (hg₁ : ContMDiffOn (𝓡 1) (𝓡 1) ∞ g g.source)
    (hg₂ : ContMDiffOn (𝓡 1) (𝓡 1) ∞ g.symm g.target) {γ : ℝ → L × C}
    (hγ : IsC1ClosedTransversal ((𝓡 (n - 1)).prod (𝓡 1)) (slices n L C) γ) (t₀ : ℝ) :
    (γ t₀).2 ∉ g.source := by
  intro h₀
  have hcont : Continuous γ := hγ.2.1.continuous
  have hall : ∀ s, (γ s).2 ∈ g.source := fun s =>
    (Set.eq_univ_iff_forall.1
      ((hg.preimage (continuous_snd.comp hcont)).eq_univ ⟨t₀, h₀⟩)) s
  set h : ℝ → ℝ := fun s => (g (γ s).2) 0 with hh'
  have hh : Continuous h :=
    continuous_coord.comp (g.continuousOn.comp_continuous (continuous_snd.comp hcont) hall)
  obtain ⟨t, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one' ℝ)) hh.continuousOn
  have hmax' : IsLocalMax h t := Eventually.of_forall fun s => by
    obtain ⟨u, hu, he⟩ := (show Function.Periodic h 1 from
      fun r => by simp only [hh', hγ.2.2.1 r]).exists_mem_Ico₀ one_pos s
    rw [he]
    exact hmax (Ico_subset_Icc_self hu)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) (fun s => (γ s).1) t :=
    (hγ.2.1.mdifferentiableAt one_ne_zero).fst
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (γ s).2) t :=
    (hγ.2.1.mdifferentiableAt one_ne_zero).snd
  have hgc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => g (γ s).2) t :=
    ((hg₁.contMDiffAt (g.open_source.mem_nhds (hall t))).mdifferentiableAt (by simp)).comp t hc
  have hhd : DifferentiableAt ℝ h t :=
    (EuclideanSpace.proj (0 : Fin 1) : Vec1 →L[ℝ] ℝ).differentiableAt.comp t
      hgc.differentiableAt
  have hzero : HasFDerivAt (fun s => g (γ s).2) (0 : ℝ →L[ℝ] Vec1) t := by
    have h1 := (vec : ℝ →L[ℝ] Vec1).hasFDerivAt.comp t hhd.hasFDerivAt
    rw [hmax'.fderiv_eq_zero, ContinuousLinearMap.comp_zero] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (vec_zero_eq _).symm)
  have hsymm : MDifferentiableAt (𝓡 1) (𝓡 1) g.symm (g (γ t).2) :=
    (hg₂.contMDiffAt (g.open_target.mem_nhds (g.map_source (hall t)))).mdifferentiableAt (by simp)
  refine not_isC1ClosedTransversal_of_velocity_eq_zero hl hc ?_ hγ
  have heq : (g.symm ∘ fun s => g (γ s).2) = fun s => (γ s).2 :=
    funext fun s => g.left_inv (hall s)
  rw [← heq]
  refine (mfderiv_comp_apply t hsymm hgc (1 : ℝ)).trans ?_
  rw [mfderiv_eq_fderiv, hzero.fderiv]
  exact map_zero _

/-- The horizontal planes of space have no closed transversal, topological or continuously
differentiable, and the foliation by them is not taut. -/
theorem horizontalPlanes :
    (∀ γ, ¬ IsClosedTransversal (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) γ) ∧
      ¬ IsTopologicallyTaut (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) := by
  have h : ∀ γ, ¬ IsClosedTransversal (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) γ :=
    fun γ hγ => no_transversal_of_isClopen (n := 3) (g := OpenPartialHomeomorph.refl Vec1)
      isClopen_univ hγ 0 (mem_univ _)
  exact ⟨h, fun ht => (ht (0, 0)).elim fun γ hγ => h γ hγ.1⟩

/-- Although the horizontal planes of space are a smooth foliation, it is not taut, and a
vertical line, not being closed, is no transversal. -/
theorem horizontalPlanes_C1 :
    IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) ∧
      (∀ γ, ¬ IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1))
        (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) γ) ∧
      ¬ IsTaut ((𝓡 2).prod (𝓡 1)) (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) ∧
      ¬ IsClosedTransversal (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) (fun t => (0, vec t)) := by
  have h : ∀ γ, ¬ IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1))
      (slices 3 (EuclideanSpace ℝ (Fin 2)) Vec1) γ := fun γ hγ =>
    no_C1_transversal_of_isClopen (n := 3) (g := OpenPartialHomeomorph.refl Vec1)
      isClopen_univ contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn hγ 0 (mem_univ _)
  exact ⟨isSmoothFoliation_slices 3 _ _, h, fun ht => (ht.2 (0, 0)).elim fun γ hγ => h γ hγ.1,
    horizontalPlanes.1 _⟩

/-- In the product of the plane with a circle and a line, a leaf over the circle meets a closed
transversal and a leaf over the line meets none: the foliation is not taut. -/
theorem some_leaves :
    (∃ γ, IsClosedTransversal (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Vec1)) γ) ∧
      ¬ IsTopologicallyTaut (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Vec1)) := by
  refine ⟨⟨_, isClosedTransversal_slices (n := 3) (l := fun _ => (0 : EuclideanSpace ℝ (Fin 2)))
    (c := fun t => (Sum.inl (loop t) : Circle ⊕ Vec1)) continuous_const
    (continuous_inl.comp continuous_loop) (fun _ => rfl) (periodic_loop.comp _) fun t => ?_⟩,
    fun h => ?_⟩
  · obtain ⟨δ, hδ, hi⟩ := injOn_circleExp_comp (g := fun t => 2 * Real.pi * t) (by fun_prop)
      (fun a b h => mul_lt_mul_of_pos_left h Real.two_pi_pos) t
    exact ⟨δ, hδ, fun a ha b hb hab => hi ha hb (Sum.inl_injective hab)⟩
  obtain ⟨γ, hγ, t, ht⟩ := h (0, Sum.inr 0)
  rw [leaf_productFoliation] at ht
  have ht' : (γ t).2 = Sum.inr 0 := ht
  exact no_transversal_of_isClopen (n := 3) (isClopen_chartAt_inr 0) hγ t
    (ht' ▸ mem_chart_source _ _)

/-- With the circle and the line there are leaves with and without a continuously
differentiable closed transversal, so the foliation is not taut. -/
theorem some_leaves_C1 :
    (∃ γ, IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1))
      (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Vec1)) γ) ∧
      ¬ IsTaut ((𝓡 2).prod (𝓡 1)) (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Vec1)) := by
  refine ⟨⟨_, isC1ClosedTransversal_slices (n := 3) (l := fun _ => (0 : EuclideanSpace ℝ (Fin 2)))
    (c := fun t => (Sum.inl (loop t) : Circle ⊕ Vec1)) contMDiff_const
    (ContMDiff.inl.comp
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))
    (fun _ => rfl) (periodic_loop.comp _) fun t h => ?_⟩, fun h => ?_⟩
  · have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (Sum.inl (loop s) : Circle ⊕ Vec1)) t :=
      (ContMDiff.inl.comp (contMDiff_circleExp.comp
        (contDiff_const.mul contDiff_id).contMDiff) : ContMDiff _ _ 1 _).mdifferentiableAt
          one_ne_zero
    have he : MDifferentiableAt (𝓡 1) (𝓡 1) (Sum.elim (fun z : Circle => z) fun _ : Vec1 => 1)
        (Sum.inl (loop t)) :=
      (ContMDiff.sumElim contMDiff_id contMDiff_const : ContMDiff _ _ 1 _).mdifferentiableAt
        one_ne_zero
    have h0 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) loop t (1 : ℝ) : Vec1) = 0 :=
      (mfderiv_comp_apply t he hi (1 : ℝ)).trans ((congrArg _ h).trans (map_zero _))
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h' := (mfderiv_circleExp_comp_eq_zero_iff hd.differentiableAt).1 h0
    rw [hd.deriv] at h'
    exact Real.two_pi_pos.ne' h'
  obtain ⟨γ, hγ, t, ht⟩ := h.2 (0, Sum.inr 0)
  rw [leaf_productFoliation] at ht
  have ht' : (γ t).2 = Sum.inr 0 := ht
  exact no_C1_transversal_of_isClopen (n := 3) (isClopen_chartAt_inr 0) contMDiffOn_chart
    contMDiffOn_chart_symm hγ t (ht' ▸ mem_chart_source _ _)

/-- In the product of the plane with two circles every leaf meets a closed transversal, and no
transversal meets all of them. -/
theorem two_circles :
    IsTopologicallyTaut (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) ∧
      ¬ ∃ γ, IsClosedTransversal (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) γ ∧
        ∀ y, ∃ t, γ t ∈ leaf (slices 3 (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) y := by
  have hinj : ∀ t, ∃ δ > 0, InjOn loop (Ioo (t - δ) (t + δ)) := fun t =>
    injOn_circleExp_comp (g := fun t => 2 * Real.pi * t) (by fun_prop)
      (fun a b h => mul_lt_mul_of_pos_left h Real.two_pi_pos) t
  have hreach : ∀ c : Circle, loop (Complex.arg (c : ℂ) / (2 * Real.pi)) = c := fun c => by
    show Circle.exp (2 * Real.pi * _) = c
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  refine ⟨fun p => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
  · rcases hp : p.2 with c | c
    · refine ⟨_, isClosedTransversal_slices (n := 3) (c := Sum.inl ∘ loop)
        (continuous_const (y := p.1)) (continuous_inl.comp continuous_loop) (fun _ => rfl)
        (periodic_loop.comp _) (fun t => (hinj t).imp fun δ hδ => ⟨hδ.1, fun a ha b hb hab =>
          hδ.2 ha hb (Sum.inl_injective hab)⟩), Complex.arg (c : ℂ) / (2 * Real.pi), ?_⟩
      rw [leaf_productFoliation, mem_ofPred_eq, hp]
      exact congrArg Sum.inl (hreach c)
    · refine ⟨_, isClosedTransversal_slices (n := 3) (c := Sum.inr ∘ loop)
        (continuous_const (y := p.1)) (continuous_inr.comp continuous_loop) (fun _ => rfl)
        (periodic_loop.comp _) (fun t => (hinj t).imp fun δ hδ => ⟨hδ.1, fun a ha b hb hab =>
          hδ.2 ha hb (Sum.inr_injective hab)⟩), Complex.arg (c : ℂ) / (2 * Real.pi), ?_⟩
      rw [leaf_productFoliation, mem_ofPred_eq, hp]
      exact congrArg Sum.inr (hreach c)
  obtain ⟨t₁, h₁⟩ := h (0, Sum.inl 1)
  obtain ⟨t₂, h₂⟩ := h (0, Sum.inr 1)
  rw [leaf_productFoliation] at h₁ h₂
  have hU := (IsClopen.preimage (s := range (Sum.inl : Circle → Circle ⊕ Circle))
    ⟨isClosed_range_inl, isOpen_range_inl⟩ (continuous_snd.comp hγ.1)).eq_univ
    ⟨t₁, ⟨1, h₁.symm⟩⟩
  obtain ⟨c, hc⟩ := Set.eq_univ_iff_forall.1 hU t₂
  exact Sum.inl_ne_inr (hc.trans h₂)

/-! ### A foliation that is not co-orientable -/

/-- The transverse coordinate of a chart, read after squaring. -/
noncomputable def height
    (φ : OpenPartialHomeomorph puncturedComplexPlane (EuclideanSpace ℝ (Fin (2 - 1)) × Vec1))
    (z : puncturedComplexPlane) : ℝ :=
  (φ (planeSquare z)).2 0

theorem continuous_planeSquare : Continuous planeSquare :=
  ((continuous_pow 2).comp continuous_subtype_val).subtype_mk _

/-- Near a point, the transverse coordinate of a chart after squaring increases with the
imaginary part or decreases with it. -/
theorem height_monotone
    {φ : OpenPartialHomeomorph puncturedComplexPlane (EuclideanSpace ℝ (Fin (2 - 1)) × Vec1)}
    (hφ : φ ∈ rootFoliation.charts) {v : puncturedComplexPlane} (hv : planeSquare v ∈ φ.source) :
    (∀ᶠ z in 𝓝 (v, v), (z.1 : ℂ).im < (z.2 : ℂ).im → height φ z.1 < height φ z.2) ∨
      (∀ᶠ z in 𝓝 (v, v), (z.1 : ℂ).im < (z.2 : ℂ).im → height φ z.2 < height φ z.1) := by
  obtain ⟨e, hve, he⟩ := exists_branch v.2
  set ψ := rootChart e
  have hsq : planeSquare v ∈ ψ.source := mem_source_rootChart.2
    (show ((v : ℂ) ^ 2) ∈ e.target from he (v : ℂ) ▸ e.map_source hve)
  have hval : ∀ z : puncturedComplexPlane, (z : ℂ) ∈ e.source → ψ (planeSquare z) =
      rootModel (z : ℂ) := fun z hz =>
    congrArg rootModel ((congrArg e.symm (he (z : ℂ)).symm).trans (e.left_inv hz))
  have hp : ψ (planeSquare v) ∈ (ψ.symm.trans φ).source := by
    refine ⟨ψ.map_source hsq, ?_⟩
    show ψ.symm (ψ (planeSquare v)) ∈ φ.source
    rw [ψ.left_inv hsq]
    exact hv
  obtain ⟨g, -, hg, hge⟩ := rootFoliation.symm_trans_mem
    (Atlas.charts_subset_charts_toManifold _ ⟨e, he, rfl⟩) hφ _ hp
  have hev : ∀ᶠ z : puncturedComplexPlane in 𝓝 v, height φ z = g (vec (z : ℂ).im) 0 := by
    have h1 : ContinuousAt (fun z => ψ (planeSquare z)) v :=
      (ψ.continuousAt hsq).comp continuous_planeSquare.continuousAt
    filter_upwards [h1.eventually hge,
      continuous_planeSquare.continuousAt.eventually (ψ.open_source.mem_nhds hsq),
      continuous_subtype_val.continuousAt.eventually (e.open_source.mem_nhds hve)] with z hz
        hz' hz''
    rw [hval z hz''] at hz
    rw [height]
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hval z hz'', ψ.left_inv hz'] at hz
    rw [hz, hval z hz'']
    rfl
  rw [hval v hve] at hg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((vec.continuous.continuousAt (x := (v : ℂ).im)).eventually (g.open_source.mem_nhds hg))
  have hmem : ∀ y ∈ Ioo ((v : ℂ).im - r) ((v : ℂ).im + r), vec y ∈ g.source := fun y hy => hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hnear : ∀ᶠ z : puncturedComplexPlane in 𝓝 v, (z : ℂ).im ∈
      Ioo ((v : ℂ).im - r) ((v : ℂ).im + r) :=
    (Complex.continuous_im.comp continuous_subtype_val).continuousAt.eventually
      (Ioo_mem_nhds (by simp only [Function.comp_apply]; linarith)
        (by simp only [Function.comp_apply]; linarith))
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (f := fun y => g (vec y) 0)
    (show (v : ℂ).im - r < (v : ℂ).im + r by linarith)
    (continuous_coord.comp_continuousOn (g.continuousOn.comp vec.continuous.continuousOn hmem))
    (fun a ha b hb hab => vec.injective (g.injOn (hmem a ha) (hmem b hb) (by
      rw [← vec_zero_eq (g (vec a)), ← vec_zero_eq (g (vec b))]; exact congrArg vec hab)))
    with hm | hm
  · refine Or.inl ?_
    filter_upwards [(hev.and hnear).prodMk_nhds (hev.and hnear)] with z hz hlt
    rw [hz.1.1, hz.2.1]
    exact hm hz.1.2 hz.2.2 hlt
  · refine Or.inr ?_
    filter_upwards [(hev.and hnear).prodMk_nhds (hev.and hnear)] with z hz hlt
    rw [hz.1.1, hz.2.1]
    exact hm hz.1.2 hz.2.2 hlt

/-- The foliation of the punctured plane by the images of horizontal lines under squaring is not
co-orientable: going around the hole turns the transverse direction. -/
theorem not_isCoorientable_rootFoliation : ¬ IsCoorientable rootFoliation := by
  rintro ⟨S, hS, hcov, hpres⟩
  let P : puncturedComplexPlane → Prop := fun v => ∃ φ ∈ S, planeSquare v ∈ φ.source ∧
    ∀ᶠ z in 𝓝 (v, v), (z.1 : ℂ).im < (z.2 : ℂ).im → height φ z.1 < height φ z.2
  let Q : puncturedComplexPlane → Prop := fun v => ∃ φ ∈ S, planeSquare v ∈ φ.source ∧
    ∀ᶠ z in 𝓝 (v, v), (z.1 : ℂ).im < (z.2 : ℂ).im → height φ z.2 < height φ z.1
  have hcover : ∀ v, P v ∨ Q v := fun v => by
    obtain ⟨φ, hφ, hv⟩ := hcov (planeSquare v)
    exact (height_monotone (hS hφ) hv).imp (fun h => ⟨φ, hφ, hv, h⟩) fun h => ⟨φ, hφ, hv, h⟩
  have hdisj : ∀ v, P v → Q v → False := by
    rintro v ⟨φ, hφ, hvφ, hup⟩ ⟨ψ, hψ, hvψ, hdown⟩
    have hp : φ (planeSquare v) ∈ (φ.symm.trans ψ).source := by
      refine ⟨φ.map_source hvφ, ?_⟩
      show φ.symm (φ (planeSquare v)) ∈ ψ.source
      rw [φ.left_inv hvφ]
      exact hvψ
    obtain ⟨U, hU, hmono⟩ := hpres φ hφ ψ hψ _ hp
    have hnear : ∀ᶠ z : puncturedComplexPlane in 𝓝 v, φ (planeSquare z) ∈ U ∧
        planeSquare z ∈ φ.source :=
      (((φ.continuousAt hvφ).comp continuous_planeSquare.continuousAt).eventually hU).and
        (continuous_planeSquare.continuousAt.eventually (φ.open_source.mem_nhds hvφ))
    have hall := (hup.and hdown).and (hnear.prodMk_nhds hnear)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
    obtain ⟨A, hA, B, hB, hAB⟩ := hall
    have hzB : Subtype.val '' {z | B z} ∈ 𝓝 (v : ℂ) :=
      puncturedComplexPlane.2.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hB
    have hshift : Tendsto (fun ε : ℝ => (v : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝 (v : ℂ)) := by
      have hc : Continuous fun ε : ℝ => (v : ℂ) + ε * Complex.I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨b, hb, hbε⟩, hε⟩ := ((hshift.eventually hzB).and self_mem_nhdsWithin).exists
    have him : (v : ℂ).im < (b : ℂ).im := by
      rw [hbε]; simpa using hε
    obtain ⟨⟨hu, hd⟩, ⟨hvU, hvS⟩, hbU, hbS⟩ := hAB hA.self_of_nhds hb
    have h1 := hmono _ hvU _ hbU (hu him)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hvS,
      φ.left_inv hbS] at h1
    exact lt_asymm h1 (hd him)
  have hopen : IsOpen {v | P v} ∧ IsOpen {v | Q v} := by
    constructor <;>
    · refine isOpen_iff_eventually.2 fun v ⟨φ, hφ, hv, h⟩ => ?_
      filter_upwards [(continuous_id.prodMk continuous_id).continuousAt.eventually
        (eventually_eventually_nhds.2 h),
        continuous_planeSquare.continuousAt.eventually (φ.open_source.mem_nhds hv)] with z hz hz'
      exact ⟨φ, hφ, hz', hz⟩
  have hflip : ∀ (R : ℝ → ℝ → Prop) φ, ∀ v w : puncturedComplexPlane, (w : ℂ) = - (v : ℂ) →
      (∀ᶠ z in 𝓝 (v, v), (z.1 : ℂ).im < (z.2 : ℂ).im → R (height φ z.1) (height φ z.2)) →
      planeSquare w = planeSquare v ∧
        ∀ᶠ z in 𝓝 (w, w), (z.1 : ℂ).im < (z.2 : ℂ).im → R (height φ z.2) (height φ z.1) := by
    intro R φ v w hw h
    have hsq : ∀ a b : puncturedComplexPlane, (a : ℂ) = - (b : ℂ) → planeSquare a = planeSquare b :=
        fun a b hab =>
      Subtype.ext (by simp [planeSquare, hab])
    refine ⟨hsq w v hw, ?_⟩
    let neg : puncturedComplexPlane → puncturedComplexPlane :=
      fun z => ⟨-(z : ℂ), neg_ne_zero.2 z.2⟩
    have hneg : Continuous neg := continuous_subtype_val.neg.subtype_mk _
    have hnw : neg w = v := Subtype.ext (by simp [neg, hw])
    have hc :
        Tendsto (fun z : puncturedComplexPlane × puncturedComplexPlane => (neg z.2, neg z.1))
          (𝓝 (w, w))
        (𝓝 (v, v)) := by
      have h2 : Continuous fun z : puncturedComplexPlane × puncturedComplexPlane =>
          (neg z.2, neg z.1) := by
        fun_prop
      simpa [hnw] using h2.tendsto (w, w)
    filter_upwards [hc.eventually h] with z hz hlt
    have h3 := hz (by simp only [neg, Complex.neg_im]; linarith)
    unfold height at h3 ⊢
    rwa [hsq (neg z.2) z.2 rfl, hsq (neg z.1) z.1 rfl] at h3
  have hconn : PreconnectedSpace puncturedComplexPlane :=
    isPreconnected_iff_preconnectedSpace.1
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  let one : puncturedComplexPlane := ⟨1, one_ne_zero⟩
  let negOne : puncturedComplexPlane := ⟨-1, neg_ne_zero.2 one_ne_zero⟩
  obtain ⟨v, -, hPv, hQv⟩ :
      ((univ : Set puncturedComplexPlane) ∩ ({v | P v} ∩ {v | Q v})).Nonempty := by
    refine hconn.isPreconnected_univ _ _ hopen.1 hopen.2 (fun v _ => hcover v) ?_ ?_
    · rcases hcover one with h | ⟨φ, hφ, hv, hev⟩
      · exact ⟨one, trivial, h⟩
      · obtain ⟨hs, hev'⟩ := hflip (fun a b => b < a) φ one negOne rfl hev
        exact ⟨negOne, trivial, φ, hφ, hs ▸ hv, hev'⟩
    · rcases hcover one with ⟨φ, hφ, hv, hev⟩ | h
      · obtain ⟨hs, hev'⟩ := hflip (fun a b => a < b) φ one negOne rfl hev
        exact ⟨negOne, trivial, φ, hφ, hs ▸ hv, hev'⟩
      · exact ⟨one, trivial, h⟩
  exact hdisj v hPv hQv

/-! ### Foliations of the plane without a continuous tangent field or without smooth charts -/

/-- Cusped leaves, given by a chart with smooth inverse, have no continuous tangent field. -/
theorem cusps_no_tangentField :
    ¬ HasContinuousTangentField 𝓘(ℝ, ℝ × ℝ) (levelFoliation cuspCurves) := fun h =>
  let ⟨_, hφ, h0, hC⟩ := h 0
  not_plaques_immersed_of_cusp cusp_cuspCurves hφ h0 hC.1

/-- A foliation with cusped leaves is not smooth, although a chart of it has smooth inverse. -/
theorem cusps_not_smooth : ¬ IsSmoothFoliation 𝓘(ℝ, ℝ × ℝ) (levelFoliation cuspCurves) :=
  fun h => cusps_no_tangentField h.hasContinuousTangentField

/-- A foliation with cusped leaves is not smooth, although it has a smooth chart. -/
theorem cubic_not_smooth : ¬ IsSmoothFoliation 𝓘(ℝ, ℝ × ℝ) (levelFoliation cubicCurves) :=
  fun h => let ⟨_, hφ, h0, hC⟩ := h.hasContinuousTangentField 0
    not_plaques_immersed_of_cusp cusp_cubicCurves hφ h0 hC.1

/-- Differentiable leaves with a slope that is not continuous give no continuous tangent
field. -/
theorem kinks_no_tangentField :
    ¬ HasContinuousTangentField 𝓘(ℝ, ℝ × ℝ) (levelFoliation kinkedCurves) := fun h =>
  let ⟨_, hφ, h0, hC⟩ := h 0
  not_plaques_C1_kinkedCurves hφ h0 hC

/-- Without a continuous tangent field there is no `C¹` transversal, not even vacuously at a
point that no chart with `C¹` plaques contains. -/
theorem cusps_no_transversal :
    ¬ IsC1ClosedTransversal 𝓘(ℝ, ℝ × ℝ) (levelFoliation cuspCurves) (fun _ => (0 : ℝ × ℝ)) :=
  fun h => cusps_no_tangentField h.1

/-- The foliation by the curves `y = c + x |x|` has a continuous tangent field and is not
smooth. -/
theorem once_differentiable :
    HasContinuousTangentField 𝓘(ℝ, ℝ × ℝ) (levelFoliation onceDifferentiableCurves) ∧
      ¬ IsSmoothFoliation 𝓘(ℝ, ℝ × ℝ) (levelFoliation onceDifferentiableCurves) := by
  have habs : ContDiff ℝ 1 fun x : ℝ => x * |x| := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hasDerivAt_mul_abs x).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| from
      funext fun x => (hasDerivAt_mul_abs x).deriv]
    fun_prop
  exact ⟨fun x => ⟨_, mem_charts_levelFoliation _, mem_univ x, isLeafwiseC1Chart_of_contMDiffOn
      (contDiff_fst.prodMk (contDiff_snd.sub (habs.comp contDiff_fst))).contMDiff.contMDiffOn
      (contDiff_fst.prodMk (contDiff_snd.add (habs.comp contDiff_fst))).contMDiff.contMDiffOn⟩,
    fun h => let ⟨_, hφ, h0, h1, h2⟩ := h 0
      not_contMDiffOn_symm_onceDifferentiableCurves hφ h0 h1 h2⟩

/-! ### Two clauses that are redundant -/

/-- When every point has a transversal through its leaf, the tangent field is there already. -/
theorem isTaut_iff {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    [TopologicalSpace M] {I : ModelWithCorners ℝ V H} [ChartedSpace H M] [IsManifold I 1 M]
    {n : ℕ} (F : CodimensionFoliation n 1 M) :
    IsTaut I F ↔ ∀ x, ∃ γ, IsC1ClosedTransversal I F γ ∧ ∃ t, γ t ∈ leaf F x :=
  ⟨fun h => h.2, fun h => ⟨fun x => (h x).choose_spec.1.1 x, h⟩⟩

/-! ### The forms of the sources -/

section Sources

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- On a compact connected space, every leaf meets a closed transversal exactly when one closed
transversal meets every leaf: the two usual definitions of tautness agree. -/
theorem isTopologicallyTaut_iff_exists_one [CompactSpace M] [ConnectedSpace M]
    (F : CodimensionFoliation n 1 M) :
    IsTopologicallyTaut F ↔ ∃ γ, IsClosedTransversal F γ ∧ ∀ x, ∃ t, γ t ∈ leaf F x :=
  ⟨exists_transversal_all_leaves, fun ⟨γ, hγ, h⟩ x => ⟨γ, hγ, h x⟩⟩

/-- **Transverse orientations.** Let charts that cover a compact connected space orient the lines
transverse to the leaves. The foliation is topologically taut exactly when one closed curve that
crosses the leaves everywhere in the positive direction meets all of them. -/
theorem isTopologicallyTaut_iff_exists_increasing [CompactSpace M] [ConnectedSpace M]
    {F : CodimensionFoliation n 1 M}
    {S : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × Vec1))} (hS : S ⊆ F.charts)
    (hcov : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) :
    IsTopologicallyTaut F ↔ ∃ γ, IsClosedTransversal F γ ∧
      (∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
        StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))) ∧
      ∀ x, ∃ t, γ t ∈ leaf F x :=
  FurtherNotions.isTopologicallyTaut_iff_exists_increasing hS hcov hdir

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [ChartedSpace H M]

/-- A taut foliation is topologically taut, and on a compact connected space one closed
transversal then meets every leaf. -/
theorem isTopologicallyTaut_of_isTaut [IsManifold I 1 M] {F : CodimensionFoliation n 1 M}
    (h : IsTaut I F) :
    IsTopologicallyTaut F ∧ (CompactSpace M → ConnectedSpace M →
      ∃ γ, IsClosedTransversal F γ ∧ ∀ x, ∃ t, γ t ∈ leaf F x) := by
  have ht : ∀ x, ∃ γ, IsClosedTransversal F γ ∧ ∃ t, γ t ∈ leaf F x := fun x =>
    (h.2 x).imp fun γ hγ => ⟨hγ.1.isClosedTransversal, hγ.2⟩
  exact ⟨ht, fun _ _ => exists_transversal_all_leaves ht⟩

/-- With continuously differentiable charts a foliation is taut exactly when it is topologically
taut: a closed transversal can be made differentiable, so that it still meets the same leaves. -/
theorem isTaut_iff_isTopologicallyTaut [IsManifold I 1 M] {F : CodimensionFoliation n 1 M}
    (hF : ∀ x, ∃ φ ∈ F.charts, x ∈ φ.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) 1 φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) I 1 φ.symm φ.target) :
    IsTaut I F ↔ IsTopologicallyTaut F :=
  FurtherNotions.isTaut_iff_isTopologicallyTaut fun x =>
    let ⟨φ, hφ, hx, h₁, h₂⟩ := hF x
    ⟨φ, ⟨hφ, h₁, h₂⟩, hx⟩

/-- On a closed connected manifold of dimension at least three, a foliation with continuously
differentiable charts is taut exactly when some embedded circle, everywhere transverse to the
leaves, meets every leaf. -/
theorem isTaut_iff_exists_embedded_circle [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M]
    (hn : 3 ≤ n) {F : CodimensionFoliation n 1 M}
    (hF : ∀ x, ∃ φ ∈ F.charts, x ∈ φ.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) 1 φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) I 1 φ.symm φ.target) :
    IsTaut I F ↔ ∃ c : AddCircle (1 : ℝ) → M, _root_.Topology.IsEmbedding c ∧
      IsC1ClosedTransversal I F (fun t : ℝ => c t) ∧ ∀ x, ∃ s, c s ∈ leaf F x :=
  FurtherNotions.isTaut_iff_exists_isEmbedding hn fun x =>
    let ⟨φ, hφ, hx, h₁, h₂⟩ := hF x
    ⟨φ, ⟨hφ, h₁, h₂⟩, hx⟩

/-- A smooth foliation is co-orientable exactly when it has a smooth vector field that is nowhere
tangent to the leaves. -/
theorem isCoorientable_iff_transverse_vectorField [IsManifold I ∞ M] [FiniteDimensional ℝ V]
    {F : CodimensionFoliation n 1 M} (hF : IsSmoothFoliation I F) :
    IsCoorientable F ↔ ∃ X : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (Bundle.TotalSpace.mk x (X x) : TangentBundle I M)) ∧
      ∀ φ ∈ F.charts, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) ∞ φ φ.source →
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × Vec1) I ∞ φ.symm φ.target →
        ∀ x ∈ φ.source, (X x : V) ∉ Set.range fun u : EuclideanSpace ℝ (Fin (n - 1)) =>
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
            (fun u => φ.symm (u, (φ x).2)) (φ x).1 u : V) := by
  rw [isCoorientable_iff_exists_transverse_field hF]
  exact exists_congr fun X => and_congr_right fun _ =>
    ⟨fun h φ h1 h2 h3 => h φ ⟨h1, h2, h3⟩, fun h φ hφ => h φ hφ.1 hφ.2.1 hφ.2.2⟩

variable [IsManifold I ∞ M] {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A smooth foliation has `C¹` leaves with a continuous tangent plane field. -/
theorem hasContinuousTangentField_of_isSmoothFoliation {F : (horizontal E N).Manifold M}
    (h : IsSmoothFoliation I F) : HasContinuousTangentField I F :=
  h.hasContinuousTangentField

/-- A foliation is smooth exactly when an atlas of it consists of diffeomorphisms, with smooth
transition maps; that atlas can then be taken maximal, containing every diffeomorphic chart whose
transitions with it keep the slices. -/
theorem isSmoothFoliation_iff_maximal_atlas (F : (horizontal E N).Manifold M) :
    let diffeo := {φ : OpenPartialHomeomorph M (E × N) |
      ContMDiffOn I 𝓘(ℝ, E × N) ∞ φ φ.source ∧ ContMDiffOn 𝓘(ℝ, E × N) I ∞ φ.symm φ.target}
    IsSmoothFoliation I F ↔ ∃ A : (horizontal E N).Atlas M,
      F.atlasClass = Quot.mk _ A ∧ (∀ φ ∈ A.charts, φ ∈ diffeo) ∧
      (∀ φ ∈ A.charts, ∀ ψ ∈ A.charts,
        ContDiffOn ℝ ∞ (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
      ∀ ψ ∈ diffeo, (∀ φ ∈ A.charts, φ.symm.trans ψ ∈ horizontal E N) → ψ ∈ A.charts := by
  constructor
  · intro h
    let A : (horizontal E N).Atlas M :=
      ⟨{φ | φ ∈ F.charts ∧ ContMDiffOn I 𝓘(ℝ, E × N) ∞ φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E × N) I ∞ φ.symm φ.target},
        fun x => let ⟨φ, hφ, hx, h1, h2⟩ := h x; ⟨φ, ⟨hφ, h1, h2⟩, hx⟩,
        fun φ hφ ψ hψ => F.symm_trans_mem hφ.1 hψ.1⟩
    obtain ⟨B, hB⟩ := Quot.exists_rep F.atlasClass
    have hBF : B.charts ⊆ F.charts := fun φ hφ => ⟨B, hB, hφ⟩
    have hAB : A.Compatible B := fun φ hφ ψ hψ => F.symm_trans_mem
      (hφ.elim (fun h => h.1) fun h => hBF h) (hψ.elim (fun h => h.1) fun h => hBF h)
    refine ⟨A, hB.symm.trans (Quot.sound hAB).symm, fun φ hφ => hφ.2, fun φ hφ ψ hψ => ?_,
      fun ψ hd hc => ⟨?_, hd⟩⟩
    · exact contMDiffOn_iff_contDiffOn.1
        (hψ.2.1.comp (hφ.2.2.mono fun z hz => hz.1) fun z hz => hz.2)
    · refine mem_charts_of_symm_trans_mem F fun χ hχ z hz => ?_
      obtain ⟨φ, ⟨hφ, h3, h4⟩, hx⟩ := A.2.1 (χ.symm z)
      obtain ⟨g₁, -, hg₁, he₁⟩ := F.symm_trans_mem hχ hφ z ⟨hz.1, hx⟩
      obtain ⟨g₂, -, hg₂, he₂⟩ := hc φ ⟨hφ, h3, h4⟩ (φ (χ.symm z))
        ⟨φ.map_source hx, show φ.symm (φ (χ.symm z)) ∈ ψ.source by
          rw [φ.left_inv hx]; exact hz.2⟩
      have hz₁ : g₁ z.2 = (φ (χ.symm z)).2 := he₁.self_of_nhds.symm
      refine ⟨g₁.trans g₂, mem_univ _, ⟨hg₁, show g₁ z.2 ∈ g₂.source from hz₁ ▸ hg₂⟩, ?_⟩
      filter_upwards [he₁, ((φ.continuousAt hx).comp (χ.continuousAt_symm hz.1)).eventually he₂,
        (χ.continuousAt_symm hz.1).eventually (φ.open_source.mem_nhds hx)] with q h5 h6 h7
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv h7] at h5 h6 ⊢
      rw [h6, h5]
  · rintro ⟨A, hA, hsm, -, -⟩ x
    obtain ⟨φ, hφ, hx⟩ := A.2.1 x
    exact ⟨φ, ⟨A, hA.symm, hφ⟩, hx, hsm φ hφ⟩

end Sources

/-! ### Reeb components -/

attribute [local instance] finrank_reebSpace in
/-- A closed manifold with a foliation that is not taut: the foliation of `S² × S¹` by two Reeb
components is smooth and co-orientable, but no closed transversal meets its torus leaf. -/
theorem reebFoliation_not_taut :
    IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) reebFoliation ∧ IsCoorientable reebFoliation ∧
      ¬ IsTopologicallyTaut reebFoliation ∧ ¬ IsTaut ((𝓡 2).prod (𝓡 1)) reebFoliation :=
  ⟨isSmoothFoliation_reebFoliation, isCoorientable_reebFoliation,
    not_isTopologicallyTaut_reebFoliation,
    fun h => not_isTopologicallyTaut_reebFoliation (isTopologicallyTaut_of_isTaut h).1⟩

/-- A taut foliation of a three-manifold has no Reeb component. -/
theorem not_isReebComponent_of_isTopologicallyTaut {M : Type*} [TopologicalSpace M]
    {F : CodimensionFoliation 3 1 M} (h : IsTopologicallyTaut F) (j : ReebSphere × Circle → M) :
    ¬ FurtherNotions.IsReebComponent F j :=
  fun hj => hj.not_isTopologicallyTaut h

/-! ### Three examples written out -/

/-- **Foliations of the plane, written out.** The foliation with the global chart inverse to
`(u, c) ↦ (u³, c + u²)`, whose leaves have cusps, has no continuous tangent field; the one with
the global chart `(x, y) ↦ (x, y - x |x|)` has one and is not smooth. -/
theorem exists_plane_foliations :
    (∃ F : (horizontal ℝ ℝ).Manifold (ℝ × ℝ), ∃ Φ : ℝ × ℝ ≃ₜ ℝ × ℝ,
      Φ.toOpenPartialHomeomorph ∈ F.charts ∧ (∀ u c, Φ.symm (u, c) = (u ^ 3, c + u ^ 2)) ∧
        ¬ HasContinuousTangentField 𝓘(ℝ, ℝ × ℝ) F) ∧
      ∃ F : (horizontal ℝ ℝ).Manifold (ℝ × ℝ), ∃ Φ : ℝ × ℝ ≃ₜ ℝ × ℝ,
        Φ.toOpenPartialHomeomorph ∈ F.charts ∧ (∀ x y, Φ (x, y) = (x, y - x * |x|)) ∧
          HasContinuousTangentField 𝓘(ℝ, ℝ × ℝ) F ∧ ¬ IsSmoothFoliation 𝓘(ℝ, ℝ × ℝ) F :=
  ⟨⟨_, cuspCurves, mem_charts_levelFoliation _, fun _ _ => rfl, cusps_no_tangentField⟩,
    _, onceDifferentiableCurves, mem_charts_levelFoliation _, fun _ _ => rfl, once_differentiable⟩

/-- **The square root, written out.** The punctured plane has a foliation with charts given by
the real and the imaginary part of the branches of the square root; it is not co-orientable. -/
theorem exists_squareRoot_foliation :
    ∃ F : CodimensionFoliation 2 1 ({0}ᶜ : Set ℂ),
      (∀ w, ∃ φ ∈ F.charts, w ∈ φ.source ∧
        ∀ z ∈ φ.source, ((φ z).1 0 + (φ z).2 0 * Complex.I) ^ 2 = (z : ℂ)) ∧
      ¬ IsCoorientable F := by
  refine ⟨rootFoliation, fun w => ?_, not_isCoorientable_rootFoliation⟩
  obtain ⟨φ, hφ, hw⟩ := rootAtlas.2.1 w
  refine ⟨φ, Atlas.charts_subset_charts_toManifold _ hφ, hw, fun z hz => ?_⟩
  obtain ⟨e, he, rfl⟩ := hφ
  have h : e.symm (z : ℂ) ^ 2 = z := by rw [← he, e.right_inv (mem_source_rootChart.1 hz)]
  rw [← h]
  exact congrArg (· ^ 2) (Complex.re_add_im (e.symm (z : ℂ)))

attribute [local instance] finrank_reebSpace in
/-- **Two Reeb components, written out.** The product of the sphere and the circle has a foliation
with charts that send `(x, exp (i t))` to the point `exp t • x` of space, whose leaves are then the
horizontal planes.  It is smooth and co-orientable and is not taut. -/
theorem exists_reeb_foliation :
    ∃ F : CodimensionFoliation 3 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      (∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
          EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1),
        ∀ p, ∃ φ ∈ F.charts, p ∈ φ.source ∧
          ∀ q ∈ φ.source, ∃ t, q.2 = Circle.exp t ∧ φ q = L (Real.exp t • q.1)) ∧
      IsSmoothFoliation ((𝓡 2).prod (𝓡 1)) F ∧ IsCoorientable F ∧ ¬ IsTopologicallyTaut F ∧
      ¬ IsTaut ((𝓡 2).prod (𝓡 1)) F := by
  refine ⟨reebFoliation, ⟨reebSplit, fun p => ?_⟩, reebFoliation_not_taut⟩
  obtain ⟨a, ha⟩ := exists_mem_source_reebChart p
  refine ⟨_, reebChart_mem_charts a, ha, fun q hq => ⟨angleBranch a q.2, ?_, ?_⟩⟩
  · exact ((angleBranch a).left_inv (mem_source_reebChart.1 hq)).symm
  · rfl

end Topology.Pseudogroup.TautSanity
