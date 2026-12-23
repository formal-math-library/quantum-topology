/-
Tests of the iterated integrals, of the Chen series and of the transport.
-/
import Canon.Published3.Analysis.ChenSeries
import Canon.KZ.Holonomy.Sanity
import Canon.Lemmas.Analysis.FlatTransport.Path
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests of Chen's iterated integrals

* The integral of order one is the integral of the form along the curve; the integrals depend
  continuously on the upper end and solve the equation of parallel transport degree by degree.
* Chen's identity: a curve followed by another has the product of the two series.
* Values: for a form with a constant value `c` on the velocity the integral of order `k` is
  `(t - a) ^ k / k! · c ^ k`; a path with a corner shows the order of the factors.
* For a form `∑ p, f p · T p dt` on the line the integrals are the terms of `KZ.seriesTerm`.
* The transport along a path is unique, and depends only on the homotopy class.  A flat form on an
  open subset of a complex normed space has a transport along every path, a multiple of an exact
  form has the exponential as its transport, and `dz / z` has the transport `exp (2 π i X)` once
  around the origin.  The form `x dy`, which is not flat, has no transport along the constant loop.
-/

namespace Published3.ChenSeriesSanity

open MeasureTheory Set
open scoped Manifold ContDiff Interval

section General

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedRing A]
  [NormedAlgebra ℝ A] {Ω : (x : M) → TangentSpace I x →L[ℝ] A} {γ : ℝ → M} {a b c t : ℝ}

/-- The coefficient of the form pulled back to the line along the curve. -/
noncomputable def pullback (Ω : (x : M) → TangentSpace I x →L[ℝ] A) (γ : ℝ → M) (s : ℝ) : A :=
  Ω (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))

/-- The iterated integral of order one is the integral of the form along the curve. -/
theorem iteratedIntegral_one :
    iteratedIntegral I Ω γ a 1 t = ∫ s in a..t, pullback Ω γ s := by
  simp [iteratedIntegral, pullback]

/-- The recursion. -/
theorem iteratedIntegral_succ (k : ℕ) :
    iteratedIntegral I Ω γ a (k + 1) t =
      ∫ s in a..t, iteratedIntegral I Ω γ a k s * pullback Ω γ s :=
  rfl

/-- The iterated integrals depend continuously on the upper end. -/
theorem continuousOn_iteratedIntegral (hw : IntervalIntegrable (pullback Ω γ) volume a b) (k : ℕ) :
    ContinuousOn (iteratedIntegral I Ω γ a k) [[a, b]] := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact intervalIntegral.continuousOn_primitive_interval' (hw.continuousOn_mul ih) left_mem_uIcc

/-- **Chen's identity**: for a curve followed from `a` to `b` and on to `c`, the series is the
product of the two series, the earlier one on the left. -/
theorem chenSeries_mul_chenSeries [CompleteSpace A] (hab : a ≤ b) (hbc : b ≤ c)
    (hw : IntervalIntegrable (pullback Ω γ) volume a c) :
    chenSeries I Ω γ a b * chenSeries I Ω γ b c = chenSeries I Ω γ a c := by
  have hint : ∀ {u v}, a ≤ u → u ≤ v → v ≤ c → ∀ k,
      IntervalIntegrable (fun s => iteratedIntegral I Ω γ u k s * pullback Ω γ s) volume u v :=
    fun {u v} hu huv hv k => by
      have h := hw.mono_set (c := u) (d := v)
        (by rw [uIcc_of_le huv, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc hu hv)
      exact h.continuousOn_mul (continuousOn_iteratedIntegral h k)
  have key : ∀ k, ∀ t ∈ Icc b c, iteratedIntegral I Ω γ a k t =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, iteratedIntegral I Ω γ a p.1 b * iteratedIntegral I Ω γ b p.2 t := by
    intro k
    induction k with
    | zero => intro t _; simp [iteratedIntegral]
    | succ k ih =>
      intro t ht
      have h1 : IntervalIntegrable
          (fun s => iteratedIntegral I Ω γ a k s * pullback Ω γ s) volume a t :=
        hint le_rfl (hab.trans ht.1) ht.2 k
      have h2 := h1.mono_set (c := a) (d := b)
        (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans ht.1)]; exact Icc_subset_Icc le_rfl ht.1)
      have h3 := h1.mono_set (c := b) (d := t)
        (by rw [uIcc_of_le ht.1, uIcc_of_le (hab.trans ht.1)]; exact Icc_subset_Icc hab le_rfl)
      rw [Finset.Nat.sum_antidiagonal_succ', iteratedIntegral_succ,
        ← intervalIntegral.integral_add_adjacent_intervals h2 h3]
      congr 1
      · simp [iteratedIntegral, pullback]
      · have h4 : ∀ s ∈ [[b, t]], iteratedIntegral I Ω γ a k s * pullback Ω γ s =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, iteratedIntegral I Ω γ a p.1 b *
              (iteratedIntegral I Ω γ b p.2 s * pullback Ω γ s) := by
          intro s hs
          rw [uIcc_of_le ht.1] at hs
          rw [ih s ⟨hs.1, hs.2.trans ht.2⟩, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
        rw [intervalIntegral.integral_congr h4, intervalIntegral.integral_finsetSum
          fun p _ => (hint hab ht.1 ht.2 p.2).const_mul _]
        exact Finset.sum_congr rfl fun p _ => (ContinuousLinearMap.mul ℝ A _).intervalIntegral_comp_comm
          (hint hab ht.1 ht.2 p.2)
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_mul]
  simp only [chenSeries, PowerSeries.coeff_mk]
  exact (key k c ⟨hbc, le_rfl⟩).symm

/-- The iterated integrals solve the equation of parallel transport degree by degree: the derivative
of the one of order `k + 1` is the one of order `k` times the form on the velocity. -/
theorem hasDerivAt_iteratedIntegral [CompleteSpace A] (hw : Continuous (pullback Ω γ)) (k : ℕ) :
    HasDerivAt (iteratedIntegral I Ω γ a (k + 1)) (iteratedIntegral I Ω γ a k t * pullback Ω γ t)
      t := by
  have hc : ∀ k, Continuous (iteratedIntegral I Ω γ a k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      exact intervalIntegral.continuous_primitive (μ := volume)
        (fun u v => (ih.mul hw).intervalIntegrable u v) a
  exact intervalIntegral.integral_hasDerivAt_right (((hc k).mul hw).intervalIntegrable a t)
    (((hc k).mul hw).stronglyMeasurableAtFilter _ _) ((hc k).mul hw).continuousAt

/-- If the form takes the constant value `c` on the velocity, the iterated integral of order `k` is
`(t - a) ^ k / k! · c ^ k`. -/
theorem iteratedIntegral_of_pullback_eq [CompleteSpace A] {e : A}
    (h : ∀ s ∈ Ioo a b, pullback Ω γ s = e) (k : ℕ) (ht : t ∈ Icc a b) :
    iteratedIntegral I Ω γ a k t = ((t - a) ^ k / k.factorial) • e ^ k := by
  induction k generalizing t with
  | zero => simp [iteratedIntegral]
  | succ k ih =>
    have h1 : ∀ s ∈ Ioo a t, iteratedIntegral I Ω γ a k s * pullback Ω γ s =
        ((s - a) ^ k / k.factorial) • e ^ (k + 1) := fun s hs => by
      rw [ih ⟨hs.1.le, hs.2.le.trans ht.2⟩, h s ⟨hs.1, hs.2.trans_le ht.2⟩, smul_mul_assoc, pow_succ]
    have h2 : ∀ s ∈ [[a, t]], HasDerivAt (fun s => (s - a) ^ (k + 1) / (k + 1).factorial)
        ((s - a) ^ k / k.factorial) s := fun s _ => by
      refine ((((hasDerivAt_id s).sub_const a).pow (k + 1)).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      simp
    rw [iteratedIntegral_succ, intervalIntegral.integral_congr_Ioo_of_le ht.1 h1,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt h2
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp

/-- On the real line and in every normed space the velocity is the derivative. -/
theorem mfderiv_apply_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) g t (1 : ℝ) : F) = deriv g t :=
  (congrArg (fun L : ℝ →L[ℝ] F => L 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv

/-- The multiple `df · c` of the differential of a function by an element of the algebra. -/
noncomputable def exactForm (I : ModelWithCorners ℝ E H) (f : M → ℝ) (c : A) (x : M) :
    TangentSpace I x →L[ℝ] A :=
  (ContinuousLinearMap.toSpanSingleton ℝ c).comp (mfderiv I 𝓘(ℝ, ℝ) f x : TangentSpace I x →L[ℝ] ℝ)

/-- The form `df · c` on the velocity of a curve is the derivative of `f` along the curve. -/
theorem pullback_exactForm {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (c : A) :
    pullback (exactForm I f c) γ t = deriv (f ∘ γ) t • c :=
  congrArg (fun r : ℝ => r • c)
    ((mfderiv_comp_apply t hf hγ (1 : ℝ)).symm.trans (mfderiv_apply_one (f ∘ γ) t))

/-- For an exact form `df · c` and a smooth curve `γ` the iterated integral of order `k` is
`(f (γ t) - f (γ 0)) ^ k / k! · c ^ k`. -/
theorem iteratedIntegral_exactForm [CompleteSpace A] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1)) (c : A) (k : ℕ) (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedIntegral I (exactForm I f c) γ 0 k t =
      ((f (γ t) - f (γ 0)) ^ k / k.factorial) • c ^ k := by
  have hg : ContDiffOn ℝ ∞ (f ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hγ)
  induction k generalizing t with
  | zero => simp [iteratedIntegral]
  | succ k ih =>
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (f ∘ γ) (derivWithin (f ∘ γ) (Icc 0 1) s) s := by
      intro s hs
      have hs1 : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      exact ((hg.differentiableOn (by simp)) s (mem_of_mem_nhds hs1)).hasDerivWithinAt.hasDerivAt hs1
    have hcd : ContinuousOn (derivWithin (f ∘ γ) (Icc 0 1)) (Icc 0 t) :=
      (hg.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp)).mono hsub
    have hcg : ContinuousOn (f ∘ γ) (Icc 0 t) := hg.continuousOn.mono hsub
    rw [iteratedIntegral_succ]
    have h1 : ∀ s ∈ Ioo (0 : ℝ) t, iteratedIntegral I (exactForm I f c) γ 0 k s *
        pullback (exactForm I f c) γ s = (((f ∘ γ) s - f (γ 0)) ^ k / k.factorial *
          derivWithin (f ∘ γ) (Icc 0 1) s) • c ^ (k + 1) := by
      intro s hs
      have hs1 : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      rw [ih (hsub ⟨hs.1.le, hs.2.le⟩), pullback_exactForm
        ((hf.mdifferentiable (by simp)) _) ((hγ.contMDiffAt hs1).mdifferentiableAt (by simp)),
        (hd s hs).deriv, smul_mul_smul_comm, pow_succ]
      rfl
    have h2 : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt
        (fun s => ((f ∘ γ) s - f (γ 0)) ^ (k + 1) / (k + 1).factorial)
        (((f ∘ γ) s - f (γ 0)) ^ k / k.factorial * derivWithin (f ∘ γ) (Icc 0 1) s) s := by
      intro s hs
      refine ((((hd s hs).sub_const (f (γ 0))).pow (k + 1)).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [intervalIntegral.integral_congr_Ioo_of_le ht.1 h1, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (((hcg.sub continuousOn_const).pow _).div_const _) h2
        (ContinuousOn.intervalIntegrable_of_Icc ht.1
          ((((hcg.sub continuousOn_const).pow _).div_const _).mul hcd))]
    simp

/-! ### Parallel transport -/

variable [IsManifold I ∞ M] {x y : M} {p : Path x y}

/-- There is at most one transport along a path. -/
theorem isParallelTransport_unique {T T' : PowerSeries A} (h : IsParallelTransport I Ω p T)
    (h' : IsParallelTransport I Ω p T') : T = T' := by
  obtain ⟨f, β, hf, -, hβ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := I) p
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β.extend (Icc 0 1) :=
    hf.contMDiffOn.congr fun t ht => by rw [β.extend_apply ht]; exact hβ _
  exact (h β hh hs).symm.trans (h' β hh hs)

/-- The transport depends only on the homotopy class of the path. -/
theorem isParallelTransport_of_homotopic {T : PowerSeries A} {q : Path x y}
    (h : IsParallelTransport I Ω p T) (hpq : q.Homotopic p) : IsParallelTransport I Ω q T :=
  fun β hβ => h β (hβ.trans hpq)

/-- For an exact form `df · c` the transport along every path from `x` to `y` is the exponential of
`X (f y - f x) c`. -/
theorem isParallelTransport_exactForm [CompleteSpace A] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : A) (p : Path x y) :
    IsParallelTransport I (exactForm I f c) p
      (PowerSeries.mk fun k => ((f y - f x) ^ k / k.factorial) • c ^ k) := by
  intro β _ hβ
  refine PowerSeries.ext fun k => ?_
  rw [chenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    iteratedIntegral_exactForm hf hβ c k ⟨zero_le_one, le_rfl⟩, β.extend_zero, β.extend_one]

end General

/-! ### Flat forms on open subsets of a complex normed space -/

section Flat

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing B] [NormedAlgebra ℂ B]
  {η : E → E →L[ℂ] B} {U : TopologicalSpace.Opens E}

/-- A complex form on an open subset of a complex normed space, with its real scalars. -/
noncomputable def realForm (η : E → E →L[ℂ] B) (U : TopologicalSpace.Opens E) (z : U) :
    TangentSpace 𝓘(ℝ, E) z →L[ℝ] B :=
  (η z).restrictScalars ℝ

/-- The form on the velocity of a curve in an open set, in terms of the derivative. -/
theorem pullback_realForm {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    pullback (realForm η U) γ t = η (γ t) (deriv (fun s => (γ s : E)) t) := by
  have h := mfderiv_comp_apply t (g := (Subtype.val : U → E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hγ (1 : ℝ)
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact congrArg (η (γ t)) (h.symm.trans (mfderiv_apply_one (fun s => (γ s : E)) t))

/-- A smooth path in an open set is a curve along which forms can be integrated. -/
theorem isCurve_of_contMDiffOn {γ : ℝ → U} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1)) :
    FlatTransport.IsCurve (fun s => (γ s : E)) 0 1 := by
  have hc : ContDiffOn ℝ ∞ (fun s => (γ s : E)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_subtype_val.comp_contMDiffOn hγ)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => (γ s : E))
      (derivWithin (fun s => (γ s : E)) (Icc 0 1) t) t := fun t ht =>
    ((hc.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  refine ⟨zero_le_one, hc.continuousOn, ⟨∅, countable_empty, fun t ht =>
    (hd t ht.1).differentiableAt⟩, ?_⟩
  refine (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp))).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le zero_le_one] at ht
  exact (hd t ht).deriv.symm

/-- A flat form has a transport along every path: by the homotopy invariance of the holonomy of a
flat connection, the smooth paths in a homotopy class have the same series. -/
theorem exists_isParallelTransport_of_isFlat [CompleteSpace B] (h : FlatTransport.IsFlat η U)
    {x y : U} (γ : Path x y) :
    ∃ T, IsParallelTransport 𝓘(ℝ, E) (realForm η U) γ T := by
  refine ⟨FlatTransport.transport η U fun s => (γ.extend s : E), fun β ⟨F⟩ hs => ?_⟩
  have h1 := FlatTransport.transport_eq_of_homotopy h U.isOpen
    (H := fun q => (F (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2) : E))
    (by fun_prop) (fun _ _ => Subtype.coe_prop _) (fun s _ => by simp) (fun s _ => by simp)
  have e0 : (fun t : ℝ => (F (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one t) : E)) =
      fun s => (β.extend s : E) := by
    funext t
    rw [projIcc_left]
    exact congrArg Subtype.val (F.apply_zero _)
  have e1 : (fun t : ℝ => (F (projIcc 0 1 zero_le_one 1, projIcc 0 1 zero_le_one t) : E)) =
      fun s => (γ.extend s : E) := by
    funext t
    rw [projIcc_right]
    exact congrArg Subtype.val (F.apply_one _)
  rw [← e1, ← h1, e0, FlatTransport.IsCurve.transport_eq_series h U.isOpen
    (isCurve_of_contMDiffOn hs) fun _ _ => Subtype.coe_prop _]
  have key : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, iteratedIntegral 𝓘(ℝ, E) (realForm η U) β.extend 0 k t =
      FlatTransport.coef η (fun s => (β.extend s : E)) 0 k t := by
    intro k
    induction k with
    | zero => intro t _; simp [iteratedIntegral]
    | succ k ih =>
      intro t ht
      rw [iteratedIntegral_succ, FlatTransport.coef_succ]
      refine intervalIntegral.integral_congr_Ioo_of_le ht.1 fun s hs' => ?_
      have hs1 : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs'.1 (hs'.2.trans_le ht.2)
      simp only [ih s (mem_of_mem_nhds hs1),
        pullback_realForm ((hs.contMDiffAt hs1).mdifferentiableAt (by simp))]
  refine PowerSeries.ext fun k => ?_
  rw [chenSeries, PowerSeries.coeff_mk, FlatTransport.coeff_series]
  exact key k 1 ⟨zero_le_one, le_rfl⟩

end Flat

/-! ### The plane -/

section Plane

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The form `a dx + b dy` with constant coefficients on the plane. -/
noncomputable def planeForm (a b : A) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] A :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).comp Complex.reCLM +
    (ContinuousLinearMap.toSpanSingleton ℝ b).comp Complex.imCLM

/-- The form `a dx + b dy` on the velocity. -/
theorem pullback_planeForm {a b : A} {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (h : HasDerivAt γ v t) :
    pullback (planeForm a b) γ t = v.re • a + v.im • b := by
  rw [← h.deriv, ← mfderiv_apply_one]
  rfl

/-- The path that goes from `0` to `1` in the time from `0` to `1`, and then to `1 + i`. -/
noncomputable def corner (s : ℝ) : ℂ :=
  (min s 1 : ℝ) + (max s 1 - 1 : ℝ) * Complex.I

/-- The order of the factors.  Along a path that first goes in the direction `x` and then in the
direction `y`, the integral of order two of the form `a dx + b dy` holds the product `a b` and not
`b a`. -/
theorem iteratedIntegral_corner [CompleteSpace A] (a b : A) :
    iteratedIntegral 𝓘(ℝ, ℂ) (planeForm a b) corner 0 2 2 =
      (1 / 2 : ℝ) • a ^ 2 + a * b + (1 / 2 : ℝ) • b ^ 2 := by
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, pullback (planeForm a b) corner s = a := by
    intro s hs
    have h : HasDerivAt corner 1 s := by
      refine Complex.ofRealCLM.hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs.2] with u hu
      simp [corner, min_eq_left (mem_Iio.1 hu).le, max_eq_right (mem_Iio.1 hu).le]
    simp [pullback_planeForm h]
  have h2 : ∀ s ∈ Ioo (1 : ℝ) 2, pullback (planeForm a b) corner s = b := by
    intro s hs
    have h : HasDerivAt corner Complex.I s := by
      have h0 : HasDerivAt (fun u : ℝ => 1 + ((u : ℂ) - 1) * Complex.I) Complex.I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt.sub_const 1).mul_const Complex.I).const_add 1
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with u hu
      simp [corner, min_eq_right (mem_Ioi.1 hu).le, max_eq_left (mem_Ioi.1 hu).le]
    simp [pullback_planeForm h]
  have i1 : IntervalIntegrable (pullback (planeForm a b) corner) volume 0 1 :=
    (intervalIntegrable_const (c := a)).congr_uIoo fun s hs =>
      (h1 s (uIoo_of_le (zero_le_one (α := ℝ)) ▸ hs)).symm
  have i2 : IntervalIntegrable (pullback (planeForm a b) corner) volume 1 2 :=
    (intervalIntegrable_const (c := b)).congr_uIoo fun s hs =>
      (h2 s (uIoo_of_le (one_le_two (α := ℝ)) ▸ hs)).symm
  have h := congrArg (PowerSeries.coeff 2)
    (chenSeries_mul_chenSeries zero_le_one one_le_two (i1.trans i2))
  rw [PowerSeries.coeff_mul] at h
  simp only [chenSeries, PowerSeries.coeff_mk, Finset.Nat.antidiagonal_succ,
    iteratedIntegral_of_pullback_eq h1 _ ⟨zero_le_one, le_rfl⟩,
    iteratedIntegral_of_pullback_eq h2 _ ⟨one_le_two, le_rfl⟩] at h
  rw [← h]
  norm_num
  abel

/-- The form `x dy` on the plane, which is not closed. -/
noncomputable def areaForm (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  z.re • Complex.imCLM

/-- The form `x dy` on the velocity. -/
theorem pullback_areaForm (γ : ℝ → ℂ) (t : ℝ) :
    pullback areaForm γ t = (γ t).re * (deriv γ t).im := by
  rw [← mfderiv_apply_one]
  rfl

/-- A smooth loop in the plane that starts at `0`. -/
noncomputable def leaf : Path (0 : ℂ) 0 where
  toFun t := (t - t ^ 2 : ℝ) + ((t - t ^ 2) * (1 - 2 * t) : ℝ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The integral of `x dy` along the loop. -/
theorem iteratedIntegral_areaForm_leaf :
    iteratedIntegral 𝓘(ℝ, ℂ) areaForm leaf.extend 0 1 1 = -1 / 30 := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => ((t - t ^ 2 : ℝ) + ((t - t ^ 2) * (1 - 2 * t) : ℝ) * Complex.I : ℂ))
      ((1 - 2 * s : ℝ) + (1 - 6 * s + 6 * s ^ 2 : ℝ) * Complex.I) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * s) s :=
      ((hasDerivAt_id s).sub (hasDerivAt_pow 2 s)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (t - t ^ 2) * (1 - 2 * t)) (1 - 6 * s + 6 * s ^ 2) s := by
      refine (h1.mul (((hasDerivAt_id s).const_mul 2).const_sub 1)).congr_deriv ?_
      simp only [id]
      ring
    exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
  have hp : ∀ s ∈ Ioo (0 : ℝ) 1, pullback areaForm leaf.extend s =
      (s - s ^ 2) * (1 - 6 * s + 6 * s ^ 2) := by
    intro s hs
    have he : ∀ u ∈ Icc (0 : ℝ) 1, leaf.extend u =
        (u - u ^ 2 : ℝ) + ((u - u ^ 2) * (1 - 2 * u) : ℝ) * Complex.I := fun u hu =>
      leaf.extend_apply hu
    have h : HasDerivAt leaf.extend ((1 - 2 * s : ℝ) + (1 - 6 * s + 6 * s ^ 2 : ℝ) * Complex.I) s :=
      (hd s).congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using he u hu)
    rw [pullback_areaForm, h.deriv, he s (Ioo_subset_Icc_self hs)]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hF : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt
      (fun s : ℝ => s ^ 2 / 2 - 7 * s ^ 3 / 3 + 3 * s ^ 4 - 6 * s ^ 5 / 5)
      ((s - s ^ 2) * (1 - 6 * s + 6 * s ^ 2)) s := by
    intro s _
    refine (((((hasDerivAt_pow 2 s).div_const 2).sub (((hasDerivAt_pow 3 s).const_mul 7).div_const 3)).add
      ((hasDerivAt_pow 4 s).const_mul 3)).sub
        (((hasDerivAt_pow 5 s).const_mul 6).div_const 5)).congr_deriv ?_
    norm_num
    ring
  rw [iteratedIntegral_one, intervalIntegral.integral_congr_Ioo_of_le zero_le_one hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- A form that is not flat: the form `x dy` has no transport along the constant loop, because the
series of a loop depends on the area that it encloses. -/
theorem not_isParallelTransport_areaForm (T : PowerSeries ℝ) :
    ¬ IsParallelTransport 𝓘(ℝ, ℂ) areaForm (Path.refl (0 : ℂ)) T := by
  intro h
  have h0 := h (Path.refl 0) (Path.Homotopic.refl _) (by
    rw [Path.refl_extend]
    exact contMDiffOn_const)
  have hx : ContDiff ℝ ∞ fun t : ℝ => t - t ^ 2 := by fun_prop
  have hy : ContDiff ℝ ∞ fun t : ℝ => (t - t ^ 2) * (1 - 2 * t) := by fun_prop
  have h1 := h leaf (SimplyConnectedSpace.paths_homotopic _ _)
    (contMDiffOn_iff_contDiffOn.2 (((Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)).contDiffOn.congr
        fun t ht => leaf.extend_apply ht))
  have h2 := congrArg (PowerSeries.coeff 1) (h0.trans h1.symm)
  rw [chenSeries, chenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    iteratedIntegral_areaForm_leaf, Path.refl_extend, iteratedIntegral_of_pullback_eq (e := 0)
      (fun s _ => ?_) 1 ⟨zero_le_one, le_rfl⟩] at h2
  · norm_num at h2
  · rw [pullback_areaForm]
    simp

end Plane

/-! ### Forms on the line -/

section Line

/-- The form `dt` on the line. -/
noncomputable def dt (s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ ℝ

/-- The Chen series of the form `dt` on the unit interval is the exponential series. -/
theorem chenSeries_dt : chenSeries 𝓘(ℝ, ℝ) dt id 0 1 = PowerSeries.exp ℝ := by
  have h : ∀ s ∈ Ioo (0 : ℝ) 1, pullback dt id s = 1 := fun s _ =>
    (mfderiv_apply_one (id : ℝ → ℝ) s).trans (deriv_id s)
  refine PowerSeries.ext fun k => ?_
  rw [chenSeries, PowerSeries.coeff_mk, iteratedIntegral_of_pullback_eq h k ⟨zero_le_one, le_rfl⟩]
  simp [PowerSeries.coeff_exp]

/-- The form `(a + t b) dt` on the line. -/
noncomputable def affineForm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (a b : A) (t : ℝ) :
    TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] A :=
  ContinuousLinearMap.toSpanSingleton ℝ (a + t • b)

/-- The integral of order two of the form `(a + t b) dt` on the unit interval.  The products `a b`
and `b a` have the factors `1 / 3` and `1 / 6`, the integrals of `t` and of `s` over the pairs of
times `s < t`. -/
theorem iteratedIntegral_affineForm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a b : A) : iteratedIntegral 𝓘(ℝ, ℝ) (affineForm a b) id 0 2 1 =
      (1 / 2 : ℝ) • a ^ 2 + (1 / 3 : ℝ) • (a * b) + (1 / 6 : ℝ) • (b * a) + (1 / 8 : ℝ) • b ^ 2 := by
  have hp : ∀ s, pullback (affineForm a b) id s = a + s • b := fun s =>
    (congrArg (fun r : ℝ => r • (a + s • b))
      ((mfderiv_apply_one (id : ℝ → ℝ) s).trans (deriv_id s))).trans (one_smul ℝ _)
  have h1 : ∀ t, iteratedIntegral 𝓘(ℝ, ℝ) (affineForm a b) id 0 1 t = t • a + (t ^ 2 / 2) • b := by
    intro t
    rw [iteratedIntegral_one]
    simp only [hp]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_smul_const, integral_id]
    simp
  have h2 : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • a ^ 2 +
      (s ^ 3 / 3) • (a * b) + (s ^ 3 / 6) • (b * a) + (s ^ 4 / 8) • b ^ 2)
        ((s • a + (s ^ 2 / 2) • b) * (a + s • b)) s := by
    intro s _
    refine (((((hasDerivAt_pow 2 s).div_const 2).smul_const (a ^ 2)).add
      (((hasDerivAt_pow 3 s).div_const 3).smul_const (a * b))).add
        (((hasDerivAt_pow 3 s).div_const 6).smul_const (b * a))).add
          (((hasDerivAt_pow 4 s).div_const 8).smul_const (b ^ 2)) |>.congr_deriv ?_
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, pow_two]
    module
  rw [iteratedIntegral_succ]
  simp only [h1, hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

variable {P A : Type*} [Fintype P] [NormedRing A] [NormedAlgebra ℂ A]

/-- The form `∑ p, f p · T p dt` on the line. -/
noncomputable def lineForm (f : P → ℝ → ℂ) (T : P → A) (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] A :=
  ContinuousLinearMap.toSpanSingleton ℝ (∑ p, f p t • T p)

/-- For a form `∑ p, f p · T p dt` on the line the iterated integral of order `k` is the term of
degree `k` of the series `KZ.seriesTerm`, the sum over the words of length `k` of the iterated
integral of the functions times the product of the elements of the algebra. -/
theorem iteratedIntegral_lineForm [CompleteSpace A] {f : P → ℝ → ℂ} (hf : ∀ p, Continuous (f p))
    (T : P → A) (a t : ℝ) (k : ℕ) :
    iteratedIntegral 𝓘(ℝ, ℝ) (lineForm f T) id a k t = KZ.seriesTerm f T a t k := by
  have hc : ∀ (k : ℕ) (w : Fin k → P), Continuous (KZ.iteratedIntegral k (fun i => f (w i)) a) := by
    intro k
    induction k with
    | zero => exact fun _ => continuous_const
    | succ k ih =>
      exact fun w => intervalIntegral.continuous_primitive (μ := volume)
        (fun u v => ((ih fun i => w i.castSucc).mul (hf (w (Fin.last k)))).intervalIntegrable u v) a
  have hp : ∀ s, pullback (lineForm f T) id s = ∑ p, f p s • T p := fun s =>
    (congrArg (fun r : ℝ => r • ∑ p, f p s • T p)
      ((mfderiv_apply_one (id : ℝ → ℝ) s).trans (deriv_id s))).trans (one_smul ℝ _)
  induction k generalizing t with
  | zero => simp [iteratedIntegral, KZ.seriesTerm, KZ.iteratedIntegral]
  | succ k ih =>
    rw [iteratedIntegral_succ, KZ.HolonomySanity.seriesTerm_succ]
    have h1 : ∀ s, iteratedIntegral 𝓘(ℝ, ℝ) (lineForm f T) id a k s * pullback (lineForm f T) id s =
        ∑ p, ∑ w : Fin k → P, (KZ.iteratedIntegral k (fun i => f (w i)) a s * f p s) •
          ((List.ofFn fun i => T (w i)).prod * T p) := fun s => by
      rw [ih, hp, KZ.seriesTerm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => smul_mul_smul_comm _ _ _ _
    have h2 : ∀ (p : P) (w : Fin k → P), Continuous fun s =>
        (KZ.iteratedIntegral k (fun i => f (w i)) a s * f p s) •
          ((List.ofFn fun i => T (w i)).prod * T p) := fun p w =>
      ((hc k w).mul (hf p)).smul continuous_const
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun p _ =>
      (continuous_finsetSum _ fun w _ => h2 p w).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun w _ => (h2 p w).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun w _ => intervalIntegral.integral_smul_const _ _

end Line

/-! ### The plane without the origin -/

section PuncturedPlane

/-- The plane without the origin. -/
def puncturedPlane : TopologicalSpace.Opens ℂ :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The form `dz / z`. -/
noncomputable def dlog (z : ℂ) : ℂ →L[ℂ] ℂ :=
  z⁻¹ • ContinuousLinearMap.id ℂ ℂ

/-- The form `dz / z` is flat on the plane without the origin. -/
theorem isFlat_dlog : FlatTransport.IsFlat dlog puncturedPlane := by
  have h : ∀ x ∈ puncturedPlane, HasFDerivAt dlog
      ((((ContinuousLinearMap.toSpanSingleton ℂ (-(x ^ 2)⁻¹)).restrictScalars ℝ).smulRight
        (ContinuousLinearMap.id ℂ ℂ))) x := fun x hx =>
    ((hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ).smul_const (ContinuousLinearMap.id ℂ ℂ)
  refine ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt, fun x hx u v => ?_,
    fun _ _ _ _ => mul_comm _ _⟩
  rw [(h x hx).fderiv]
  simp
  ring

/-- The circle around the origin. -/
noncomputable def circleLoop : Path (⟨1, one_ne_zero⟩ : puncturedPlane) ⟨1, one_ne_zero⟩ where
  toFun t := ⟨Complex.exp (2 * Real.pi * Complex.I * t), Complex.exp_ne_zero _⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The transport of `dz / z` once around the origin is `exp (2 π i X)`. -/
theorem isParallelTransport_circleLoop (T : PowerSeries ℂ) :
    IsParallelTransport 𝓘(ℝ, ℂ) (realForm dlog puncturedPlane) circleLoop T ↔
      T = PowerSeries.mk fun k => (2 * Real.pi * Complex.I) ^ k / k.factorial := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t))
      (Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I)) s := fun s => by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp
  have he : ∀ s ∈ Icc (0 : ℝ) 1, (circleLoop.extend s : ℂ) = Complex.exp (2 * Real.pi * Complex.I * s) :=
    fun s hs => congrArg Subtype.val (circleLoop.extend_apply hs)
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ circleLoop.extend (Icc 0 1) := fun s hs => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff puncturedPlane circleLoop.extend _ s).1 ?_
    refine (contMDiffOn_iff_contDiffOn.2 (ContDiffOn.congr ?_ he)) s hs
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contDiffOn
  have hp : ∀ s ∈ Ioo (0 : ℝ) 1, pullback (realForm dlog puncturedPlane) circleLoop.extend s =
      2 * Real.pi * Complex.I := fun s hs' => by
    have hs1 : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs'.1 hs'.2
    have h1 : HasDerivAt (fun t => (circleLoop.extend t : ℂ))
        (Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I)) s :=
      (hd s).congr_of_eventuallyEq (Filter.eventually_of_mem hs1 he)
    rw [pullback_realForm ((hs.contMDiffAt hs1).mdifferentiableAt (by simp)), h1.deriv, dlog,
      he s (mem_of_mem_nhds hs1)]
    simp [Complex.exp_ne_zero]
  have h0 : chenSeries 𝓘(ℝ, ℂ) (realForm dlog puncturedPlane) circleLoop.extend 0 1 =
      PowerSeries.mk fun k => (2 * Real.pi * Complex.I) ^ k / k.factorial := by
    refine PowerSeries.ext fun k => ?_
    rw [chenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      iteratedIntegral_of_pullback_eq hp k ⟨zero_le_one, le_rfl⟩]
    simp [div_eq_inv_mul]
  rw [← h0]
  obtain ⟨S, hS⟩ := exists_isParallelTransport_of_isFlat isFlat_dlog circleLoop
  have h1 := hS circleLoop (Path.Homotopic.refl _) hs
  exact ⟨fun h => (h circleLoop (Path.Homotopic.refl _) hs).symm, fun h => h ▸ h1 ▸ hS⟩

end PuncturedPlane

end Published3.ChenSeriesSanity
