import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.EmptySheaf
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.PairLaws
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.PerverseUniqueness
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.TwistSign
import Canon.Lemmas.TopologicalTheories.SkeinFloer.LineModel
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Existence
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorSystem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for pairs of Lagrangians and their charts

In the cotangent plane of the line the zero section and the diagonal `p = q` meet in the origin.
In the coordinates `(q + t p, p)`, `t ≠ 1`, the diagonal is the graph of the differential of
`q ^ 2 / (2 (1 - t))` and the volume forms `dq` have the ratio `1 - t`.  The zero section and the
parallel line `p = 1` do not meet, so every complex of sheaves is the perverse sheaf of that pair.
Charts may be restricted and parameters pulled back.  The laws exclude the form zero, forms with a jump or which are not closed, the plane as a
manifold of dimension zero, a point as a Lagrangian line, a subset outside the manifold, the
volume form zero and a symplectic plane as a Lagrangian.
The point, twice, in the symplectic manifold of dimension zero has a perverse sheaf, by the
generators of clean pieces; every such sheaf is non-zero in degree zero and zero in every other.
Two points, which lie in no single chart, have one too; where a perverse sheaf exists, all
changes of charts act by isomorphisms.
The perverse sheaf of the transverse point is unique, the skyscraper of rank one; on the punctured
line taken twice it sees the spin structures, being constant for the volume forms `dq`, `dq` and
another sheaf for `dq`, `q dq`.
-/

namespace FarTopology.SkeinFloer.PairTests

open Set LineModel CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- The zero section and the diagonal of the cotangent plane. -/
abbrev diagonalPair : PairData (ℂ × ℂ) where
  halfDim := 1
  ambient := univ
  fst := {z | z.2 = 0}
  snd := {z | z.2 = z.1}
  fst_subset := subset_univ _
  snd_subset := subset_univ _
  form _ := symplecticForm
  form_isAlt _ := symplecticForm_isAlt
  fstVolume _ := coordForm
  sndVolume _ := coordForm
  fstVolume_continuousOn := (continuous_fst.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn
  sndVolume_continuousOn := (continuous_fst.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn
  isSymplecticAt x _ := exists_parametrisation_plane x
  fst_isLagrangianAt _ hx := exists_parametrisation_line 0 0 (fun z => by simp) hx
  snd_isLagrangianAt _ hx := exists_parametrisation_line 1 0 (fun z => by simp) hx

/-- The domain of the coordinates of the parameters `t` other than one. -/
def diagonalDomain {d : ℕ} (σ : (Fin d → ℂ) → ℂ) : Set (Point d) :=
  {x | σ x.1 ≠ 1}

variable {d : ℕ} {σ : (Fin d → ℂ) → ℂ}

theorem coordGradient_diagonalGen (hσ : AnalyticOnNhd ℂ σ univ) {z : Coord d × Coord 1}
    (hz : σ z.1 ≠ 1) : coordGradient (diagonalGen σ) z = fun _ => z.2 0 / (1 - σ z.1) := by
  funext j
  rw [Subsingleton.elim j 0]
  exact fderiv_diagonalGen σ (hσ _ trivial) hz

theorem projectionRatio_diagonal (hσ : AnalyticOnNhd ℂ σ univ) {z : Coord d × Coord 1}
    (hz : σ z.1 ≠ 1) :
    projectionRatio diagonalPair (shear σ) (diagonalGen σ) z = 1 - σ z.1 := by
  have h1 : (1 : ℂ) - σ z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hev : ∀ᶠ w in nhds z, σ w.1 ≠ 1 :=
    ((continuousOn_univ.1 hσ.continuousOn).comp continuous_fst).continuousAt.eventually_ne hz
  have hg : fderiv ℂ (coordGradient (diagonalGen σ)) z (0, Pi.single 0 1) =
      fun _ => (1 - σ z.1)⁻¹ := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun w : Coord d × Coord 1 =>
      (fun _ => w.2 0 / (1 - σ w.1) : Coord 1)) (hev.mono fun w hw => coordGradient_diagonalGen hσ hw)]
    have ha : AnalyticAt ℂ (fun w : Coord d × Coord 1 => w.2 0 / (1 - σ w.1)) z :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ _ _)).analyticAt z).div
        (analyticAt_const.sub ((hσ _ trivial).comp_of_eq analyticAt_fst rfl)) h1
    refine fderiv_apply_eq (differentiableAt_pi.2 fun _ => ha.differentiableAt) ?_
    refine hasDerivAt_pi.2 fun _ => HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq
      (((hasDerivAt_id (0 : ℂ)).const_add (z.2 0)).div_const (1 - σ z.1))
      (.of_forall fun s => by simp)) (by simp [div_eq_mul_inv])
  simp only [projectionRatio, diagonalPair, coordForm_apply]
  rw [fderiv_shear σ (hσ _ trivial), fderiv_shear σ (hσ _ trivial), hg,
    coordGradient_diagonalGen hσ hz]
  simp
  field_simp
  ring

/-- The coordinates of all parameters form one family of charts. -/
abbrev diagonalFamily (σ : (Fin d → ℂ) → ℂ) (hσ : AnalyticOnNhd ℂ σ univ) :
    ChartFamily diagonalPair where
  paramDim := d
  domain := diagonalDomain σ
  map := shear σ
  gen := diagonalGen σ
  isOpen_domain := isOpen_ne_fun
    ((continuousOn_univ.1 hσ.continuousOn).comp continuous_fst) continuous_const
  analyticOn_map x _ := analyticAt_shear σ (hσ _ trivial)
  analyticOn_gen z hz := analyticAt_diagonalGen σ (hσ _ trivial) hz
  graph_mem _ hz := hz
  mem_ambient _ _ := trivial
  injective t _ _ _ _ h := shear_injective σ t h
  isOpen_image t := ⟨_, isOpen_image_shear σ t (isOpen_ne_fun (f := fun _ => σ t)
    continuous_const continuous_const), inter_univ _⟩
  form_eq x _ a b := by
    rw [fderiv_shear σ (hσ _ trivial), fderiv_shear σ (hσ _ trivial)]
    simp [diagonalPair]
    ring
  mem_fst_iff t q p _ := by
    simp [diagonalPair, shear, funext_iff, Fin.forall_fin_one]
  mem_snd_iff t q p hx := by
    have h1 : (1 : ℂ) - σ t ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    rw [coordGradient_diagonalGen hσ (z := (t, q)) hx]
    simp only [diagonalPair, shear, mem_ofPred_eq, funext_iff, Fin.forall_fin_one, eq_div_iff h1]
    exact ⟨fun h => ⟨hx, by linear_combination h⟩, fun h => by linear_combination h.2⟩
  gen_eq_zero z hz h := by
    rw [coordGradient_diagonalGen hσ hz] at h
    have h1 : (1 : ℂ) - σ z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have := congrFun h 0
    simp only [Pi.zero_apply, div_eq_zero_iff, h1, or_false] at this
    simp [diagonalGen, this]
  ratio_ne_zero z hz := by
    rw [projectionRatio_diagonal hσ hz]
    exact sub_ne_zero.2 (Ne.symm hz)

/-- In every family of charts of every pair the ratio of the volume forms is continuous, so that its
square roots form a double cover. -/
theorem continuousOn_projectionRatio {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V]
    {L : PairData V} (c : ChartFamily L) :
    ContinuousOn (projectionRatio L c.map c.gen) (zeroSection c.domain) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hopen := c.isOpen_zeroSection
  refine ContinuousAt.div ?_ ?_ fun h => c.ratio_ne_zero z hz (by
    simp only [projectionRatio]; rw [h, div_zero])
  · exact ContinuousOn.continuousAt (ContinuousOn.comp (s := zeroSection c.domain) (t := L.fst ×ˢ univ)
      L.fstVolume_continuousOn
      (ContinuousOn.prodMk (fun w hw => ((c.analyticOn_map _ hw).continuousAt.comp
        (f := fun w : Coord c.paramDim × Coord L.halfDim => (w.1, w.2, (0 : Coord L.halfDim)))
        (by fun_prop)).continuousWithinAt)
        (continuousOn_pi.2 fun j w hw => (((c.analyticOn_map _ hw).fderiv.continuousAt.comp
          (f := fun w : Coord c.paramDim × Coord L.halfDim => (w.1, w.2, (0 : Coord L.halfDim)))
          (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt))
      fun w hw => ⟨(c.mem_fst_iff _ _ _ hw).2 rfl, mem_univ _⟩) (hopen.mem_nhds hz)
  · have hG : ∀ w ∈ zeroSection c.domain, AnalyticAt ℂ (coordGradient c.gen) w := fun w hw =>
      analyticAt_pi_iff.2 fun j => ((ContinuousLinearMap.apply ℂ ℂ
        ((0 : Coord c.paramDim), (Pi.single j 1 : Coord L.halfDim))).analyticAt _).comp
          (c.analyticOn_gen w hw).fderiv
    have hg : ∀ w ∈ zeroSection c.domain, ContinuousAt (fun w : Coord c.paramDim ×
        Coord L.halfDim => (w.1, w.2, coordGradient c.gen w)) w := fun w hw =>
      continuousAt_fst.prodMk (continuousAt_snd.prodMk (hG w hw).continuousAt)
    exact ContinuousOn.continuousAt (ContinuousOn.comp (s := zeroSection c.domain) (t := L.snd ×ˢ univ)
      L.sndVolume_continuousOn
      (ContinuousOn.prodMk
        (fun w hw => ((c.analyticOn_map _ (c.graph_mem w hw)).continuousAt.comp (f := fun w :
          Coord c.paramDim × Coord L.halfDim => (w.1, w.2, coordGradient c.gen w))
          (hg w hw)).continuousWithinAt)
        (continuousOn_pi.2 fun j w hw =>
          (((c.analyticOn_map _ (c.graph_mem w hw)).fderiv.continuousAt.comp (f := fun w :
            Coord c.paramDim × Coord L.halfDim => (w.1, w.2, coordGradient c.gen w))
            (hg w hw)).clm_apply (continuousAt_const.prodMk (continuousAt_const.prodMk
              ((hG w hw).fderiv.continuousAt.clm_apply
                continuousAt_const)))).continuousWithinAt))
      fun w hw => ⟨(c.mem_snd_iff _ _ _ (c.graph_mem w hw)).2 ⟨hw, rfl⟩, mem_univ _⟩)
      (hopen.mem_nhds hz)

/-- One chart: the coordinates `(q, p)` themselves. -/
abbrev diagonalChart : ChartFamily diagonalPair :=
  diagonalFamily (d := 0) (fun _ => 0) analyticOnNhd_const

/-- The charts of all projections along `(t, 1)`, `t ≠ 1`, as a family over the plane of `t`. -/
def polarisationFamily : ChartFamily diagonalPair :=
  diagonalFamily (d := 1) (fun t => t 0)
    fun x _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt x

/-- The chart `(q, p)` is the member at `t = 0` of the family. -/
def memberAtZero : ChartFamily.Hom diagonalChart polarisationFamily where
  param _ _ := 0
  analyticOn_param := analyticOnNhd_const
  mem_domain _ _ := show (0 : ℂ) ≠ 1 from zero_ne_one
  map_eq _ _ := rfl
  gen_eq _ _ := rfl

/-- Maps of families may specialise parameters: they go between families of different numbers of
parameters, as the member at `0` into the family of polarisations. -/
theorem exists_hom_paramDim_ne : ∃ (L : PairData (ℂ × ℂ)) (c' c : ChartFamily L),
    Nonempty (ChartFamily.Hom c' c) ∧ c'.paramDim ≠ c.paramDim :=
  ⟨diagonalPair, diagonalChart, polarisationFamily, ⟨memberAtZero⟩, zero_ne_one⟩

/-- At the parameter `t` the projection multiplies the volumes by `1 - t`. -/
theorem projectionRatio_polarisationFamily (z : Coord 1 × Coord 1) (hz : z.1 0 ≠ 1) :
    projectionRatio diagonalPair polarisationFamily.map polarisationFamily.gen z = 1 - z.1 0 :=
  projectionRatio_diagonal
    (fun x _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt x) hz

/-- The charts cover the intersection of the zero section and the diagonal. -/
theorem exists_chart_diagonalPair (x : diagonalPair.intersection) :
    ∃ c : ChartFamily diagonalPair, c.paramDim = 0 ∧ x ∈ range c.toIntersection := by
  obtain ⟨⟨q, p⟩, hp, hq⟩ := x
  have h : p = 0 := hp
  have h' : p = q := hq
  subst h' h
  exact ⟨diagonalChart, rfl, ⟨⟨(fun i => i.elim0, 0), show (0 : ℂ) ≠ 1 from zero_ne_one⟩, by
    show coordGradient (diagonalGen fun _ => 0) _ = 0
    rw [coordGradient_diagonalGen analyticOnNhd_const (show (0 : ℂ) ≠ 1 from zero_ne_one)]
    simp [funext_iff]⟩, Subtype.ext (by simp [ChartFamily.toIntersection, diagonalChart,
      diagonalFamily, shear])⟩

/-- A chart with the standard coordinates has the standard generating function `q ^ 2 / 2`. -/
theorem gen_eq_of_standard_map (c : ChartFamily diagonalPair) (hdom : c.domain = univ)
    (hmap : ∀ x, c.map x = (x.2.1 0, x.2.2 0)) (t : Coord c.paramDim) (q : Coord 1) :
    c.gen (t, q) = q 0 ^ 2 / 2 := by
  have hmem : ∀ z, z ∈ zeroSection c.domain := fun z => by simp [zeroSection, hdom]
  have hgrad : ∀ z : Coord c.paramDim × Coord 1, coordGradient c.gen z = fun _ => z.2 0 :=
    fun z => ((c.mem_snd_iff z.1 z.2 (fun _ => z.2 0) (by simp [hdom])).1
      (by simp [hmap])).2.symm
  have hdiff : Differentiable ℂ (fun q : Coord 1 => c.gen (t, q) - q 0 ^ 2 / 2) := fun q =>
    ((c.analyticOn_gen (t, q) (hmem _)).differentiableAt.comp q (by fun_prop)).sub (by fun_prop)
  have hval : ∀ q : Coord 1,
      fderiv ℂ (fun q : Coord 1 => c.gen (t, q) - q 0 ^ 2 / 2) q (Pi.single 0 1) = 0 := by
    intro q
    refine fderiv_apply_eq (hdiff q) ?_
    have hd : HasDerivAt (fun s : ℂ => c.gen ((t, q) + s • (0, Pi.single 0 1)))
        (coordGradient c.gen (t, q) 0) 0 :=
      (c.analyticOn_gen (t, q) (hmem _)).differentiableAt.hasFDerivAt.hasLineDerivAt
        (0, Pi.single 0 1)
    have hsq := (HasDerivAt.pow ((hasDerivAt_id (0 : ℂ)).const_add (q 0)) 2).div_const 2
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (hd.sub hsq)
      (.of_forall fun s => ?_)) ?_
    · simp
    · simp [hgrad]
  have hzero : ∀ q : Coord 1,
      fderiv ℂ (fun q : Coord 1 => c.gen (t, q) - q 0 ^ 2 / 2) q = 0 := fun q =>
    ContinuousLinearMap.ext fun v => by
      have hv : v = v 0 • Pi.single 0 1 := funext fun i => by simp [Subsingleton.elim i 0]
      rw [hv, map_smul, hval]
      simp
  have h0 : c.gen (t, 0) = 0 :=
    c.gen_eq_zero (t, 0) (hmem _) (by rw [hgrad]; rfl)
  have h := isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ hdiff.differentiableOn
    (fun q _ => hzero q) (mem_univ q) (mem_univ (0 : Coord 1))
  exact sub_eq_zero.1 (h.trans (by simp [h0]))

/-- The coordinates `(q, p)` are a chart of the diagonal, which in them is the graph of `q dq`. -/
theorem exists_chart_standard : ∃ c : ChartFamily diagonalPair, c.domain = univ ∧
    (∀ x, c.map x = (x.2.1 0, x.2.2 0)) ∧
      ∀ z, coordGradient c.gen z = fun _ => z.2 0 :=
  ⟨diagonalChart, eq_univ_of_forall fun _ => show (0 : ℂ) ≠ 1 from zero_ne_one,
    fun x => by simp [shear],
    fun z => by simp [coordGradient_diagonalGen analyticOnNhd_const (z := z) zero_ne_one]⟩

/-- The form of a pair changes sign when its two vectors are exchanged. -/
theorem form_swap (L : PairData (ℂ × ℂ)) (x a b : ℂ × ℂ) :
    L.form x b a = -L.form x a b :=
  ((L.form_isAlt x).neg_eq a b).symm

/-! ### The zero section and a parallel line -/

/-- The zero section and the line `p = 1`. -/
abbrev parallelPair : PairData (ℂ × ℂ) where
  halfDim := 1
  ambient := univ
  fst := {z | z.2 = 0}
  snd := {z | z.2 = 1}
  fst_subset := subset_univ _
  snd_subset := subset_univ _
  form _ := symplecticForm
  form_isAlt _ := symplecticForm_isAlt
  fstVolume _ := coordForm
  sndVolume _ := coordForm
  fstVolume_continuousOn := (continuous_fst.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn
  sndVolume_continuousOn := (continuous_fst.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn
  isSymplecticAt x _ := exists_parametrisation_plane x
  fst_isLagrangianAt _ hx := exists_parametrisation_line 0 0 (fun z => by simp) hx
  snd_isLagrangianAt _ hx := exists_parametrisation_line 0 1 (fun z => by simp) hx

theorem analyticAt_parallelGen (b : ℂ) (z : Coord 0 × Coord 1) :
    AnalyticAt ℂ (fun w : Coord 0 × Coord 1 => w.2 0 + b) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
    (ContinuousLinearMap.snd ℂ _ _)).analyticAt z).add analyticAt_const

theorem coordGradient_parallelGen (b : ℂ) (z : Coord 0 × Coord 1) :
    coordGradient (fun w : Coord 0 × Coord 1 => w.2 0 + b) z = fun _ => 1 := by
  funext j
  rw [Subsingleton.elim j 0]
  refine fderiv_apply_eq (analyticAt_parallelGen b z).differentiableAt ?_
  exact HasDerivAt.congr_of_eventuallyEq
    (((hasDerivAt_id (0 : ℂ)).const_add (z.2 0)).add_const b) (.of_forall fun s => by simp)

/-- In the coordinates `(q + t p, p)` the parallel line is the graph of the differential of
`q + b`, for every `t` and every constant `b`. -/
abbrev parallelChart (t b : ℂ) : ChartFamily parallelPair where
  paramDim := 0
  domain := univ
  map := shear (fun _ => t)
  gen w := w.2 0 + b
  isOpen_domain := isOpen_univ
  analyticOn_map _ _ := analyticAt_shear _ analyticAt_const
  analyticOn_gen z _ := analyticAt_parallelGen b z
  graph_mem _ _ := trivial
  mem_ambient _ _ := trivial
  injective u _ _ _ _ h := shear_injective _ u h
  isOpen_image u := ⟨_, isOpen_image_shear (fun _ => t) u isOpen_univ, by simp⟩
  form_eq x _ a c := by
    rw [fderiv_shear _ analyticAt_const, fderiv_shear _ analyticAt_const]
    simp
    ring
  mem_fst_iff u q p _ := by simp [shear, funext_iff, Fin.forall_fin_one]
  mem_snd_iff u q p _ := by
    rw [coordGradient_parallelGen b (u, q)]
    simp [shear, zeroSection, funext_iff, Fin.forall_fin_one]
  gen_eq_zero z _ h := absurd (congrFun ((coordGradient_parallelGen b z).symm.trans h) 0) one_ne_zero
  ratio_ne_zero z _ := by
    have hg : fderiv ℂ (coordGradient fun w : Coord 0 × Coord 1 => w.2 0 + b) z
        (0, Pi.single 0 1) = 0 := by
      rw [show (coordGradient fun w : Coord 0 × Coord 1 => w.2 0 + b) = fun _ _ => 1 from
        funext fun w => coordGradient_parallelGen b w]
      simp
    simp only [projectionRatio, coordForm_apply]
    rw [fderiv_shear _ analyticAt_const, fderiv_shear _ analyticAt_const, hg]
    simp

/-- A map of charts keeps the generating function, constant included. -/
theorem isEmpty_hom_parallel_gen : IsEmpty ((parallelChart 0 1).Hom (parallelChart 0 0)) :=
  ⟨fun g => by simpa using g.gen_eq (0, 0) (mem_univ _)⟩

/-- A map of charts keeps the coordinates. -/
theorem isEmpty_hom_parallel_map : IsEmpty ((parallelChart 1 0).Hom (parallelChart 0 0)) :=
  ⟨fun g => by simpa [shear] using g.map_eq (0, 0, 1) (mem_univ _)⟩

/-- The two subsets have no common point. -/
instance : IsEmpty parallelPair.intersection :=
  ⟨fun x => zero_ne_one ((x.2.1 : x.1.2 = 0).symm.trans (x.2.2 : x.1.2 = 1))⟩

/-- On an empty intersection every complex is the perverse sheaf. -/
theorem isPerverseSheafOfPair_parallel (k : Type) [Field k]
    (K : CochainComplex.Plus (parallelPair.intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair parallelPair k K := by
  have he : ∀ c : ChartFamily parallelPair, IsEmpty c.crit :=
    fun c => ⟨fun z => isEmptyElim (c.toIntersection z)⟩
  refine ⟨fun x => isEmptyElim x, fun c => ?_, fun c' c g => ?_⟩
  · have := he c
    exact (isZero_derivedCategory_of_isEmpty _).iso (isZero_derivedCategory_of_isEmpty _)
  · have := he c'
    exact (isZero_derivedCategory_of_isEmpty _).eq_of_tgt _ _

/-! ### The laws of a pair -/

/-- A manifold with the form zero is no symplectic manifold. -/
theorem ambient_eq_empty_of_form_eq_zero (L : PairData (ℂ × ℂ)) (hn : L.halfDim = 1)
    (hω : L.form = 0) : L.ambient = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨χ, -, -, -, hnd⟩ := L.isSymplecticAt x hx
  have h := hnd (fun _ => 1, 0) fun v => by simp [pullbackCoeff, hω]
  exact one_ne_zero (congrFun (congrArg Prod.fst h) ⟨0, by omega⟩)

/-- The plane is no manifold of dimension zero. -/
theorem halfDim_ne_zero_of_plane (L : PairData (ℂ × ℂ)) (hM : L.ambient = univ) :
    L.halfDim ≠ 0 := by
  intro hn
  obtain ⟨χ, ⟨-, hx, -, -, hle⟩, -⟩ := L.isSymplecticAt (0, 0) (hM ▸ mem_univ _)
  have : IsEmpty (Fin L.halfDim) := hn ▸ Fin.isEmpty'
  rw [hM, nhdsWithin_univ] at hle
  have h : ({(0, 0)} : Set (ℂ × ℂ)) ∈ Filter.map χ (nhds 0) :=
    Filter.mem_map.2 (Filter.univ_mem' fun z => by
      rw [Subsingleton.elim z 0]
      exact hx)
  have h0 := (Continuous.tendsto' (f := fun t : ℂ => ((t, 0) : ℂ × ℂ)) (by fun_prop) 0 (0, 0)
    rfl).eventually (hle h)
  obtain ⟨t, ht, ht'⟩ :=
    ((h0.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  exact ht' (congrArg Prod.fst ht)

/-- A subset with volume form zero is no Lagrangian with a spin structure. -/
theorem fst_eq_empty_of_fstVolume_eq_zero (L : PairData (ℂ × ℂ)) (h0 : L.fstVolume = 0) :
    L.fst = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨σ, -, -, hv⟩ := L.fst_isLagrangianAt x hx
  exact hv (by simp [h0])

/-- A second subset with volume form zero is no Lagrangian either. -/
theorem snd_eq_empty_of_sndVolume_eq_zero (L : PairData (ℂ × ℂ)) (h0 : L.sndVolume = 0) :
    L.snd = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨σ, -, -, hv⟩ := L.snd_isLagrangianAt x hx
  exact hv (by simp [h0])

/-- A point is a Lagrangian in dimension zero only. -/
theorem halfDim_eq_zero_of_fst_singleton (L : PairData (ℂ × ℂ)) (h : L.fst = {0}) :
    L.halfDim = 0 := by
  obtain ⟨σ, hσ, -, -⟩ := L.fst_isLagrangianAt 0 (h ▸ rfl)
  rw [h] at hσ
  have := subsingleton_of_isParametrisation_singleton hσ
  by_contra hn
  exact one_ne_zero (congrFun (Subsingleton.elim (1 : Fin L.halfDim → ℂ) 0)
    ⟨0, Nat.pos_of_ne_zero hn⟩)

open Classical in
/-- A form with a jump is not the form of a symplectic plane. -/
theorem not_exists_jump_form : ¬ ∃ L : PairData (ℂ × ℂ), L.halfDim = 1 ∧ L.ambient = univ ∧
    L.form = fun z => (if z = 0 then (2 : ℂ) else 1) • symplecticForm := by
  rintro ⟨L, hn, hM, hω⟩
  have h := L.isSymplecticAt 0 (hM ▸ mem_univ _)
  rw [hn, hM, hω] at h
  exact not_isSymplecticAt_jump h

open Classical in
/-- A volume form with a jump gives no spin structure. -/
theorem not_exists_jump_volume : ¬ ∃ L : PairData (ℂ × ℂ), L.halfDim = 1 ∧
    L.fst = {z | z.2 = 0} ∧ ∀ z v i, L.fstVolume z v = (if z = 0 then 2 else 1) * (v i).1 := by
  rintro ⟨⟨n, M, A, B, hA, hB, ω, halt, η, η', hη, hη', hM, hAL, hBL⟩, rfl, rfl, h⟩
  refine not_continuousOn_jumpVolume (hη.congr fun p _ => ?_)
  exact ((h p.1 p.2 (0 : Fin 1)).trans (by
    simp only [jumpWeight, AlternatingMap.smul_apply, coordForm_apply, smul_eq_mul])).symm

/-- The Lagrangians lie in the manifold. -/
theorem fst_eq_empty_of_ambient_eq_empty (L : PairData (ℂ × ℂ)) (h : L.ambient = ∅) :
    L.fst = ∅ :=
  subset_eq_empty (fun _ hx => h ▸ L.fst_subset hx) rfl

/-- A symplectic plane in the space of dimension four is no Lagrangian. -/
theorem not_symplectic_plane_lagrangian : ¬ ∃ L : PairData ((ℂ × ℂ) × ℂ × ℂ),
    L.halfDim = 2 ∧ (∀ x, L.form x = symplecticForm.compl₁₂ (LinearMap.fst ℂ _ _)
      (LinearMap.fst ℂ _ _) + symplecticForm.compl₁₂ (LinearMap.snd ℂ _ _)
      (LinearMap.snd ℂ _ _)) ∧ L.fst = {z | z.2 = 0} := by
  rintro ⟨⟨n, M, A, B, hA, hB, ω, halt, η, η', hη, hη', hM, hAL, hBL⟩, rfl, hω, rfl⟩
  obtain ⟨σ, ⟨han, -, hinj, hmem, -⟩, hiso, -⟩ := hAL 0 rfl
  set D := fderiv ℂ σ 0 with hD
  have h2 : ∀ u, (D u).2 = 0 := fun u => by
    have h := ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp 0
      han.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (f₁ := fun _ => (0 : ℂ × ℂ)) (hmem.mono fun z hz => hz.symm)
    have h' := congrArg (fun T => T u) (h.unique (hasFDerivAt_const (0 : ℂ × ℂ) 0))
    simpa [← hD] using h'
  let T : (Fin 2 → ℂ) →ₗ[ℂ] ℂ × ℂ := LinearMap.fst ℂ _ _ ∘ₗ D.toLinearMap
  have hT : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 fun u v huv => hinj (Prod.ext huv ((h2 u).trans (h2 v).symm))
  obtain ⟨u, hu⟩ := hT (1, 0)
  obtain ⟨v, hv⟩ := hT (0, 1)
  have h := hiso u v
  have hω' : ω (σ 0) = _ := hω (σ 0)
  change ω (σ 0) (D u) (D v) = 0 at h
  rw [hω'] at h
  simp [show (D u).1 = (1, 0) from hu, show (D v).1 = (0, 1) from hv, h2] at h

/-- A form which is not closed is the form of no pair: on `ℂ⁴`, with coordinates
`((q₁, p₁), (q₂, p₂))`, the form `exp q₂ dp₁ ∧ dq₁ + dp₂ ∧ dq₂` is non-degenerate everywhere. -/
theorem not_nonclosed_form_symplectic : ¬ ∃ L : PairData ((ℂ × ℂ) × ℂ × ℂ),
    L.halfDim = 2 ∧ L.ambient = univ ∧ ∀ x, L.form x =
      Complex.exp x.2.1 • symplecticForm.compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _) +
        symplecticForm.compl₁₂ (LinearMap.snd ℂ _ _) (LinearMap.snd ℂ _ _) := by
  rintro ⟨⟨n, M, A, B, hA, hB, ω, halt, η, η', hη, hη', hM, hAL, hBL⟩, rfl, rfl, hω⟩
  simp only at hω
  obtain ⟨χ, ⟨hχ, -, hinj, -⟩, -, hclosed, -⟩ := hM 0 trivial
  have hsym : IsSymmSndFDerivAt ℂ χ 0 :=
    (hχ.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  set D := fderiv ℂ χ 0 with hD
  set D₂ := fderiv ℂ (fderiv ℂ χ) 0 with hD₂
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hinj
  obtain ⟨u, hu⟩ := hsurj ((1, 0), 0)
  obtain ⟨v, hv⟩ := hsurj ((0, 1), 0)
  obtain ⟨w, hw⟩ := hsurj (0, (1, 0))
  let P (i : Fin 2) (j : Fin 2) : (ℂ × ℂ) × ℂ × ℂ →L[ℂ] ℂ :=
    (![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ] j).comp
      (![ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ), ContinuousLinearMap.snd ℂ _ _] i)
  have key : ∀ a b c, fderiv ℂ (pullbackCoeff ω χ a b) 0 c =
      Complex.exp (χ 0).2.1 * ((D c).2.1 * ((D a).1.2 * (D b).1.1 - (D b).1.2 * (D a).1.1) +
        ((D₂ c a).1.2 * (D b).1.1 + (D a).1.2 * (D₂ c b).1.1 -
          ((D₂ c b).1.2 * (D a).1.1 + (D b).1.2 * (D₂ c a).1.1))) +
        ((D₂ c a).2.2 * (D b).2.1 + (D a).2.2 * (D₂ c b).2.1 -
          ((D₂ c b).2.2 * (D a).2.1 + (D b).2.2 * (D₂ c a).2.1)) := by
    intro a b c
    have hE (π : (ℂ × ℂ) × ℂ × ℂ →L[ℂ] ℂ) (e : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
        HasFDerivAt (fun z => π (fderiv ℂ χ z e))
        ((π.comp (ContinuousLinearMap.apply ℂ ((ℂ × ℂ) × ℂ × ℂ) e)).comp D₂) 0 :=
      (π.comp (ContinuousLinearMap.apply ℂ ((ℂ × ℂ) × ℂ × ℂ) e)).hasFDerivAt.comp 0
        hχ.fderiv.differentiableAt.hasFDerivAt
    have he : HasFDerivAt (fun z => Complex.exp ((P 1 0) (χ z)))
        (Complex.exp ((P 1 0) (χ 0)) • (P 1 0).comp D) 0 :=
      ((P 1 0).hasFDerivAt.comp 0 hχ.differentiableAt.hasFDerivAt).cexp
    have h : HasFDerivAt (pullbackCoeff ω χ a b) _ 0 := HasFDerivAt.congr_of_eventuallyEq
      ((he.mul (((hE (P 0 1) a).mul (hE (P 0 0) b)).sub ((hE (P 0 1) b).mul (hE (P 0 0) a)))).add
        (((hE (P 1 1) a).mul (hE (P 1 0) b)).sub ((hE (P 1 1) b).mul (hE (P 1 0) a))))
      (.of_forall fun z => by simp [pullbackCoeff, hω, P])
    rw [h.fderiv]
    simp [P, hD, hD₂]
    ring
  have h := hclosed u v w
  have hs : ∀ a b, D₂ a b = D₂ b a := hsym
  rw [key, key, key, hs v u, hs w u, hs w v, hu, hv, hw] at h
  simp at h
  exact Complex.exp_ne_zero (χ 0).2.1 (by linear_combination -h)

/-- The graph of the differential is carried into the second Lagrangian. -/
theorem map_graph_mem_snd {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
    (c : ChartFamily L) (z : c.base) :
    c.map (z.1.1, z.1.2, coordGradient c.gen z.1) ∈ L.snd :=
  (c.mem_snd_iff _ _ _ (c.graph_mem z.1 z.2)).2 ⟨z.2, rfl⟩

/-! ### A point -/

/-- The point is parametrised by a point. -/
theorem isParametrisation_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Subsingleton E] (x : Coord 0) : IsParametrisation univ x fun _ : E => x := by
  refine ⟨analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _, .of_forall fun _ => trivial,
    fun A hA => Filter.univ_mem' fun y => ?_⟩
  have h : (0 : E) ∈ (fun _ : E => x) ⁻¹' A := mem_of_mem_nhds (Filter.mem_map.1 hA)
  rw [Subsingleton.elim y x]
  exact h

/-- The point, twice, in the symplectic manifold which is a point. -/
abbrev pointPair : PairData (Coord 0) where
  halfDim := 0
  ambient := univ
  fst := univ
  snd := univ
  fst_subset := subset_univ _
  snd_subset := subset_univ _
  form _ := 0
  form_isAlt _ _ := rfl
  fstVolume _ := AlternatingMap.constOfIsEmpty ℂ (Coord 0) (Fin 0) 1
  sndVolume _ := AlternatingMap.constOfIsEmpty ℂ (Coord 0) (Fin 0) 1
  fstVolume_continuousOn := continuousOn_const
  sndVolume_continuousOn := continuousOn_const
  isSymplecticAt x _ := ⟨fun _ => x, isParametrisation_point x, fun _ _ => analyticAt_const,
    fun _ _ _ => by unfold pullbackCoeff; simp, fun _ _ => Subsingleton.elim _ _⟩
  fst_isLagrangianAt x _ :=
    ⟨fun _ => x, isParametrisation_point x, fun _ _ => rfl, one_ne_zero⟩
  snd_isLagrangianAt x _ :=
    ⟨fun _ => x, isParametrisation_point x, fun _ _ => rfl, one_ne_zero⟩

/-- The one chart of the point. -/
abbrev pointChart : ChartFamily pointPair where
  paramDim := 0
  domain := univ
  map _ := 0
  gen _ := 0
  isOpen_domain := isOpen_univ
  analyticOn_map := analyticOnNhd_const
  analyticOn_gen := analyticOnNhd_const
  graph_mem _ _ := trivial
  mem_ambient _ _ := trivial
  injective _ _ _ _ _ _ := Subsingleton.elim _ _
  isOpen_image _ := ⟨univ, isOpen_univ, (univ_inter _).trans
    (Eq.symm (eq_univ_of_forall fun x => ⟨(0, 0), trivial, Subsingleton.elim _ _⟩))⟩
  form_eq _ _ _ _ := by simp
  mem_fst_iff _ _ _ _ := iff_of_true trivial (Subsingleton.elim _ _)
  mem_snd_iff _ _ _ _ := iff_of_true trivial ⟨trivial, Subsingleton.elim _ _⟩
  gen_eq_zero _ _ _ := rfl
  ratio_ne_zero _ _ := by simp [projectionRatio]

variable (k : Type) [Field k]

/-- The point is clean of dimension zero. -/
theorem isCleanAt_point (x : Coord 0) : IsCleanAt pointPair 0 x :=
  ⟨⟨fun _ => x, analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _, by simp [nhds_discrete]⟩,
    fun _ => x, analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _,
    Filter.Eventually.of_forall fun _ => ⟨trivial, trivial⟩, fun _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The vanishing cycles of all families of charts of the point have natural generators in
degree zero. -/
theorem nonempty_stalkGenerators_point :
    Nonempty (StalkGenerators pointPair k (fun _ : Unit => ⊤) fun _ => -((0 : ℕ) : ℤ)) :=
  nonempty_stalkGenerators_of_pullback k (fun a b h => absurd (Subsingleton.elim a b) h)
    (kk := fun _ => 0) (mm := fun _ => 0) (fun _ x _ => isCleanAt_point x.1)
    (fun _ => (Equiv.sumEmpty (Fin 0) (Fin 0)).symm) (fun _ _ => AlternatingMap.constOfIsEmpty ℂ (Coord 0) (Fin 0) 1)
    (fun _ => ⟨continuousOn_const, fun _ _ _ _ _ _ _ _ => by simp⟩)
    fun _ _ g _ _ D => D.stalkHomologyMap_element k g

/-- **The perverse sheaf of the point exists**: charts cover it, and the identifications are
natural in all families of charts. -/
theorem exists_isPerverseSheafOfPair_point : ∃ K, IsPerverseSheafOfPair pointPair k K := by
  obtain ⟨G⟩ := nonempty_stalkGenerators_point k
  obtain ⟨K, -, -, hK⟩ := G.exists_isPerverseSheafOfPair
    (fun a b h => absurd (Subsingleton.elim a b) h) (ciSup_const) fun x =>
      ⟨pointChart, rfl, ⟨⟨(0, 0), trivial⟩, Subsingleton.elim _ _⟩,
        Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨K, hK⟩

/-- The critical point of the chart of the point. -/
def pointCrit : pointChart.crit := ⟨⟨(0, 0), trivial⟩, Subsingleton.elim _ _⟩

/-- The vanishing cycles of the chart of the point are not zero in degree zero. -/
theorem not_isZero_vanishingCycles_point :
    ¬ IsZero ((pointChart.vanishingCycles k).homology 0) := fun h => by
  obtain ⟨G⟩ := nonempty_stalkGenerators_point k
  have : Subsingleton ((moduleStalk k pointCrit).obj
      ((pointChart.vanishingCycles k).homology (-((0 : ℕ) : ℤ)))) :=
    ModuleCat.subsingleton_of_isZero ((moduleStalk k pointCrit).map_isZero (by simpa using h))
  exact one_ne_zero ((G.bijective pointChart pointCrit () trivial).1 (a₁ := 1) (a₂ := 0)
    (Subsingleton.elim _ _))

/-- The chart of the point as a member of itself. -/
def pointIdentity : ChartFamily.Hom pointChart pointChart where
  param := id
  analyticOn_param := analyticOnNhd_fst
  mem_domain _ _ := trivial
  map_eq _ _ := rfl
  gen_eq _ _ := rfl

/-- **Pull-back along the identity fixes the classes**: it is not zero and does not change signs. -/
theorem vanishingCyclesPullback_pointIdentity :
    pointIdentity.vanishingCyclesPullback k ≠ 0 ∧
      ∀ v, stalkHomologyMap (pointIdentity.vanishingCyclesPullback k) pointCrit 0 v = v := by
  obtain ⟨G⟩ := nonempty_stalkGenerators_point k
  have hn := G.natural pointChart pointChart pointIdentity pointCrit () trivial
  have hb := G.bijective pointChart pointCrit () trivial
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have : (moduleStalk k pointCrit).Additive :=
      Functor.additive_of_preserves_binary_products _
    have h0 : stalkHomologyMap (pointIdentity.vanishingCyclesPullback k) pointCrit
        (-((0 : ℕ) : ℤ)) = 0 := by
      rw [h, stalkHomologyMap, HomologicalComplex.homologyMap_zero]
      exact (congrArg (_ ≫ ·) ((congrArg (moduleStalk k pointCrit).map comp_zero).trans
        ((moduleStalk k pointCrit).map_zero _ _))).trans comp_zero
    have hg : G.gen pointChart pointCrit (-((0 : ℕ) : ℤ)) = 0 :=
      hn.symm.trans (ConcreteCategory.congr_hom h0 _)
    exact one_ne_zero (hb.1 (a₁ := 1) (a₂ := 0) (by simp only [hg, smul_zero]))
  · obtain ⟨a, rfl⟩ := hb.2 v
    exact (map_smul (stalkHomologyMap (pointIdentity.vanishingCyclesPullback k) pointCrit 0).hom a
      _).trans (congrArg (a • ·) hn)

/-- **The perverse sheaf of the point lives in degree zero**, and is not zero there. -/
theorem homology_of_isPerverseSheafOfPair_point
    {K : CochainComplex.Plus (pointPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair pointPair k K) :
    ¬ IsZero (K.obj.homology 0) ∧ ∀ j, j ≠ 0 → IsZero (K.obj.homology j) := by
  obtain ⟨-, θ, -⟩ := hK
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) pointChart.toIntersection
  let e : ∀ j, F.obj (K.obj.homology j) ≅ (pointChart.vanishingCycles k).homology j := fun j =>
    (show F.obj (K.obj.homology j) ≅ ((F.mapHomologicalComplex _).obj K.obj).homology j from
        ((K.obj.sc j).mapHomologyIso F).symm) ≪≫
      ((DerivedCategory.homologyFunctorFactors _ j).app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ j).mapIso (θ pointChart) ≪≫
          (DerivedCategory.homologyFunctorFactors _ j).app _
  refine ⟨fun h => not_isZero_vanishingCycles_point k ((F.map_isZero h).of_iso (e 0).symm),
    fun j hj => ?_⟩
  obtain ⟨G⟩ := nonempty_stalkGenerators_point k
  have hz : IsZero ((moduleStalk k (pointChart.toIntersection pointCrit)).obj
      (K.obj.homology j)) :=
    (G.isZero pointChart pointCrit () j trivial (by simpa using hj)).of_iso
      (@asIso _ _ _ _ (pullbackStalkHom pointChart.toIntersection (K.obj.homology j) pointCrit)
        (isIso_pullbackStalkHom _ _ _) ≪≫ (moduleStalk k pointCrit).mapIso (e j))
  refine (IsZero.iff_id_eq_zero _).2 (hom_ext_stalk fun x => ?_)
  obtain rfl : x = pointChart.toIntersection pointCrit := Subtype.ext (Subsingleton.elim _ _)
  exact hz.eq_of_src _ _

/-- A complex without term in degree zero, as the zero complex or a shift of the constant sheaf,
is not the perverse sheaf of the point. -/
theorem not_isPerverseSheafOfPair_point
    (K : CochainComplex.Plus (pointPair.intersection.Sheaf (ModuleCat.{0} k)))
    (hK : IsZero (K.obj.X 0)) : ¬ IsPerverseSheafOfPair pointPair k K := fun h =>
  (homology_of_isPerverseSheafOfPair_point k h).1
    (ShortComplex.isZero_homology_of_isZero_X₂ _ hK)

/-! ### Two points -/

/-- In a set of two points each point is parametrised by a point. -/
theorem isParametrisation_twoPoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Subsingleton E] {x : ℂ} (hx : x ∈ ({0, 1} : Set ℂ)) :
    IsParametrisation {0, 1} x fun _ : E => x := by
  refine ⟨analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _, .of_forall fun _ => hx,
    fun A hA => ?_⟩
  have hxA : x ∈ A := mem_of_mem_nhds (x := (0 : E)) (Filter.mem_map.1 hA)
  refine mem_nhdsWithin.2 ⟨(({0, 1} : Set ℂ) \ {x})ᶜ, ((toFinite _).isClosed).isOpen_compl,
    fun h => h.2 rfl, fun y ⟨h, hy⟩ => ?_⟩
  by_cases hyx : y = x
  · exact hyx ▸ hxA
  · exact absurd ⟨hy, hyx⟩ h

/-- Two points, twice, in the symplectic manifold which consists of them. -/
abbrev twoPointPair : PairData ℂ where
  halfDim := 0
  ambient := {0, 1}
  fst := {0, 1}
  snd := {0, 1}
  fst_subset := subset_rfl
  snd_subset := subset_rfl
  form _ := 0
  form_isAlt _ _ := rfl
  fstVolume _ := AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1
  sndVolume _ := AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1
  fstVolume_continuousOn := continuousOn_const
  sndVolume_continuousOn := continuousOn_const
  isSymplecticAt x hx := ⟨fun _ => x, isParametrisation_twoPoints hx,
    fun _ _ => analyticAt_const, fun _ _ _ => by unfold pullbackCoeff; simp,
    fun _ _ => Subsingleton.elim _ _⟩
  fst_isLagrangianAt x hx :=
    ⟨fun _ => x, isParametrisation_twoPoints hx, fun _ _ => rfl, one_ne_zero⟩
  snd_isLagrangianAt x hx :=
    ⟨fun _ => x, isParametrisation_twoPoints hx, fun _ _ => rfl, one_ne_zero⟩

/-- The chart of one of the two points. -/
abbrev twoPointChart (x : ℂ) (hx : x ∈ ({0, 1} : Set ℂ)) : ChartFamily twoPointPair where
  paramDim := 0
  domain := univ
  map _ := x
  gen _ := 0
  isOpen_domain := isOpen_univ
  analyticOn_map := analyticOnNhd_const
  analyticOn_gen := analyticOnNhd_const
  graph_mem _ _ := trivial
  mem_ambient _ _ := hx
  injective _ _ _ _ _ _ := Subsingleton.elim _ _
  isOpen_image _ := ⟨(({0, 1} : Set ℂ) \ {x})ᶜ, ((toFinite _).isClosed).isOpen_compl,
    Subset.antisymm (fun y ⟨h, hy⟩ => ⟨(0, 0), trivial, (not_not.1 fun hne =>
      h ⟨hy, fun e => hne e.symm⟩)⟩) fun _ ⟨_, _, e⟩ => e ▸ ⟨fun h => h.2 rfl, hx⟩⟩
  form_eq _ _ _ _ := by simp
  mem_fst_iff _ _ _ _ := iff_of_true hx (Subsingleton.elim _ _)
  mem_snd_iff _ _ _ _ := iff_of_true hx ⟨trivial, Subsingleton.elim _ _⟩
  gen_eq_zero _ _ _ := rfl
  ratio_ne_zero _ _ := by simp [projectionRatio]

/-- Each of the two points is clean of dimension zero. -/
theorem isCleanAt_twoPoints {x : ℂ} (hx : x ∈ ({0, 1} : Set ℂ)) : IsCleanAt twoPointPair 0 x := by
  refine ⟨⟨fun _ => x, analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _,
      (isParametrisation_twoPoints hx).2.2.2.2⟩,
    fun _ => x, analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _,
    .of_forall fun _ => ⟨hx, hx⟩, fun v hv => ⟨0, ?_⟩⟩
  have hv0 : v = 0 := tangentConeAt_subset_zero (fun h => ?_) hv.1
  · rw [hv0, map_zero]
  · obtain ⟨y, hy, hyx⟩ := (accPt_iff_nhds.1 h) _ (((toFinite (({0, 1} : Set ℂ) \ {x})).isClosed
      ).isOpen_compl.mem_nhds fun h' => h'.2 rfl)
    exact hy.1 ⟨hy.2, hyx⟩

/-- **Two points have a perverse sheaf, glued from two charts**, as no single chart contains
both. -/
theorem exists_isPerverseSheafOfPair_twoPoints :
    ∃ K, IsPerverseSheafOfPair twoPointPair k K := by
  obtain ⟨G⟩ : Nonempty (StalkGenerators twoPointPair k (fun _ : Unit => ⊤)
      fun _ => -((0 : ℕ) : ℤ)) :=
    nonempty_stalkGenerators_of_pullback k (fun a b h => absurd (Subsingleton.elim a b) h)
      (kk := fun _ => 0) (mm := fun _ => 0) (fun _ x _ => isCleanAt_twoPoints x.2.1)
      (fun _ => (Equiv.sumEmpty (Fin 0) (Fin 0)).symm)
      (fun _ _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1)
      (fun _ => ⟨continuousOn_const, fun _ _ _ _ _ _ _ _ => by simp⟩)
      fun _ _ g _ _ D => D.stalkHomologyMap_element k g
  obtain ⟨K, -, -, hK⟩ := G.exists_isPerverseSheafOfPair
    (fun a b h => absurd (Subsingleton.elim a b) h) (ciSup_const) fun x =>
      ⟨twoPointChart x.1 x.2.1, rfl, ⟨⟨(0, 0), trivial⟩, Subsingleton.elim _ _⟩, Subtype.ext rfl⟩
  exact ⟨K, hK⟩

/-- **Compatibility glues**: if a pair has a perverse sheaf, pull-back of vanishing cycles along
every map of its families, as from a member to a family, is an isomorphism in the derived
category. -/
theorem isIso_map_vanishingCyclesPullback {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : PairData V} {K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair L k K) {c' c : ChartFamily L} (g : ChartFamily.Hom c' c) :
    IsIso (DerivedCategory.Q.map (g.vanishingCyclesPullback k)) := by
  obtain ⟨-, θ, hθ⟩ := hK
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap
  have h : IsIso (F.mapDerivedCategoryFactors.inv.app _ ≫ F.mapDerivedCategory.map (θ c).hom ≫
      F.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map (g.vanishingCyclesPullback k)) := by
    rw [← hθ c' c g]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _
    (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h))

/-! ### A transverse point -/

/-- A vector tangent to a set lies in the kernel of a linear function which vanishes there. -/
theorem apply_eq_zero_of_mem_tangentConeAt (ℓ : ℂ × ℂ →L[ℂ] ℂ) {s : Set (ℂ × ℂ)}
    (hs : ∀ z ∈ s, ℓ z = 0) {x v : ℂ × ℂ} (hv : v ∈ tangentConeAt ℂ s x) : ℓ v = 0 := by
  have h := ℓ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have h' := tangentConeAt_mono (𝕜 := ℂ) (show ℓ '' s ⊆ {0} from image_subset_iff.2 hs) h
  refine tangentConeAt_subset_zero (fun hP => ?_) h'
  obtain ⟨y, ⟨hy, hy0⟩, hne⟩ := accPt_iff_nhds.1 hP ({0}ᶜ ∪ {ℓ x}) (by
    by_cases h0 : ℓ x = 0
    · exact Filter.mem_of_superset Filter.univ_mem fun y _ =>
        (ne_or_eq y 0).imp id fun h => h.trans h0.symm
    · exact Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds h0) subset_union_left)
  rcases hy with hy | hy
  · exact hy hy0
  · exact hne hy

/-- The zero section and the diagonal meet cleanly in a point. -/
theorem isCleanAt_diagonal : IsCleanAt diagonalPair 0 (0 : ℂ × ℂ) := by
  let χ : (Coord 1 × Coord 1) ≃L[ℂ] ℂ × ℂ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
  refine ⟨⟨χ, (χ : (Coord 1 × Coord 1) →L[ℂ] ℂ × ℂ).analyticAt 0, map_zero χ, ?_, ?_⟩,
    fun _ => 0, analyticAt_const, rfl, fun _ _ _ => Subsingleton.elim _ _,
    Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩, fun v hv => ⟨0, ?_⟩⟩
  · rw [χ.fderiv]; exact χ.injective
  · refine nhdsWithin_le_nhds.trans_eq ?_
    exact ((congrArg nhds (map_zero χ)).symm.trans (χ.toHomeomorph.map_nhds_eq 0).symm)
  · have h₁ := apply_eq_zero_of_mem_tangentConeAt (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (s := diagonalPair.fst) (fun z hz => hz) hv.1
    have h₂ := apply_eq_zero_of_mem_tangentConeAt
      (ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ)
      (s := diagonalPair.snd) (fun z hz => sub_eq_zero.2 hz) hv.2
    simp only [ContinuousLinearMap.coe_snd', _root_.sub_apply,
      ContinuousLinearMap.coe_fst'] at h₁ h₂
    rw [map_zero]
    exact (Prod.ext (by simpa [h₁] using h₂) h₁).symm

/-- The vanishing cycles of all families of charts of the transverse pair have natural generators
in degree zero. -/
theorem nonempty_stalkGenerators_diagonal :
    Nonempty (StalkGenerators diagonalPair k (fun _ : Unit => ⊤) fun _ => -((0 : ℕ) : ℤ)) := by
  have hclean : ∀ x ∈ (⊤ : Opens diagonalPair.intersection), IsCleanAt diagonalPair 0 x.1 := by
    rintro ⟨⟨q, p⟩, hp, hq⟩ -
    obtain rfl : p = 0 := hp
    obtain rfl : (0 : ℂ) = q := hq
    exact isCleanAt_diagonal
  exact nonempty_stalkGenerators_of_pullback k (L := diagonalPair)
    (Z := fun _ : Unit => ⊤) (fun a b h => absurd (Subsingleton.elim a b) h)
    (kk := fun _ => 0) (mm := fun _ => 1) (fun _ => hclean)
    (fun _ => (Equiv.sumEmpty (Fin 1) (Fin 0)).symm)
    (fun _ _ => AlternatingMap.constOfIsEmpty ℂ (ℂ × ℂ) (Fin 0) Complex.I)
    (fun _ => ⟨continuousOn_const, fun x _ v u w _ hu hw => by
      have hu' : (u 0).2 = 0 := apply_eq_zero_of_mem_tangentConeAt
        (ContinuousLinearMap.snd ℂ ℂ ℂ) (s := diagonalPair.fst) (fun z hz => hz) (hu 0)
      have hw' : (w 0).2 - (w 0).1 = 0 := apply_eq_zero_of_mem_tangentConeAt
        (ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ)
        (s := diagonalPair.snd) (fun z hz => sub_eq_zero.2 hz) (hw 0)
      simp [hu', sub_eq_zero.1 hw', mul_comm]⟩)
    fun _ _ g _ _ D => D.stalkHomologyMap_element k g

/-- **Transverse Lagrangians have their perverse sheaf in degree zero**, although their dimension
is one. -/
theorem exists_isPerverseSheafOfPair_diagonal :
    (∃ K, IsPerverseSheafOfPair diagonalPair k K) ∧
      ¬ IsZero ((diagonalChart.vanishingCycles k).homology 0) := by
  obtain ⟨G⟩ := nonempty_stalkGenerators_diagonal k
  obtain ⟨K, -, -, hK⟩ := G.exists_isPerverseSheafOfPair
    (fun a b h => absurd (Subsingleton.elim a b) h) ciSup_const exists_chart_diagonalPair
  refine ⟨⟨K, hK⟩, fun h => ?_⟩
  let z : diagonalChart.crit := ⟨⟨(fun i => i.elim0, 0), show (0 : ℂ) ≠ 1 from zero_ne_one⟩, by
    show coordGradient (diagonalGen fun _ => 0) _ = 0
    rw [coordGradient_diagonalGen analyticOnNhd_const (show (0 : ℂ) ≠ 1 from zero_ne_one)]
    simp [funext_iff]⟩
  have : Subsingleton ((moduleStalk k z).obj
      ((diagonalChart.vanishingCycles k).homology (-((0 : ℕ) : ℤ)))) :=
    ModuleCat.subsingleton_of_isZero ((moduleStalk k z).map_isZero (by simpa using h))
  exact one_ne_zero ((G.bijective diagonalChart z () trivial).1 (a₁ := 1) (a₂ := 0)
    (Subsingleton.elim _ _))

/-- The chart `(q, p)` as a member of itself. -/
def diagonalIdentity : ChartFamily.Hom diagonalChart diagonalChart where
  param := id
  analyticOn_param := analyticOnNhd_fst
  mem_domain _ hx := hx
  map_eq _ _ := rfl
  gen_eq _ _ := rfl

/-- **In dimension one too pull-back along the identity fixes the classes**: it carries neither
the sign `(-1) ^ n` of the dimension nor the monodromy, which is `-1` on the classes of `q ^ 2`. -/
theorem vanishingCyclesPullback_diagonalIdentity (z : diagonalChart.crit)
    (v : (moduleStalk k z).obj ((diagonalChart.vanishingCycles k).homology 0)) :
    stalkHomologyMap (diagonalIdentity.vanishingCyclesPullback k) z 0 v = v := by
  obtain ⟨G⟩ := nonempty_stalkGenerators_diagonal k
  have hn := G.natural diagonalChart diagonalChart diagonalIdentity z () trivial
  obtain ⟨a, rfl⟩ := (G.bijective diagonalChart z () trivial).2 v
  exact (map_smul (stalkHomologyMap (diagonalIdentity.vanishingCyclesPullback k) z 0).hom a
    _).trans (congrArg (a • ·) hn)

/-- **The perverse sheaf of a transverse point is the skyscraper**, unique up to isomorphism. -/
theorem isPerverseSheafOfPair_diagonal_unique
    {K K' : CochainComplex.Plus (diagonalPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair diagonalPair k K) (hK' : IsPerverseSheafOfPair diagonalPair k K') :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) ∧
      ∀ (x : diagonalPair.intersection) (j : ℤ),
        Module.finrank k ((moduleStalk k x).obj (K.obj.homology j)) = if j = 0 then 1 else 0 := by
  obtain ⟨G⟩ := nonempty_stalkGenerators_diagonal k
  have : Subsingleton diagonalPair.intersection := ⟨fun a b => by
    obtain ⟨⟨a₁, a₂⟩, ha, ha'⟩ := a
    obtain ⟨⟨b₁, b₂⟩, hb, hb'⟩ := b
    obtain rfl : a₂ = 0 := ha
    obtain rfl : b₂ = 0 := hb
    obtain rfl : (0 : ℂ) = a₁ := ha'
    obtain rfl : (0 : ℂ) = b₁ := hb'
    rfl⟩
  have hcrit : Subsingleton diagonalChart.crit := ⟨fun a b => by
    have hq : ∀ z : diagonalChart.crit, z.1.1.2 = 0 := fun z => by
      have h := z.2
      change coordGradient (diagonalGen fun _ => 0) z.1.1 = 0 at h
      rw [coordGradient_diagonalGen analyticOnNhd_const (show (0 : ℂ) ≠ 1 from zero_ne_one)] at h
      funext i
      simpa [Subsingleton.elim i 0] using congrFun h 0
    exact Subtype.ext (Subtype.ext (Prod.ext (Subsingleton.elim _ _) ((hq a).trans (hq b).symm)))⟩
  have hsurj : ∀ x : diagonalPair.intersection,
      ∃ z ∈ (⊤ : Opens diagonalChart.crit), diagonalChart.toIntersection z = x := fun x => by
    refine ⟨⟨⟨((0 : Coord 0), 0), show (0 : ℂ) ≠ 1 from zero_ne_one⟩, ?_⟩, trivial,
      Subsingleton.elim _ _⟩
    show coordGradient (diagonalGen fun _ => 0) _ = 0
    rw [coordGradient_diagonalGen analyticOnNhd_const (show (0 : ℂ) ≠ 1 from zero_ne_one)]
    simp [funext_iff]
  have hopen : IsOpenMap fun z : (⊤ : Opens diagonalChart.crit) =>
      diagonalChart.toIntersection z.1 := fun U _ => isOpen_discrete _
  refine ⟨G.nonempty_iso_of_isPerverseSheafOfPair (fun a b h => absurd (Subsingleton.elim a b) h)
    ciSup_const diagonalChart ⊤ hsurj hopen (fun x => Set.Subsingleton.isPreconnected
      fun a _ b _ => Subsingleton.elim a b) hK hK', fun x j => ?_⟩
  simpa using G.finrank_stalk_of_isPerverseSheafOfPair
    (fun a b h => absurd (Subsingleton.elim a b) h) ciSup_const diagonalChart ⊤ hsurj hopen
    (fun x => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim a b) hK () trivial j

/-! ### The twist -/

/-- A parametrisation of a set parametrises its part in an open set. -/
theorem isParametrisation_inter {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S O : Set (ℂ × ℂ)} {x : ℂ × ℂ} {χ : E → ℂ × ℂ} (h : IsParametrisation S x χ) (hO : IsOpen O)
    (hx : x ∈ O) : IsParametrisation (S ∩ O) x χ := by
  obtain ⟨han, h0, hinj, hmem, hle⟩ := h
  exact ⟨han, h0, hinj, hmem.and (han.continuousAt.eventually_mem (hO.mem_nhds (h0.symm ▸ hx))),
    (nhdsWithin_mono x inter_subset_left).trans hle⟩

/-- The plane without the fibre over zero is open. -/
theorem isOpen_ne_zero_fst : IsOpen {z : ℂ × ℂ | z.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

/-- The zero section of the cotangent bundle of the punctured line, twice, with forms `dq` and
`w dq`. -/
abbrev puncturedPair (w : ℂ × ℂ → ℂ) (hw : Continuous w) (hw0 : ∀ q : ℂ, q ≠ 0 → w (q, 0) ≠ 0) :
    PairData (ℂ × ℂ) where
  halfDim := 1
  ambient := {z | z.1 ≠ 0}
  fst := {z | z.1 ≠ 0 ∧ z.2 = 0}
  snd := {z | z.1 ≠ 0 ∧ z.2 = 0}
  fst_subset _ hz := hz.1
  snd_subset _ hz := hz.1
  form _ := symplecticForm
  form_isAlt _ := symplecticForm_isAlt
  fstVolume _ := coordForm
  sndVolume z := w z • coordForm
  fstVolume_continuousOn := (continuous_fst.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn
  sndVolume_continuousOn := by
    have : Continuous fun p : (ℂ × ℂ) × (Fin 1 → ℂ × ℂ) => w p.1 * (p.2 0).1 := by fun_prop
    exact this.continuousOn
  isSymplecticAt x hx := by
    obtain ⟨χ, hχ, h₁, h₂, h₃⟩ := exists_parametrisation_plane x
    exact ⟨χ, (univ_inter {z : ℂ × ℂ | z.1 ≠ 0}) ▸
      isParametrisation_inter hχ isOpen_ne_zero_fst hx, h₁, h₂, h₃⟩
  fst_isLagrangianAt x hx := by
    obtain ⟨σ, hσ, h₁, h₂⟩ :=
      exists_parametrisation_line (S := {z | z.2 = 0}) 0 0 (fun z => by simp) hx.2
    exact ⟨σ, (inter_comm _ _).trans (Set.ofPred_and ..).symm ▸
      isParametrisation_inter hσ isOpen_ne_zero_fst hx.1, h₁, h₂⟩
  snd_isLagrangianAt x hx := by
    obtain ⟨σ, hσ, h₁, h₂⟩ :=
      exists_parametrisation_line (S := {z | z.2 = 0}) 0 0 (fun z => by simp) hx.2
    refine ⟨σ, (inter_comm _ _).trans (Set.ofPred_and ..).symm ▸
      isParametrisation_inter hσ isOpen_ne_zero_fst hx.1, h₁, ?_⟩
    have hx' : x = (x.1, 0) := Prod.ext rfl hx.2
    rw [AlternatingMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero (hx' ▸ hw0 x.1 hx.1) h₂

/-- The first coordinate is continuous. -/
theorem continuous_first : Continuous (Prod.fst : ℂ × ℂ → ℂ) := continuous_fst

/-- The chart `(q, p)`. -/
abbrev puncturedChart (w : ℂ × ℂ → ℂ) (hw : Continuous w) (hw0 : ∀ q : ℂ, q ≠ 0 → w (q, 0) ≠ 0) :
    ChartFamily (puncturedPair w hw hw0) where
  paramDim := 0
  domain := {x | x.2.1 0 ≠ 0}
  map := shear fun _ => 0
  gen _ := 0
  isOpen_domain := isOpen_ne_fun (by fun_prop) continuous_const
  analyticOn_map _ _ := analyticAt_shear _ analyticAt_const
  analyticOn_gen := analyticOnNhd_const
  graph_mem z hz := hz
  mem_ambient x hx := by simpa [shear] using hx
  injective t _ _ _ _ h := shear_injective _ t h
  isOpen_image t := ⟨_, isOpen_image_shear (fun _ => (0 : ℂ)) t
    (isOpen_ne_fun (f := fun a : Coord 1 × Coord 1 => a.1 0) (g := fun _ => 0) (by fun_prop)
      continuous_const),
    inter_eq_left.2 (by rintro _ ⟨a, ha, rfl⟩; simpa [shear] using ha)⟩
  form_eq x _ a b := by
    rw [fderiv_shear _ analyticAt_const, fderiv_shear _ analyticAt_const]
    simp
  mem_fst_iff t q p hx := by
    simp only [mem_ofPred_eq] at hx
    simp [shear, funext_iff, Fin.forall_fin_one, hx]
  mem_snd_iff t q p hx := by
    have hg : coordGradient (fun _ : Coord 0 × Coord 1 => (0 : ℂ)) (t, q) = 0 := by
      funext j; simp [coordGradient]
    simp only [mem_ofPred_eq] at hx
    rw [hg]
    simp [shear, funext_iff, Fin.forall_fin_one, hx, zeroSection]
  gen_eq_zero _ _ _ := rfl
  ratio_ne_zero z hz := by
    have hq : z.2 0 ≠ 0 := hz
    have hg : coordGradient (fun _ : Coord 0 × Coord 1 => (0 : ℂ)) = fun _ => 0 := by
      funext u j; simp [coordGradient]
    simp only [projectionRatio, hg, coordForm_apply, AlternatingMap.smul_apply]
    erw [fderiv_shear _ analyticAt_const, fderiv_shear _ analyticAt_const]
    simp [shear, hw0 _ hq]

/-- The pair is clean of dimension one everywhere. -/
theorem isCleanAt_punctured (w : ℂ × ℂ → ℂ) (hw : Continuous w)
    (hw0 : ∀ q : ℂ, q ≠ 0 → w (q, 0) ≠ 0)
    (x : (puncturedPair w hw hw0).intersection) : IsCleanAt (puncturedPair w hw hw0) 1 x.1 := by
  obtain ⟨⟨q, p⟩, ⟨hq, hp⟩, -⟩ := x
  simp only at hq hp
  subst hp
  let χ : (Coord 1 × Coord 1) ≃L[ℂ] ℂ × ℂ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let ι : Coord 1 →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.inl ℂ ℂ ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
  refine ⟨⟨fun a => (q, 0) + χ a, analyticAt_const.add (χ.toContinuousLinearMap.analyticAt 0),
    by simp, ?_, ?_⟩, fun s => (q, 0) + ι s, analyticAt_const.add (ι.analyticAt 0), by simp, ?_,
    ?_, fun v hv => ?_⟩
  · rw [(χ.hasFDerivAt.const_add _).fderiv]; exact χ.injective
  · refine nhdsWithin_le_nhds.trans_eq ?_
    have h1 := (χ.toHomeomorph.trans (Homeomorph.addLeft ((q, 0) : ℂ × ℂ))).map_nhds_eq 0
    have h2 : (χ.toHomeomorph.trans (Homeomorph.addLeft ((q, 0) : ℂ × ℂ))) 0 = (q, 0) := by
      show (q, 0) + χ 0 = (q, 0)
      rw [map_zero, add_zero]
    rw [h2] at h1
    exact h1.symm
  · rw [(ι.hasFDerivAt.const_add _).fderiv]
    intro a b h
    funext i
    simpa [ι, Subsingleton.elim i 0] using congrArg Prod.fst h
  · filter_upwards [(ι.continuous.tendsto' 0 0 (map_zero _)).eventually
      ((continuous_const.add continuous_fst).continuousAt.eventually_ne
        (by simpa using hq : (q + ((0 : ℂ × ℂ)).1) ≠ 0))] with s hs
    exact ⟨⟨by simpa using hs, by simp [ι]⟩, ⟨by simpa using hs, by simp [ι]⟩⟩
  · rw [(ι.hasFDerivAt.const_add _).fderiv]
    have h₁ := apply_eq_zero_of_mem_tangentConeAt (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (s := (puncturedPair w hw hw0).fst) (fun z hz => hz.2) hv.1
    exact ⟨fun _ => v.1, Prod.ext (by simp [ι]) (by simpa [ι] using h₁.symm)⟩

/-- The equivalence of the frame. -/
def splitFrame : Fin 1 ≃ Fin 0 ⊕ Fin 1 := (Equiv.emptySum (Fin 0) (Fin 1)).symm

/-- A branch of the square root of the weight gives an orienting form. -/
theorem isOrientingForm_punctured (w : ℂ × ℂ → ℂ) (hw : Continuous w)
    (hw0 : ∀ q : ℂ, q ≠ 0 → w (q, 0) ≠ 0) (S : Set ℂ) (r : ℂ → ℂ)
    (hr : ContinuousOn r S) (hsq : ∀ q ∈ S, r q ^ 2 = w (q, 0))
    (X : Set (ℂ × ℂ)) (hX : ∀ z ∈ X, z.1 ∈ S ∧ z.2 = 0) :
    IsOrientingForm (puncturedPair w hw hw0) splitFrame X fun z => r z.1 • coordForm := by
  refine ⟨?_, fun x hx v u t _ _ _ => ?_⟩
  · refine ContinuousOn.mul ?_ ((continuous_fst.comp
      ((continuous_apply (0 : Fin 1)).comp continuous_snd)).continuousOn)
    exact hr.comp (continuous_fst.comp continuous_fst).continuousOn fun p hp => (hX _ hp.1).1
  · have hx0 : x = (x.1, 0) := Prod.ext rfl (hX x hx).2
    have := hsq _ (hX x hx).1
    rw [← hx0] at this
    simp [splitFrame, mul_pow, this]
    ring

/-- **Without twist the shifted constant sheaf is the perverse sheaf, with the twist it is not.** -/
theorem exists_constant_untwisted_not_twisted (h2 : (2 : k) ≠ 0) :
    ∃ K : CochainComplex.Plus
        ((puncturedPair (fun _ => 1) continuous_const (fun _ _ => one_ne_zero)).intersection.Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair (puncturedPair (fun _ => 1) continuous_const (fun _ _ => one_ne_zero)) k K ∧
      ¬ IsPerverseSheafOfPair (puncturedPair Prod.fst continuous_first (fun _ h => h)) k K := by
  let L := puncturedPair (fun _ => 1) continuous_const (fun _ _ => one_ne_zero)
  let T := puncturedPair Prod.fst continuous_first (fun _ h => h)
  let c := puncturedChart (fun _ => 1) continuous_const fun _ _ => one_ne_zero
  let cT := puncturedChart Prod.fst continuous_first fun _ h => h
  have hν : IsOrientingForm L splitFrame
      (Subtype.val '' ((⊤ : Opens L.intersection) : Set L.intersection))
      fun z => (1 : ℂ) • coordForm :=
    isOrientingForm_punctured _ _ _ univ (fun _ => 1) continuousOn_const (by simp) _
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨trivial, x.2.1.2⟩)
  obtain ⟨G⟩ := nonempty_stalkGenerators_of_pullback k (L := L) (Z := fun _ : Unit => ⊤)
    (fun a b h => absurd (Subsingleton.elim a b) h) (kk := fun _ => 1) (mm := fun _ => 0)
    (fun _ x _ => isCleanAt_punctured _ _ _ x) (fun _ => splitFrame) (fun _ z => (1 : ℂ) • coordForm)
    (fun _ => hν) fun _ _ g _ _ D => D.stalkHomologyMap_element k g
  have hcov : ∀ x : L.intersection, ∃ c : ChartFamily L,
      c.paramDim = 0 ∧ x ∈ range c.toIntersection := fun x =>
    ⟨c, rfl, ⟨⟨((0 : Coord 0), fun _ => x.1.1), x.2.1.1⟩, funext fun j => by
      show fderiv ℂ (fun _ : Coord 0 × Coord 1 => (0 : ℂ)) _ _ = 0
      simp⟩, Subtype.ext (Prod.ext (by simp [ChartFamily.toIntersection, c, shear])
        (by simp [ChartFamily.toIntersection, c, shear, x.2.1.2]))⟩
  obtain ⟨K, s, hs, hK⟩ := G.exists_isPerverseSheafOfPair
    (fun a b h => absurd (Subsingleton.elim a b) h) ciSup_const hcov
  refine ⟨K, hK, ?_⟩
  -- the two slit planes
  let X : Opens T.intersection := ⟨{x | x.1.1 ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (by fun_prop)⟩
  let X' : Opens T.intersection := ⟨{x | -x.1.1 ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (by fun_prop)⟩
  let r : ℂ → ℂ := fun q => q ^ (2⁻¹ : ℂ)
  let r' : ℂ → ℂ := fun q => Complex.I * (-q) ^ (2⁻¹ : ℂ)
  have hν₁ : IsOrientingForm T splitFrame (Subtype.val '' (X : Set T.intersection))
      fun z => r z.1 • coordForm :=
    isOrientingForm_punctured _ _ _ Complex.slitPlane r
      (fun q hq => (continuousAt_cpow_const hq).continuousWithinAt)
      (fun q _ => Complex.cpow_nat_inv_pow q two_ne_zero) _
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, x.2.1.2⟩)
  have hν₂ : IsOrientingForm T splitFrame (Subtype.val '' (X' : Set T.intersection))
      fun z => r' z.1 • coordForm :=
    isOrientingForm_punctured _ _ _ {q | -q ∈ Complex.slitPlane} r'
      (fun q hq => (continuousAt_const.mul ((continuousAt_cpow_const hq).comp
        continuous_neg.continuousAt)).continuousWithinAt)
      (fun q _ => by
        have := Complex.cpow_nat_inv_pow (-q) two_ne_zero
        simp only [r', mul_pow, Complex.I_sq]
        push_cast at this
        rw [this]; ring) _
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, x.2.1.2⟩)
  let pt : {q : ℂ // q ≠ 0} → cT.crit := fun q => ⟨⟨((0 : Coord 0), fun _ => q.1), q.2⟩,
    funext fun j => by
      show fderiv ℂ (fun _ : Coord 0 × Coord 1 => (0 : ℂ)) _ _ = 0
      simp⟩
  have hpt : Continuous pt := by fun_prop
  have hcrit : ∀ q, cT.critPoint (pt q) = (q.1, 0) := fun q => by
    simp [ChartFamily.critPoint, cT, pt, shear]
  have hne : ∀ {q : ℂ}, q ∈ Complex.slitPlane → q ≠ 0 := fun h => Complex.slitPlane_ne_zero h
  have : PreconnectedSpace Complex.slitPlane := Subtype.preconnectedSpace
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  let u : Complex.slitPlane → cT.crit := fun q => pt ⟨q.1, hne q.2⟩
  let u' : Complex.slitPlane → cT.crit := fun q => pt ⟨-q.1, neg_ne_zero.2 (hne q.2)⟩
  have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hI' : -Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
  have hlog : Complex.log Complex.I = Real.pi / 2 * Complex.I := Complex.log_I
  have hlog' : Complex.log (-Complex.I) = -(Real.pi / 2) * Complex.I := Complex.log_neg_I
  have hexp : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  let P : {q : ℂ // q ≠ 0} := ⟨Complex.I, Complex.I_ne_zero⟩
  let Q : {q : ℂ // q ≠ 0} := ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩
  have hP : r' Complex.I = r Complex.I := by
    simp only [r, r', Complex.cpow_def_of_ne_zero (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.cpow_def_of_ne_zero Complex.I_ne_zero, hlog, hlog']
    calc _ = Complex.exp (Real.pi / 2 * Complex.I) *
          Complex.exp (-(Real.pi / 2) * Complex.I * 2⁻¹) := by rw [hexp]
      _ = _ := by rw [← Complex.exp_add]; congr 1; ring
  have hQ : r' (-Complex.I) = -r (-Complex.I) := by
    simp only [r, r', neg_neg, Complex.cpow_def_of_ne_zero (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.cpow_def_of_ne_zero Complex.I_ne_zero, hlog, hlog']
    have h : Complex.exp (Real.pi / 2 * Complex.I * 2⁻¹) =
        Complex.I * Complex.exp (-(Real.pi / 2) * Complex.I * 2⁻¹) := by
      calc _ = Complex.exp (Real.pi / 2 * Complex.I) *
            Complex.exp (-(Real.pi / 2) * Complex.I * 2⁻¹) := by
              rw [← Complex.exp_add]; congr 1; ring
        _ = _ := by rw [hexp]
    rw [h, ← mul_assoc, Complex.I_mul_I]
    ring
  refine not_isPerverseSheafOfPair_of_sign_change k (L := T) (c := cT) (e := splitFrame) (k := 1)
    (m := 0) (X := X) (X' := X') hν₁ hν₂ (fun x _ => isCleanAt_punctured _ _ _ x)
    (fun x _ => isCleanAt_punctured _ _ _ x) h2 (W := range u) (W' := range u')
    (isPreconnected_range (hpt.comp (by fun_prop)))
    (isPreconnected_range (hpt.comp (by fun_prop)))
    (by
      rintro _ ⟨q, rfl⟩
      show (cT.critPoint (pt _)).1 ∈ Complex.slitPlane
      rw [hcrit]; exact q.2)
    (by
      rintro _ ⟨q, rfl⟩
      show -(cT.critPoint (pt _)).1 ∈ Complex.slitPlane
      rw [hcrit]; simp [q.2])
    (p := pt P) (q := pt Q)
    ⟨⟨⟨Complex.I, hI⟩, rfl⟩, ⟨⟨-Complex.I, hI'⟩, by simp [u', P]⟩⟩
    ⟨⟨⟨-Complex.I, hI'⟩, rfl⟩, ⟨⟨Complex.I, hI⟩, rfl⟩⟩
    (by rw [hcrit]; simp only [P, hP])
    (by rw [hcrit]; simp only [Q, hQ, neg_smul])
    K (s (-((1 : ℕ) : ℤ))) fun x => ?_
  exact (hs (-((1 : ℕ) : ℤ))).2 x (mem_degreePiece (i := ()) rfl trivial)

/-! ### Laws and restrictions seen on the second subset and on charts -/

/-- In the coordinates `(2 q, p / 2)` both volume forms double, and their ratio stays one. -/
theorem projectionRatio_scaledChart (z : Coord 0 × Coord 1) :
    projectionRatio diagonalPair (fun x => (2 * x.2.1 0, x.2.2 0 / 2))
      (fun w => 2 * w.2 0 ^ 2) z = 1 := by
  have hd : Differentiable ℂ fun x : Coord 0 × Coord 1 × Coord 1 =>
      ((2 * x.2.1 0, x.2.2 0 / 2) : ℂ × ℂ) := by fun_prop
  have hm : ∀ (x : Coord 0 × Coord 1 × Coord 1) (a b : Coord 1),
      fderiv ℂ (fun x : Coord 0 × Coord 1 × Coord 1 => ((2 * x.2.1 0, x.2.2 0 / 2) : ℂ × ℂ))
        x (0, a, b) = (2 * a 0, b 0 / 2) := by
    intro x a b
    refine fderiv_apply_eq (hd x) ?_
    have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const (a 0)).const_add (x.2.1 0)).const_mul 2
    have h2 := (((hasDerivAt_id (0 : ℂ)).mul_const (b 0)).const_add (x.2.2 0)).div_const 2
    exact HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (h1.prodMk h2)
      (.of_forall fun s => by simp)) (by simp)
  simp only [projectionRatio, diagonalPair, coordForm_apply]
  rw [hm, hm]
  simp

/-- Maps of families may move the parameter: a family is restricted by the identity. -/
theorem exists_hom_param_not_const : ∃ (c' c : ChartFamily diagonalPair)
    (g : ChartFamily.Hom c' c) (t t' : Coord c'.paramDim), g.param t ≠ g.param t' :=
  ⟨polarisationFamily, polarisationFamily, ⟨id, analyticOnNhd_fst, fun _ h => h, fun _ _ => rfl,
    fun _ _ => rfl⟩, fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h (0 : Fin 1))⟩

/-- The second Lagrangian lies in the manifold: it is empty if the manifold is. -/
theorem snd_eq_empty_of_ambient_eq_empty (L : PairData (ℂ × ℂ)) (h : L.ambient = ∅) :
    L.snd = ∅ :=
  subset_eq_empty (fun _ hx => h ▸ L.snd_subset hx) rfl

open Filter Topology in
/-- A Lagrangian curve is not the whole plane: its parametrisations cover neighbourhoods in it. -/
theorem fst_ne_univ (L : PairData (ℂ × ℂ)) (hn : L.halfDim = 1) : L.fst ≠ univ := by
  intro h
  obtain ⟨σ, ⟨han, hx, hinj, -, hle⟩, -⟩ := L.fst_isLagrangianAt 0 (h ▸ mem_univ _)
  obtain ⟨n, M, A, B, hA, hB, ω, halt, η, η', hη, hη', hM, hAL, hBL⟩ := L
  subst hn
  simp only at h σ han hx hinj hle
  replace hle : 𝓝 (0 : ℂ × ℂ) ≤ map σ (𝓝 0) := by simpa [h, nhdsWithin_univ] using hle
  set D := fderiv ℂ σ 0
  set v := D fun _ => 1
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun (hinj (e.trans (map_zero D).symm)) 0)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ × ℂ →L[ℂ] ℂ, ℓ v ≠ 0 := by
    by_cases h1 : v.1 = 0
    · exact ⟨ContinuousLinearMap.snd ℂ ℂ ℂ, fun e => hv (Prod.ext h1 e)⟩
    · exact ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, h1⟩
  -- the curve is locally injective after the projection
  have hbij : Function.Bijective (fun c : Fin 1 → ℂ => ((fun _ => ℓ (D c)) : Fin 1 → ℂ)) := by
    have : Function.Injective (fun c : Fin 1 → ℂ => ((fun _ => ℓ (D c)) : Fin 1 → ℂ)) := by
      intro a b e
      have hc : ∀ a : Fin 1 → ℂ, ℓ (D a) = a 0 * ℓ v := fun a => by
        conv_lhs =>
          rw [show a = a 0 • (fun _ => (1 : ℂ)) from funext fun i => by
            simp [Subsingleton.elim i 0]]
        simp [v, map_smul, smul_eq_mul]
      have e' := congrFun e 0
      simp only [hc] at e'
      exact funext fun i => by rw [Subsingleton.elim i 0]; exact mul_right_cancel₀ hℓ e'
    let T : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi fun _ => ℓ.toLinearMap ∘ₗ D.toLinearMap
    exact ⟨this, T.surjective_of_injective this⟩
  let T : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ℓ.comp D
  let e : (Fin 1 → ℂ) ≃L[ℂ] (Fin 1 → ℂ) :=
    (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (fun z => ((fun _ => ℓ (σ z)) : Fin 1 → ℂ))
      (e : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) 0 := by
    refine hasStrictFDerivAt_pi'' fun i => ?_
    exact ℓ.hasStrictFDerivAt.comp 0 han.hasStrictFDerivAt
  obtain ⟨g, hg⟩ : ∃ g : (Fin 1 → ℂ) → Fin 1 → ℂ, ∀ᶠ z in 𝓝 0, g (fun _ => ℓ (σ z)) = z :=
    ⟨hs.localInverse _ _ _, hs.eventually_left_inverse⟩
  obtain ⟨w, hw, hw0⟩ : ∃ w : ℂ × ℂ, ℓ w = 0 ∧ w ≠ 0 := by
    refine ⟨(ℓ (0, 1), -ℓ (1, 0)), ?_, fun e => hℓ ?_⟩
    · rw [show ((ℓ (0, 1), -ℓ (1, 0)) : ℂ × ℂ) = ℓ (0, 1) • (1, 0) + (-ℓ (1, 0)) • (0, 1) by simp]
      rw [map_add, map_smul, map_smul]; simp [mul_comm]
    · rw [show v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • ((0, 1) : ℂ × ℂ) by simp, map_add, map_smul,
        map_smul]
      have e1 : ℓ (0, 1) = 0 := congrArg Prod.fst e
      simp [e1, neg_eq_zero.1 (congrArg Prod.snd e)]
  have himg := hle (image_mem_map hg)
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ w)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨z, hz, hzt⟩, ht0⟩ := ((ht.eventually himg).and self_mem_nhdsWithin).exists
  have h0 := mem_of_mem_nhds hg
  have : z = 0 := by
    rw [← (hz : g _ = z), ← (h0 : g _ = 0)]
    simp [hzt, hw, hx]
  rw [this, hx] at hzt
  exact (smul_ne_zero ht0 hw0) hzt.symm

/-- A symplectic plane is no second Lagrangian of the space of dimension four either. -/
theorem not_symplectic_plane_snd : ¬ ∃ L : PairData ((ℂ × ℂ) × ℂ × ℂ),
    L.halfDim = 2 ∧ (∀ x, L.form x = symplecticForm.compl₁₂ (LinearMap.fst ℂ _ _)
      (LinearMap.fst ℂ _ _) + symplecticForm.compl₁₂ (LinearMap.snd ℂ _ _)
      (LinearMap.snd ℂ _ _)) ∧ L.snd = {z | z.2 = 0} := by
  rintro ⟨⟨n, M, A, B, hA, hB, ω, halt, η, η', hη, hη', hM, hAL, hBL⟩, hn, hω, hB'⟩
  exact not_symplectic_plane_lagrangian
    ⟨⟨n, M, B, A, hB, hA, ω, halt, η', η, hη', hη, hM, hBL, hAL⟩, hn, hω, hB'⟩

/-- The chart `(q, p)` on a smaller domain. -/
abbrev smallChart : ChartFamily diagonalPair where
  paramDim := 0
  domain := {x | x.2.1 0 ≠ 5}
  map := diagonalChart.map
  gen := diagonalChart.gen
  isOpen_domain := isOpen_ne_fun (by fun_prop) continuous_const
  analyticOn_map x _ := diagonalChart.analyticOn_map x (zero_ne_one)
  analyticOn_gen z _ := diagonalChart.analyticOn_gen z (zero_ne_one)
  graph_mem z hz := hz
  mem_ambient _ _ := trivial
  injective t a b _ _ h := shear_injective (fun _ => (0 : ℂ)) t h
  isOpen_image t := ⟨_, isOpen_image_shear (fun _ => (0 : ℂ)) t
    (isOpen_ne_fun (f := fun a : Coord 1 × Coord 1 => a.1 0) (g := fun _ => 5) (by fun_prop)
      continuous_const), inter_univ _⟩
  form_eq x _ := diagonalChart.form_eq x zero_ne_one
  mem_fst_iff t q p _ := diagonalChart.mem_fst_iff t q p zero_ne_one
  mem_snd_iff t q p h := (diagonalChart.mem_snd_iff t q p zero_ne_one).trans
    ⟨fun e => ⟨h, e.2⟩, fun e => ⟨zero_ne_one, e.2⟩⟩
  gen_eq_zero z _ := diagonalChart.gen_eq_zero z zero_ne_one
  ratio_ne_zero z _ := diagonalChart.ratio_ne_zero z zero_ne_one

/-- Maps of families compose, the changes of parameters composing: with the identity and the
restrictions they make the families into a category. -/
theorem exists_hom_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : PairData E}
    {c'' c' c : ChartFamily L} (g : ChartFamily.Hom c'' c') (f : ChartFamily.Hom c' c) :
    ∃ h : ChartFamily.Hom c'' c, h.param = f.param ∘ g.param :=
  ⟨{ param := f.param ∘ g.param
     analyticOn_param := fun x hx =>
       ((f.analyticOn_param _ (g.mem_domain x hx)).comp
         (f := fun y : Coord c''.paramDim × Coord L.halfDim × Coord L.halfDim =>
           (g.param y.1, y.2))
         ((g.analyticOn_param x hx).prod analyticAt_snd) :)
     mem_domain := fun x hx => f.mem_domain _ (g.mem_domain x hx)
     map_eq := fun x hx => (g.map_eq x hx).trans (f.map_eq _ (g.mem_domain x hx))
     gen_eq := fun z hz => (g.gen_eq z hz).trans (f.gen_eq _ (g.mem_zeroSection hz)) }, rfl⟩

/-- Restriction to a smaller chart is a map of families. -/
theorem exists_hom_restriction : ∃ c' c : ChartFamily diagonalPair,
    c'.paramDim = 0 ∧ c.paramDim = 0 ∧ Nonempty (ChartFamily.Hom c' c) ∧
      ∃ x : Coord c.paramDim × Coord 1 × Coord 1,
        x ∈ c.domain ∧ ∀ y ∈ c'.domain, c'.map y ≠ c.map x := by
  refine ⟨smallChart, diagonalChart, rfl, rfl, ⟨⟨id, analyticOnNhd_fst, fun _ _ => zero_ne_one,
    fun _ _ => rfl, fun _ _ => rfl⟩⟩, (0, fun _ => 5, 0), zero_ne_one,
    fun y hy h => (hy : y.2.1 0 ≠ 5) ?_⟩
  simpa [smallChart, shear] using congrArg Prod.fst h

/-- `(q, p) ↦ (exp q, p exp (-q))` is no chart. -/
theorem not_exists_exp_chart :
    ¬ ∃ c : ChartFamily (puncturedPair (fun _ => 1) continuous_const fun _ _ => one_ne_zero),
      c.domain = univ ∧
        ∀ x, c.map x = (Complex.exp (x.2.1 0), x.2.2 0 * Complex.exp (-x.2.1 0)) := by
  rintro ⟨c, hd, hm⟩
  have h := c.injective 0 (0, 0) (fun _ => 2 * Real.pi * Complex.I, 0) (hd ▸ mem_univ _)
    (hd ▸ mem_univ _) (by simp [hm, Complex.exp_two_pi_mul_I])
  have h' := congrFun (congrArg Prod.fst h) 0
  simp [Real.pi_ne_zero] at h'

/-- A chart finds every point of both Lagrangians in its image as a critical point. -/
theorem mem_range_toIntersection {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : PairData V} (c : ChartFamily L) (x : L.intersection) (h : x.1 ∈ c.map '' c.domain) :
    x ∈ range c.toIntersection := by
  obtain ⟨⟨t, q, p⟩, hd, he⟩ := h
  obtain rfl := (c.mem_fst_iff t q p hd).1 (he.symm ▸ x.2.1)
  obtain ⟨hz, hg⟩ := (c.mem_snd_iff t q 0 hd).1 (he.symm ▸ x.2.2)
  exact ⟨⟨⟨(t, q), hz⟩, hg.symm⟩, Subtype.ext he⟩

/-- The coordinates `(q + q p, p)` are not symplectic. -/
theorem not_exists_quadratic_chart : ¬ ∃ (c : ChartFamily parallelPair)
    (x : Coord c.paramDim × Coord 1 × Coord 1), x ∈ c.domain ∧ x.2.2 0 ≠ 0 ∧
      ∀ y, c.map y = (y.2.1 0 * (1 + y.2.2 0), y.2.2 0) := by
  rintro ⟨c, x, hx, hp, hm⟩
  have hd : ∀ a : Coord 1 × Coord 1, fderiv ℂ c.map x (0, a) =
      (a.1 0 * (1 + x.2.2 0) + x.2.1 0 * a.2 0, a.2 0) := by
    intro a
    refine fderiv_apply_eq (c.analyticOn_map x hx).differentiableAt ?_
    have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const (a.1 0)).const_add (x.2.1 0))
    have h2 := (((hasDerivAt_id (0 : ℂ)).mul_const (a.2 0)).const_add (x.2.2 0))
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq
      ((h1.mul (h2.const_add 1)).prodMk h2) (.of_forall fun s => by simp [hm]))
      (Prod.ext (by simp) (by simp))
  have h := c.form_eq x hx (Pi.single 0 1, 0) (0, Pi.single 0 1)
  rw [hd, hd] at h
  simp [symplecticForm_apply] at h
  exact hp h

/-- The member at a parameter pulls back to a family in which that parameter is constant: changes
of parameters need not be injective. -/
theorem exists_hom_param_not_injective : ∃ (c' c : ChartFamily diagonalPair)
    (g : ChartFamily.Hom c' c), ¬ Function.Injective g.param :=
  ⟨diagonalFamily (d := 1) (fun _ => 0) analyticOnNhd_const, diagonalChart,
    ⟨fun _ => 0, analyticOnNhd_const, fun _ _ => zero_ne_one, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun h => zero_ne_one (congrFun (h (a₁ := (fun _ => 0 : Coord 1)) (a₂ := fun _ => 1) rfl) 0)⟩

end

end FarTopology.SkeinFloer.PairTests
