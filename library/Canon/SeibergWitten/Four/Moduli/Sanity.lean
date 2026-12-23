/-
Tests for the Seiberg-Witten moduli space in dimension four.
-/
import Canon.SeibergWitten.Four.Moduli
import Canon.Lemmas.Manifold.SpincFour.FlatTorus
import Canon.Lemmas.SeibergWitten.Four.GaugeRelation
import Canon.Lemmas.SeibergWitten.Four.FlatSolutions
import Canon.SeibergWitten.Four.Equations.Sanity
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGauge
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for the moduli space

Configurations converge when their connection forms and spinors converge with all derivatives on
compact sets in every chart; coordinates of the spinor depend continuously on the configuration;
on the flat torus a sequence of spinors tends to zero uniformly but not in the topology.  Smooth
families may be restricted and reparametrised, and on the torus the spinors `(t, 0)` form one
while `(|t|, 0)` and the connections `|t| dx₀` do not.  Two solutions give one point exactly when
they are gauge equivalent: on the torus `4 π dx₀` gives the point of the trivial connection and
`2 π dx₀` another one, neither irreducible, and a perturbation has an
irreducible point, represented by two solutions with opposite spinors.  The
smooth structure of the irreducible moduli space is unique; on the line, the structure cut out by
smooth functions is the standard one and neither of those of the charts `t ↦ t³`, `t ↦ ∛t`,
nor an atlas holding both of `t`, `t³`.  The irreducible part is open in the quotient topology.
-/

namespace Manifold.SpincStructureFour.ModuliSanity

noncomputable section

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}
  {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}

/-! ### The topology of configurations -/

/-- The part of a chart over the domain of a frame is open. -/
theorem isOpen_chartDomain (i : S.Index) (x₀ : M) : IsOpen (S.chartDomain i x₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (S.isOpen_baseSet i)

/-- Configurations converge exactly when, in every frame and chart, every derivative of the
connection form and of the spinor converges uniformly on compact sets. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → Configuration S} {c : Configuration S} :
    Filter.Tendsto F l (𝓝 c) ↔ ∀ (i : S.Index) (x₀ : M) (j : ℕ)
      (K : Set (EuclideanSpace ℝ (Fin 4))), IsCompact K → K ⊆ S.chartDomain i x₀ →
      TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ j
            (formInChartB (𝓡 4) x₀ ((F n).connection.form i)) (S.chartDomain i x₀))
          (iteratedFDerivWithin ℝ j (formInChartB (𝓡 4) x₀ (c.connection.form i))
            (S.chartDomain i x₀)) l K ∧
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ j
            (fun z => S.plusCoord i (F n).spinor.1 ((extChartAt (𝓡 4) x₀).symm z))
            (S.chartDomain i x₀))
          (iteratedFDerivWithin ℝ j
            (fun z => S.plusCoord i c.spinor.1 ((extChartAt (𝓡 4) x₀).symm z))
            (S.chartDomain i x₀)) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun i x₀ => forall_congr' fun j => ?_
  rw [Prod.tendsto_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn,
    UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => ⟨h.1 K ⟨hK, hKs⟩, h.2 K ⟨hK, hKs⟩⟩,
    fun h => ⟨fun K hK => (h K hK.1 hK.2).1, fun K hK => (h K hK.1 hK.2).2⟩⟩

/-- The coordinates of the spinor in a frame depend continuously on the configuration. -/
theorem continuous_plusCoord (i : S.Index) {x : M} (hx : x ∈ S.baseSet i) :
    Continuous fun c : Configuration S => S.plusCoord i c.spinor.1 x := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  have hz : extChartAt (𝓡 4) x x ∈ S.chartDomain i x :=
    ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  have h := ((tendsto_iff.1 (Filter.tendsto_id (x := 𝓝 c))) i x 0 {extChartAt (𝓡 4) x x}
    isCompact_singleton (singleton_subset_iff.2 hz)).2.tendsto_at (mem_singleton _)
  have h2 := ((continuous_eval_const (F := ContinuousMultilinearMap ℝ
    (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (Fin 2 → ℂ)) 0).tendsto _).comp h
  simpa [Function.comp_def, iteratedFDerivWithin_zero_apply, ContinuousAt] using h2

section Torus

open Complex (I)
open scoped Real

/-- A smooth spinor on the flat torus, with the trivial connection. -/
def torusConfiguration (ψ : FlatTorus 4 → Fin 2 → ℂ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ) : Configuration flatTorus where
  connection := flatTorusConnection 0 isSmoothForm_zero
  spinor := ⟨ψ, mem_plusSections_flatTorus hψ⟩

/-- The first coordinate `(n + 1)⁻¹ exp (2 π i (n + 1) q₀)`, the second zero. -/
def wave (n : ℕ) (q : FlatTorus 4) : Fin 2 → ℂ :=
  Pi.single 0 (((n : ℂ) + 1)⁻¹ * FlatTorus.winding 0 q ^ (n + 1))

/-- These spinors are smooth. -/
theorem contMDiff_wave (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (wave n) := by
  have h : ContDiff ℝ ∞ fun w : ℂ => (Pi.single 0 (((n : ℂ) + 1)⁻¹ * w ^ (n + 1)) : Fin 2 → ℂ) :=
    ((LinearMap.toContinuousLinearMap
      (LinearMap.single ℝ (fun _ : Fin 2 => ℂ) 0)).contDiff).comp
        (contDiff_const.mul (contDiff_id.pow _))
  exact h.contMDiff.comp (FlatTorus.contMDiff_winding 0)

/-- Uniform convergence is not convergence of configurations: the spinors `wave n` tend to zero
uniformly, but their configurations do not tend to the zero configuration. -/
theorem wave_not_tendsto :
    TendstoUniformly wave 0 Filter.atTop ∧
      ¬ Filter.Tendsto (fun n => torusConfiguration (wave n) (contMDiff_wave n)) Filter.atTop
        (𝓝 (torusConfiguration 0 contMDiff_const)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hε] with n hn q
    rw [Pi.zero_apply, dist_zero_left, wave, Pi.norm_single, norm_mul, norm_pow,
      FlatTorus.norm_winding, one_pow, mul_one, norm_inv,
      show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rw [one_div] at hn
    exact hn
  · set z := extChartAt (𝓡 4) (0 : FlatTorus 4) 0 with hzdef
    have hz : z ∈ flatTorus.chartDomain () (0 : FlatTorus 4) :=
      ⟨mem_extChartAt_target _, mem_univ _⟩
    have hd : ∀ (ψ : FlatTorus 4 → Fin 2 → ℂ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ),
        iteratedFDerivWithin ℝ 1
          (fun w => flatTorus.plusCoord () (torusConfiguration ψ hψ).spinor.1
            ((extChartAt (𝓡 4) (0 : FlatTorus 4)).symm w))
          (flatTorus.chartDomain () (0 : FlatTorus 4)) z
          (fun _ => EuclideanSpace.single 0 1) 0 =
        deriv (fun t : ℝ => ψ (FlatTorus.proj (z + t • EuclideanSpace.single 0 1)) 0) 0 := by
      intro ψ hψ
      have hf : (fun w => flatTorus.plusCoord () (torusConfiguration ψ hψ).spinor.1
          ((extChartAt (𝓡 4) (0 : FlatTorus 4)).symm w)) = ψ ∘ FlatTorus.proj := by
        funext w
        rw [Function.comp_apply, ← FlatTorus.extChartAt_symm_apply (0 : FlatTorus 4)]
        exact one_mulVec _
      rw [hf, iteratedFDerivWithin_of_isOpen 1 (isOpen_chartDomain _ _) hz,
        iteratedFDeriv_one_apply]
      have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (ψ ∘ FlatTorus.proj) :=
        hψ.comp (FlatTorus.contMDiff_proj ∞)
      have hdiff : DifferentiableAt ℝ (ψ ∘ FlatTorus.proj) z :=
        (contMDiff_iff_contDiff.1 hsm).differentiable (by simp) z
      have hline : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add z
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      exact ((hasDerivAt_pi.1 hcomp) 0).deriv.symm
    have h1 := ((tendsto_iff.1 h) () (0 : FlatTorus 4) 1 {z} isCompact_singleton
      (singleton_subset_iff.2 hz)).2.tendsto_at (mem_singleton z)
    have h2 := (((continuous_apply (0 : Fin 2)).comp (continuous_eval_const
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 4)) (Fin 2 → ℂ))
      (fun _ => EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))).tendsto _).comp h1
    simp only [Function.comp_def, hd] at h2
    have hval : ∀ n : ℕ,
        deriv (fun t : ℝ => wave n (FlatTorus.proj (z + t • EuclideanSpace.single 0 1)) 0) 0 =
          2 * π * I * Complex.exp (2 * π * ((n : ℂ) + 1) * z 0 * I) := by
      intro n
      have hfun : (fun t : ℝ =>
          wave n (FlatTorus.proj (z + t • EuclideanSpace.single 0 1)) 0) = fun t : ℝ =>
            ((n : ℂ) + 1)⁻¹ * Complex.exp (2 * π * ((n : ℂ) + 1) * ((z 0 : ℂ) + t) * I) := by
        funext t
        rw [wave, Pi.single_eq_same, FlatTorus.winding_proj, ← Complex.exp_nat_mul]
        congr 2
        simp
        ring
      rw [hfun]
      have h0 : HasDerivAt (fun t : ℝ => 2 * (π : ℂ) * ((n : ℂ) + 1) * ((z 0 : ℂ) + t) * I)
          (2 * π * ((n : ℂ) + 1) * 1 * I) 0 :=
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (z 0 : ℂ)).const_mul _).mul_const I
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [(h0.cexp.const_mul (((n : ℂ) + 1)⁻¹)).deriv]
      field_simp
      simp
    simp only [hval, Pi.zero_apply, deriv_const] at h2
    have h3 := (continuous_norm.tendsto _).comp h2
    have hn : ∀ n : ℕ,
        ‖2 * (π : ℂ) * I * Complex.exp (2 * π * ((n : ℂ) + 1) * z 0 * I)‖ = 2 * π := by
      intro n
      rw [norm_mul, show 2 * (π : ℂ) * ((n : ℂ) + 1) * z 0 * I =
        ((2 * π * ((n : ℝ) + 1) * z 0 : ℝ) : ℂ) * I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      simp [abs_of_pos Real.pi_pos]
    simp only [Function.comp_def, hn, norm_zero] at h3
    exact (by positivity : (2 * π : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds h3)

end Torus

/-! ### Smooth families -/

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {c : P → Configuration S} {W : Set P}

/-- A constant family is smooth. -/
theorem isSmoothFamily_const (c₀ : Configuration S) : IsSmoothFamily J (fun _ : P => c₀) W := by
  refine ⟨fun i x₀ => ?_, fun i => ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 (c₀.connection.contDiffOn_form i x₀)).comp
      contMDiffOn_snd fun p hp => hp.2
  · exact (c₀.spinor.2 i).comp contMDiffOn_snd fun p hp => hp.2

/-- Smooth families may be reparametrised by smooth maps. -/
theorem isSmoothFamily_comp (h : IsSmoothFamily J c W) {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ F' H'}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q] {f : Q → P} {V : Set Q}
    (hf : ContMDiffOn K J ∞ f V) (hm : MapsTo f V W) :
    IsSmoothFamily K (fun q => c (f q)) V := by
  refine ⟨fun i x₀ => ?_, fun i => ?_⟩
  · exact (h.1 i x₀).comp (hf.prodMap contMDiffOn_id) fun p hp => ⟨hm hp.1, hp.2⟩
  · exact (h.2 i).comp (hf.prodMap contMDiffOn_id) fun p hp => ⟨hm hp.1, hp.2⟩

/-- Every member of a smooth family has smooth connection forms and spinor, jointly with the
parameter: smoothness is inherited by smaller parameter sets. -/
theorem isSmoothFamily_mono (h : IsSmoothFamily J c W) {V : Set P} (hV : V ⊆ W) :
    IsSmoothFamily J c V :=
  ⟨fun i x₀ => (h.1 i x₀).mono (prod_mono hV Subset.rfl),
    fun i => (h.2 i).mono (prod_mono hV Subset.rfl)⟩

end Family

/-! ### Uniqueness of the smooth structure -/

/-- The identity from one smooth structure of the irreducible moduli space to another is
smooth. -/
theorem contMDiff_id_of_isSmoothModuliStructure {d d' : ℕ}
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (S.irreducibleModuliSpace η))
    (cs' : ChartedSpace (EuclideanSpace ℝ (Fin d')) (S.irreducibleModuliSpace η))
    (hm : @IsManifold ℝ _ _ _ _ _ _ (𝓡 d) ∞ (S.irreducibleModuliSpace η) _ cs)
    (h : @IsSmoothModuliStructure _ _ _ _ g o S η d cs)
    (h' : @IsSmoothModuliStructure _ _ _ _ g o S η d' cs') :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡 d) (S.irreducibleModuliSpace η) _ cs _ _ _ _ _ (𝓡 d')
      (S.irreducibleModuliSpace η) _ cs' ∞ id := by
  intro q
  obtain ⟨W, s, hWo, hqW, hs, hlift⟩ := h.2.1 q
  set e := @chartAt _ _ _ _ cs q with he
  have hsymm : @ContMDiffOn ℝ _ _ _ _ _ _ (𝓡 d) (EuclideanSpace ℝ (Fin d)) _ _ _ _ _ _ _
      (𝓡 d) (S.irreducibleModuliSpace η) _ cs ∞ e.symm e.target := contMDiffOn_chart_symm
  have hchart : @ContMDiffOn ℝ _ _ _ _ _ _ (𝓡 d) (S.irreducibleModuliSpace η) _ cs _ _ _ _ _
      (𝓡 d) (EuclideanSpace ℝ (Fin d)) _ _ ∞ e e.source := contMDiffOn_chart
  let V : Set (EuclideanSpace ℝ (Fin d)) := e.target ∩ e.symm ⁻¹' W
  have hVo : IsOpen V := e.symm.isOpen_inter_preimage hWo
  have hfam : IsSmoothFamily (𝓡 d) (fun z => s (e.symm z)) V :=
    isSmoothFamily_comp hs (hsymm.mono inter_subset_left) fun z hz => hz.2
  have hf := h'.2.2 d V (fun z => s (e.symm z)) e.symm hVo hfam fun z hz => hlift _ hz.2
  have hqe : q ∈ e.source := @mem_chart_source _ _ _ _ cs q
  have hU : e.source ∩ W ∈ 𝓝 q := (e.open_source.inter hWo).mem_nhds ⟨hqe, hqW⟩
  have hmaps : MapsTo e (e.source ∩ W) V := fun p hp =>
    ⟨e.map_source hp.1, by rw [mem_preimage, e.left_inv hp.1]; exact hp.2⟩
  have hcomp := hf.comp (hchart.mono inter_subset_left) hmaps
  refine (hcomp.congr fun p hp => ?_).contMDiffAt hU
  exact (e.left_inv hp.1).symm

/-- Two smooth structures of the irreducible moduli space agree: the identity between them is
smooth in both directions. -/
theorem smoothStructure_unique {d d' : ℕ}
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (S.irreducibleModuliSpace η))
    (cs' : ChartedSpace (EuclideanSpace ℝ (Fin d')) (S.irreducibleModuliSpace η))
    (hm : @IsManifold ℝ _ _ _ _ _ _ (𝓡 d) ∞ (S.irreducibleModuliSpace η) _ cs)
    (hm' : @IsManifold ℝ _ _ _ _ _ _ (𝓡 d') ∞ (S.irreducibleModuliSpace η) _ cs')
    (h : @IsSmoothModuliStructure _ _ _ _ g o S η d cs)
    (h' : @IsSmoothModuliStructure _ _ _ _ g o S η d' cs') :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡 d) (S.irreducibleModuliSpace η) _ cs _ _ _ _ _ (𝓡 d')
        (S.irreducibleModuliSpace η) _ cs' ∞ id ∧
      @ContMDiff ℝ _ _ _ _ _ _ (𝓡 d') (S.irreducibleModuliSpace η) _ cs' _ _ _ _ _ (𝓡 d)
        (S.irreducibleModuliSpace η) _ cs ∞ id :=
  ⟨contMDiff_id_of_isSmoothModuliStructure cs cs' hm h h',
    contMDiff_id_of_isSmoothModuliStructure cs' cs hm' h' h⟩

/-! ### Classes of solutions -/

/-- The points of the moduli space are the gauge classes of solutions. -/
theorem class_eq_iff {a b : {c : Configuration S // c.IsMonopole η}} :
    S.moduliMk η a = S.moduliMk η b ↔ Configuration.GaugeEquivalent a.1 b.1 :=
  Configuration.quot_mk_eq_iff

/-- A class is in the irreducible part exactly when its solution is irreducible. -/
theorem mem_irreducibleModuliSpace_iff (a : {c : Configuration S // c.IsMonopole η}) :
    S.moduliMk η a ∈ S.irreducibleModuliSpace η ↔ a.1.IsIrreducible := by
  refine ⟨?_, fun h => ⟨a, h, rfl⟩⟩
  rintro ⟨b, hb, he⟩
  exact (class_eq_iff.1 he).isIrreducible_iff.1 hb

/-- The moduli space has the quotient topology: a set of classes is open exactly when the
solutions over it form an open set. -/
theorem isOpen_classes_iff {U : Set (S.moduliSpace η)} :
    IsOpen U ↔ IsOpen (S.moduliMk η ⁻¹' U) :=
  Iff.rfl

/-- The irreducible classes form an open part of the moduli space. -/
theorem isOpen_irreducibleModuliSpace : IsOpen (S.irreducibleModuliSpace η) := by
  have hc : ∀ x, Continuous fun c : Configuration S =>
      S.plusCoord (S.indexAt x) c.spinor.1 x :=
    fun x => continuous_plusCoord _ (S.mem_baseSet_at x)
  have h : S.moduliMk η ⁻¹' S.irreducibleModuliSpace η =
      ⋃ x, Subtype.val ⁻¹' {c : Configuration S |
        S.plusCoord (S.indexAt x) c.spinor.1 x ≠ 0} := by
    ext a
    rw [mem_preimage, mem_irreducibleModuliSpace_iff, mem_iUnion]
    have he : ∀ x, S.plusCoord (S.indexAt x) a.1.spinor.1 x = a.1.spinor.1 x := fun x => by
      have hx := S.mem_baseSet_at x
      have hu := Matrix.mem_unitaryGroup_iff'.1
        (S.coordPlus_mem_unitaryGroup (S.indexAt x) (S.indexAt x) x ⟨hx, hx⟩)
      have h1 : S.coordPlus (S.indexAt x) (S.indexAt x) x = 1 := by
        have h2 := congrArg (star (S.coordPlus (S.indexAt x) (S.indexAt x) x) * ·)
          (S.coordPlus_mul (S.indexAt x) (S.indexAt x) (S.indexAt x) x ⟨⟨hx, hx⟩, hx⟩)
        simpa only [← mul_assoc, hu, one_mul] using h2
      rw [plusCoord, h1, one_mulVec]
    simp only [mem_preimage, mem_ofPred_eq, he]
    exact ⟨fun hne => by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (funext hall)), fun ⟨x, hx⟩ h0 => hx (by rw [h0]; rfl)⟩
  rw [isOpen_classes_iff, h]
  exact isOpen_iUnion fun x =>
    (isOpen_ne.preimage (hc x)).preimage continuous_subtype_val

section Examples

open Complex (I)
open scoped Real

/-- The flat configurations with zero spinor solve the unperturbed equations. -/
theorem isMonopole_flat (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    Configuration.IsMonopole ⟨flatConstConnection α, constSpinor 0⟩ 0 := by
  have h0 : constSpinor 0 = 0 := rfl
  refine (EquationsTest.isMonopole_const_iff α 0 0).2
    ⟨⟨_, isDiracOperator_flatDirac α, by rw [h0]; exact LinearMap.map_zero _⟩,
      ((EquationsTest.isMonopole_const_iff 0 0 0).1 EquationsTest.isMonopole_flat_zero).2⟩

/-- The class of the flat configuration `(t dx₀, 0)`. -/
def flatClass (t : ℝ) : flatTorus.moduliSpace 0 :=
  flatTorus.moduliMk 0 ⟨⟨flatConstConnection (t • coordForm 0), constSpinor 0⟩, isMonopole_flat _⟩

/-- The winding transformation identifies the flat connections `0` and `4 π dx₀`. -/
theorem flatClass_four_pi : flatClass (4 * π) = flatClass 0 := by
  refine (class_eq_iff.2 ⟨FlatTorus.winding 0, FlatTorus.contMDiff_winding 0,
    FlatTorus.norm_winding 0, fun x => ?_, fun i x _ v => ?_⟩).symm
  · simp [constSpinor]
  · have hne : FlatTorus.winding 0 x ≠ 0 := fun h => by
      simpa [h] using FlatTorus.norm_winding 0 x
    erw [FlatTorus.mfderiv_winding]
    change ((4 * π) • coordForm 0) ![v] = ((0 : ℝ) • coordForm 0) ![v] + _
    have key : ((FlatTorus.winding 0 x)⁻¹ * (2 * (π : ℂ) * I * (((show EuclideanSpace ℝ (Fin 4) from v) 0 : ℝ) : ℂ) *
        FlatTorus.winding 0 x)).im = 2 * π * (show EuclideanSpace ℝ (Fin 4) from v) 0 := by
      field_simp
      simp
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    erw [key, coordForm_apply]
    simp
    ring

/-- The flat connections `0` and `2 π dx₀` are different points. -/
theorem flatClass_two_pi_ne : flatClass (2 * π) ≠ flatClass 0 := by
  intro h
  obtain ⟨u, hu, h1, -, hθ⟩ := class_eq_iff.1 h.symm
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let G : ℝ → ℂ := fun t => u (FlatTorus.proj (t • e))
  have hG : ∀ t, HasDerivAt G ((π : ℂ) * I * G t) t := by
    intro t
    have hsm := contDiff_comp_proj hu
    have hd : HasDerivAt G (fderiv ℝ (u ∘ FlatTorus.proj) (t • e) e) t := by
      have hline : HasDerivAt (fun s : ℝ => s • e) e t := by
        simpa using (hasDerivAt_id t).smul_const e
      exact ((hsm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
    have heq := hθ () (FlatTorus.proj (t • e)) (mem_univ _) e
    change ((2 * π) • coordForm 0) ![e] = ((0 : ℝ) • coordForm 0) ![e] + _ at heq
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply] at heq
    erw [coordForm_apply, mfderiv_apply_eq_fderiv_comp_proj hu] at heq
    set D := fderiv ℝ (u ∘ FlatTorus.proj) (t • e) e with hD
    have he0 : e 0 = 1 := by simp [e]
    rw [he0, smul_eq_mul, smul_eq_mul, mul_one, zero_mul, zero_add] at heq
    have him : ((G t)⁻¹ * D).im = π := by
      have : 2 * π = 2 * ((G t)⁻¹ * D).im := heq
      linarith
    have hn : ∀ s, ‖G s‖ ^ 2 = 1 := fun s => by simp [G, h1]
    have hre : ((G t)⁻¹ * D).re = 0 := by
      have hc := (hd.norm_sq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hn s).symm)
      have hz := hc.unique (hasDerivAt_const t (1 : ℝ))
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn t]
      simp [Complex.inner] at hz ⊢
      linarith
    have hne : G t ≠ 0 := fun h0 => by simpa [G, h0] using h1 (FlatTorus.proj (t • e))
    have hval : (G t)⁻¹ * D = (π : ℂ) * I := Complex.ext (by simp [hre]) (by simp [him])
    rw [← hval, mul_comm, mul_inv_cancel_left₀ hne]
    exact hd
  let H : ℝ → ℂ := fun t => Complex.exp (-((t : ℂ) * (π * I))) * G t
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have he : HasDerivAt (fun s : ℝ => Complex.exp (-((s : ℂ) * (π * I))))
        (Complex.exp (-((t : ℂ) * (π * I))) * -(π * I)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const ((π : ℂ) * I)).fun_neg.cexp
    exact (he.mul (hG t)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) (fun t => (hH t).deriv) 1 0
  have hper : G 1 = G 0 := by
    change u (FlatTorus.proj ((1 : ℝ) • e)) = u (FlatTorus.proj ((0 : ℝ) • e))
    rw [one_smul, zero_smul]
    have := FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 4)) 0
    rw [zero_add] at this
    rw [this]
  have hne : G 0 ≠ 0 := fun h0 => by
    have h := h1 (FlatTorus.proj ((0 : ℝ) • e))
    rw [show u (FlatTorus.proj ((0 : ℝ) • e)) = 0 from h0, norm_zero] at h
    exact zero_ne_one h
  simp only [H, hper, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero] at hc
  rw [Complex.exp_neg, Complex.exp_pi_mul_I] at hc
  norm_num at hc
  exact hne (by linear_combination (-(1 : ℂ) / 2) * hc)

/-- The class of the flat reducible solution is not in the irreducible part. -/
theorem flatClass_notMem_irreducible (t : ℝ) :
    flatClass t ∉ flatTorus.irreducibleModuliSpace 0 := fun h =>
  (mem_irreducibleModuliSpace_iff _).1 h rfl

/-- The irreducible solution of the equations perturbed by `-(e 0 ∧ e 1 + e 2 ∧ e 3) / 4`. -/
def irreducibleSolution : {c : Configuration flatTorus // c.IsMonopole
    (-(1 / 4 : ℝ) • selfDualForm)} :=
  ⟨⟨flatConstConnection 0, constSpinor ![1, 0]⟩, EquationsTest.isMonopole_irreducible_example⟩

/-- Its class is in the irreducible part. -/
theorem irreducibleSolution_mem :
    flatTorus.moduliMk _ irreducibleSolution ∈
      flatTorus.irreducibleModuliSpace (-(1 / 4 : ℝ) • selfDualForm) :=
  (mem_irreducibleModuliSpace_iff _).2 fun h =>
    one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) 0) 0)

/-- It represents its class, and the configuration with zero spinor does not. -/
theorem representsClass_irreducibleSolution :
    RepresentsClass flatTorus _ irreducibleSolution.1 ⟨_, irreducibleSolution_mem⟩ ∧
      ¬ RepresentsClass flatTorus _ ⟨flatConstConnection 0, constSpinor 0⟩
        ⟨_, irreducibleSolution_mem⟩ :=
  ⟨⟨irreducibleSolution.2, rfl⟩, fun ⟨_, he⟩ =>
    (class_eq_iff.1 he).isIrreducible_iff.2
      (fun h0 => one_ne_zero (congrFun (congrFun (congrArg Subtype.val h0) 0) 0)) rfl⟩

/-- The irreducible solution and its image under the constant gauge transformation `-1` represent
one irreducible class. -/
theorem exists_representsClass_neg :
    ∃ q, RepresentsClass flatTorus (-(1 / 4 : ℝ) • selfDualForm)
        ⟨flatConstConnection 0, constSpinor ![1, 0]⟩ q ∧
      RepresentsClass flatTorus _ ⟨flatConstConnection 0, constSpinor ![-1, 0]⟩ q := by
  have hm : Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor ![-1, 0]⟩
      (-(1 / 4 : ℝ) • selfDualForm) := isMonopole_unit_spinor (by simp)
  refine ⟨⟨_, irreducibleSolution_mem⟩, ⟨irreducibleSolution.2, rfl⟩,
    ⟨hm, (Quot.sound ⟨fun _ => -1, contMDiff_const, fun _ => by simp, fun x => ?_,
      fun i x _ v => ?_⟩).symm⟩⟩
  · ext a
    fin_cases a <;> simp [irreducibleSolution, constSpinor]
  · erw [mfderiv_const]
    simp only [irreducibleSolution]
    change _ = _ + 2 * ((-1 : ℂ)⁻¹ * (0 : ℂ)).im
    simp

/-! ### Both components enter the topology -/

/-- Two spinors with one connection can be told apart. -/
theorem not_inseparable_spinor :
    ¬ Inseparable (⟨flatConstConnection 0, constSpinor ![1, 0]⟩ : Configuration flatTorus)
      ⟨flatConstConnection 0, constSpinor 0⟩ := by
  intro h
  have he := (h.map (continuous_plusCoord (S := flatTorus) () (mem_univ (0 : FlatTorus 4)))).eq
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (![1, 0] : Fin 2 → ℂ) =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (0 : Fin 2 → ℂ) at he
  rw [one_mulVec, one_mulVec] at he
  exact one_ne_zero (congrFun he 0)

/-- Two connections with one spinor can be told apart. -/
theorem not_inseparable_connection :
    ¬ Inseparable (⟨flatConstConnection (coordForm 0), constSpinor 0⟩ : Configuration flatTorus)
      ⟨flatConstConnection 0, constSpinor 0⟩ := by
  intro h
  set z := extChartAt (𝓡 4) (0 : FlatTorus 4) 0 with hz
  have hzm : z ∈ flatTorus.chartDomain () (0 : FlatTorus 4) :=
    ⟨mem_extChartAt_target _, mem_univ _⟩
  have hT : Filter.Tendsto
      (fun _ : ℕ => (⟨flatConstConnection (coordForm 0), constSpinor 0⟩ : Configuration flatTorus))
      Filter.atTop (𝓝 ⟨flatConstConnection 0, constSpinor 0⟩) :=
    h.nhds_eq ▸ tendsto_const_nhds
  have hu := tendsto_nhds_unique tendsto_const_nhds
    (((tendsto_iff.1 hT) () 0 0 {z} isCompact_singleton
      (singleton_subset_iff.2 hzm)).1.tendsto_at (mem_singleton z))
  have hv := congrArg (fun F => F 0 ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ)]) hu
  simp only [iteratedFDerivWithin_zero_apply] at hv
  rw [FlatTorus.formInChart_eq_pullback _ _ hzm.1, FlatTorus.formInChart_eq_pullback _ _ hzm.1]
    at hv
  change coordForm 0 ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ)] =
    (0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ)]
    at hv
  simp [coordForm_apply] at hv

/-! ### Smooth families on the torus -/

/-- The configurations with spinor `(t, 0)` form a smooth family. -/
theorem isSmoothFamily_spinor :
    IsSmoothFamily 𝓘(ℝ) (fun t : ℝ =>
      (⟨flatConstConnection 0, constSpinor ![(t : ℂ), 0]⟩ : Configuration flatTorus)) univ := by
  refine ⟨fun i x₀ => ((flatConstConnection 0).contDiffOn_form i x₀).contMDiffOn.comp
    contMDiffOn_snd fun p hp => hp.2, fun i => ?_⟩
  have h : ContDiff ℝ ∞ fun t : ℝ => (![(t : ℂ), 0] : Fin 2 → ℂ) :=
    contDiff_pi.2 fun a => by fin_cases a <;> first | exact Complex.ofRealCLM.contDiff | exact contDiff_const
  exact ((h.contMDiff.comp contMDiff_fst).contMDiffOn).congr fun p _ => one_mulVec _

/-- The configurations with spinor `(|t|, 0)` do not. -/
theorem not_isSmoothFamily_abs_spinor :
    ¬ IsSmoothFamily 𝓘(ℝ) (fun t : ℝ =>
      (⟨flatConstConnection 0, constSpinor ![((|t| : ℝ) : ℂ), 0]⟩ : Configuration flatTorus)) univ := by
  intro h
  have h2 := (h.2 ()).comp (s := univ) ((contMDiff_id.prodMk
    (contMDiff_const (c := (0 : FlatTorus 4)))).contMDiffOn)
    fun t _ => ⟨mem_univ _, mem_univ _⟩
  have h3 : ContDiff ℝ ∞ fun t : ℝ => (![((|t| : ℝ) : ℂ), 0] : Fin 2 → ℂ) :=
    contMDiff_iff_contDiff.1 ((contMDiffOn_univ.1 h2).congr fun t => (one_mulVec _).symm)
  have h4 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have := (Complex.reCLM.contDiff.comp (contDiff_pi.1 h3 0)).differentiable (by simp) (0 : ℝ)
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero h4

/-- The configurations with connection form `|t| dx₀` do not. -/
theorem not_isSmoothFamily_abs_connection :
    ¬ IsSmoothFamily 𝓘(ℝ) (fun t : ℝ =>
      (⟨flatConstConnection (|t| • coordForm 0), constSpinor 0⟩ : Configuration flatTorus))
        univ := by
  intro h
  set z := extChartAt (𝓡 4) (0 : FlatTorus 4) 0 with hz
  have hzm : z ∈ flatTorus.chartDomain () (0 : FlatTorus 4) :=
    ⟨mem_extChartAt_target _, mem_univ _⟩
  have h2 := (h.1 () 0).comp (s := univ) ((contMDiff_id.prodMk
    (contMDiff_const (c := z))).contMDiffOn) fun t _ => ⟨mem_univ _, hzm⟩
  have h3 : ContDiff ℝ ∞ fun t : ℝ => |t| • coordForm 0 := by
    refine contMDiff_iff_contDiff.1 ((contMDiffOn_univ.1 h2).congr fun t => ?_)
    exact (FlatTorus.formInChart_eq_pullback 0 (fun _ => |t| • coordForm 0) hzm.1).symm
  have h4 := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ
    ![EuclideanSpace.single 0 1]).contDiff.comp h3).differentiable (by simp) (0 : ℝ)
  simp [Function.comp_def, coordForm_apply] at h4
  exact not_differentiableAt_abs_zero h4

end Examples

/-! ### The structure of families on the line -/

section Line

/-- The coordinate of the line. -/
def lineChart : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

/-- The coordinate is smooth. -/
theorem contDiff_lineChart : ContDiff ℝ ∞ lineChart :=
  (contDiff_piLp 2).2 fun _ => contDiff_id

/-- So is its inverse. -/
theorem contDiff_lineChart_symm : ContDiff ℝ ∞ lineChart.symm :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- The cube as a homeomorphism of the real line. -/
def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    ((continuous_pow 3).surjective (Filter.tendsto_pow_atTop (by norm_num))
      (Filter.tendsto_atBot.2 fun b => by
        filter_upwards [Filter.eventually_le_atBot (min b (-1))] with x hx
        have h1 : x ≤ -1 := hx.trans (min_le_right _ _)
        have h2 : x ≤ b := hx.trans (min_le_left _ _)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]))).toHomeomorph

/-- The cube cubes. -/
theorem cube_apply (t : ℝ) : cube t = t ^ 3 := rfl

/-- The structure of smooth real functions, for a charted space structure on the line. -/
def IsLineStructureFor (cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ) : Prop :=
  letI := cs
  IsSmoothStructureOfFamilies 1 (fun c t : ℝ => c = t)
    (fun s W => ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ s W) fun k c V => ContMDiffOn (𝓡 k) 𝓘(ℝ) ∞ c V

/-- The same for the structure of one chart. -/
def IsLineStructure (e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1)) : Prop :=
  IsLineStructureFor e.isOpenEmbedding.singletonChartedSpace

/-- The inverse of a chart is smooth for its structure. -/
theorem contMDiff_chart_symm (e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1)) :
    letI := e.isOpenEmbedding.singletonChartedSpace
    ContMDiff (𝓡 1) (𝓡 1) ∞ e.symm := by
  let _ := e.isOpenEmbedding.singletonChartedSpace
  show ContMDiff (𝓡 1) (𝓡 1) ∞ e.symm
  have h := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 1) (n := ∞) e.isOpenEmbedding
  rw [e.surjective.range_eq, contMDiffOn_univ] at h
  have hinv : ⇑(Topology.IsOpenEmbedding.toOpenPartialHomeomorph e e.isOpenEmbedding).symm =
      e.symm := by
    funext y
    apply e.injective
    rw [e.apply_symm_apply]
    exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv e e.isOpenEmbedding
      (e.surjective y)
  rwa [hinv] at h

/-- The standard structure is the structure of smooth families. -/
theorem isLineStructure_standard : IsLineStructure lineChart := by
  let _ := lineChart.isOpenEmbedding.singletonChartedSpace
  refine ⟨lineChart.isOpenEmbedding.isManifold_singleton,
    fun q => ⟨univ, id, isOpen_univ, mem_univ _, ?_, fun _ _ => rfl⟩, fun k V c f _ hc hf => ?_⟩
  · exact ((contDiff_lineChart_symm.contMDiff.comp (contMDiff_isOpenEmbedding (I := 𝓡 1) (n := ∞)
      lineChart.isOpenEmbedding)).congr fun t => (lineChart.symm_apply_apply t).symm).contMDiffOn
  · exact (((contMDiff_chart_symm lineChart).comp contDiff_lineChart.contMDiff).comp_contMDiffOn
      hc).congr fun p hp => ((lineChart.symm_apply_apply _).trans (hf p hp)).symm

/-- A function whose cube is the identity near zero is not differentiable there. -/
theorem not_differentiableAt_of_cube_eq {g : ℝ → ℝ} (h : ∀ᶠ y in 𝓝 0, g y ^ 3 = y) :
    ¬ DifferentiableAt ℝ g 0 := by
  intro hg
  have h0 : g 0 = 0 := eq_zero_of_pow_eq_zero h.self_of_nhds
  have h1 := ((hg.hasDerivAt.pow 3).congr_of_eventuallyEq
    (h.mono fun y hy => hy.symm)).unique (hasDerivAt_id (0 : ℝ))
  simp [h0] at h1

/-- The chart `t ↦ t³` is not that structure: no local lift is smooth at zero. -/
theorem not_isLineStructure_cube : ¬ IsLineStructure (cube.trans lineChart) := by
  intro h
  let _ := (cube.trans lineChart).isOpenEmbedding.singletonChartedSpace
  obtain ⟨W, s, hW, hqW, hs, hl⟩ := h.2.1 (0 : ℝ)
  have h0 : cube.symm 0 = 0 := by
    rw [cube.symm_apply_eq, cube_apply]
    norm_num
  have hy : ∀ y, (cube.trans lineChart).symm (lineChart y) = cube.symm y := fun y => by simp
  have hnear : ∀ᶠ y : ℝ in 𝓝 0, cube.symm y ∈ W :=
    cube.symm.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW.mem_nhds hqW)
  have hin : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun y : ℝ => cube.symm y :=
    ((contMDiff_chart_symm (cube.trans lineChart)).comp contDiff_lineChart.contMDiff).congr
      fun y => (hy y).symm
  have hg : DifferentiableAt ℝ (fun y : ℝ => s (cube.symm y)) 0 :=
    (contMDiffAt_iff_contDiffAt.1 ((hs.contMDiffAt (hW.mem_nhds hnear.self_of_nhds)).comp (0 : ℝ)
      hin.contMDiffAt)).differentiableAt (by simp)
  refine not_differentiableAt_of_cube_eq (hnear.mono fun y hy => ?_) hg
  have : s (cube.symm y) = cube.symm y := hl _ hy
  rw [this, ← cube_apply, cube.apply_symm_apply]

/-- The chart `t ↦ ∛t` is not that structure either: the identity family is not smooth into
it. -/
theorem not_isLineStructure_cubeRoot : ¬ IsLineStructure (cube.symm.trans lineChart) := by
  intro h
  let _ := (cube.symm.trans lineChart).isOpenEmbedding.singletonChartedSpace
  have hid := contMDiffOn_univ.1 (h.2.2 1 univ lineChart.symm lineChart.symm isOpen_univ
    contDiff_lineChart_symm.contMDiff.contMDiffOn fun _ _ => rfl)
  have hg := (contMDiff_iff_contDiff.1 (contDiff_lineChart_symm.contMDiff.comp
    ((contMDiff_isOpenEmbedding (I := 𝓡 1) (n := ∞)
      (cube.symm.trans lineChart).isOpenEmbedding).comp
        (hid.comp contDiff_lineChart.contMDiff)))).differentiable (by simp) (0 : ℝ)
  refine not_differentiableAt_of_cube_eq (Filter.Eventually.of_forall fun y => ?_) hg
  simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rw [← cube_apply, cube.apply_symm_apply]

/-- The atlas of the two charts `t ↦ t` and `t ↦ t³`, the first chosen at every point. -/
@[instance_reducible]
def twoChartSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ where
  atlas := lineChart.isOpenEmbedding.singletonChartedSpace.atlas ∪
    {(cube.trans lineChart).toOpenPartialHomeomorph}
  chartAt := lineChart.isOpenEmbedding.singletonChartedSpace.chartAt
  mem_chart_source := lineChart.isOpenEmbedding.singletonChartedSpace.mem_chart_source
  chart_mem_atlas x := Or.inl (lineChart.isOpenEmbedding.singletonChartedSpace.chart_mem_atlas x)

/-- An atlas with charts that do not change smoothly is not that structure, whatever chart it
chooses at the points. -/
theorem not_isLineStructureFor_twoCharts : ¬ IsLineStructureFor twoChartSpace := by
  intro h
  let _ := twoChartSpace
  have hm : IsManifold (𝓡 1) ∞ ℝ := h.1
  have hc := hm.compatible (e := (cube.trans lineChart).toOpenPartialHomeomorph)
    (e' := lineChart.isOpenEmbedding.singletonChartedSpace.chartAt 0) (Or.inr rfl)
    (Or.inl (lineChart.isOpenEmbedding.singletonChartedSpace.chart_mem_atlas 0))
  have hd : ContDiffOn ℝ ∞ (fun y => lineChart ((cube.trans lineChart).symm y)) univ := by
    have := (mem_groupoid_of_pregroupoid.1 hc).1
    simpa [contDiffPregroupoid, Function.comp_def] using this
  have hg := ((contDiffOn_univ.1 ((contDiff_lineChart_symm.comp_contDiffOn hd))).comp
    contDiff_lineChart).differentiable (by simp) (0 : ℝ)
  refine not_differentiableAt_of_cube_eq (Filter.Eventually.of_forall fun y => ?_) hg
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_trans_apply]
  rw [← cube_apply, cube.apply_symm_apply]

/-- The smooth structure of the moduli space is the structure of families that the line tests
examine, for the classes of monopoles: on the line that structure is the standard one, and it is
not the chart `t ↦ t³`, not the chart `t ↦ ∛t` and not the atlas of both `t` and `t³`. -/
theorem isSmoothModuliStructure_families_line :
    (∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      [IsManifold (𝓡 4) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : M => TangentSpace (𝓡 4) x)} {o : Orientation (𝓡 4) M}
      (S : SpincStructureFour g o) (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (d : ℕ)
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) (S.irreducibleModuliSpace η)],
      S.IsSmoothModuliStructure η d ↔ IsSmoothStructureOfFamilies d (S.RepresentsClass η)
        (fun s W => IsSmoothFamily (𝓡 d) s W) fun k c V => IsSmoothFamily (𝓡 k) c V) ∧
      IsLineStructure lineChart ∧ ¬ IsLineStructure (cube.trans lineChart) ∧
        ¬ IsLineStructure (cube.symm.trans lineChart) ∧ ¬ IsLineStructureFor twoChartSpace :=
  ⟨fun _ _ _ => Iff.rfl, isLineStructure_standard, not_isLineStructure_cube,
    not_isLineStructure_cubeRoot, not_isLineStructureFor_twoCharts⟩

end Line


end

end Manifold.SpincStructureFour.ModuliSanity
