import Canon.Skein.OrientedBalls
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Homotopy.Basic

noncomputable section

open Set LaurentPolynomial unitInterval Topology
open scoped TensorProduct Manifold ContDiff

/-- The closed cube `[-1, 1]³`, as a subspace of `ℝ × ℝ × ℝ`: the source of the charts in which
local moves of links in a three-manifold are drawn.

See more: standard textbooks
Convention: only the model three-ball, no skein module: the closed cube of side 2 about the origin, homeomorphic to the closed unit ball with boundary going to boundary (tested); skein relations are read in its charts. -/
abbrev SkeinCube : Type := ↥(Icc (-1 : ℝ × ℝ × ℝ) 1)

namespace SkeinCube

/-- The centre `0` of the model ball `SkeinCube`.

Convention: the part of the skein module defined here is the model ball of its local relations alone: the centre `0` of the closed cube in whose charts the pictures are drawn. -/
def center : SkeinCube :=
  ⟨0, ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩

/-- The halving of the model ball about its centre.

Convention: the part of the skein module defined here is the ball of a local relation alone: `p ↦ p/2`, which puts a smaller concentric copy of the model ball, the closed cube, inside it with room around it. -/
def halfBall : C(SkeinCube, SkeinCube) :=
  ⟨fun p => ⟨(1 / 2 : ℝ) • p.1, by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at *
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_one, Prod.snd_one] <;> linarith⟩, by fun_prop⟩

/-- The reflection of the model ball in its first coordinate.

Convention: the part of the skein module defined here is the ball of a local relation alone: the orientation-reversing symmetry `x ↦ -x` of the model ball, which tells a ball chart from its mirror image. -/
def reflect : C(SkeinCube, SkeinCube) :=
  ⟨fun p => ⟨(-p.1.1, p.1.2), by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at *
    exact ⟨⟨by simp only [Prod.fst_neg, Prod.fst_one]; linarith, h2⟩,
      ⟨by simp only [Prod.fst_one]; linarith, h4⟩⟩⟩, by fun_prop⟩

def ofStandardBall : C(Canon.Skein.StandardBall, SkeinCube) :=
  ⟨fun q => ⟨((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)),
    ⟨⟨q.1.2.1, q.2.1.2.1, q.2.2.2.1⟩, ⟨q.1.2.2, q.2.1.2.2, q.2.2.2.2⟩⟩⟩, by fun_prop⟩

section OrientedCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

def orientedCharts (o : ManifoldOrientation IM M) : Set C(SkeinCube, M) :=
  {β | Canon.Skein.IsOrientedBallChart IM o (β.comp ofStandardBall)}

end OrientedCharts

end SkeinCube

instance fact_finrank_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] :
    Fact (Module.finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) = 3) :=
  ⟨by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
    (Fact.out : Module.finrank ℝ E = 2), Nat.reduceAdd]⟩

instance fact_finrank_euclideanSpace_three :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
  ⟨by simp⟩

section BallOrientation

variable (M : Type*) [TopologicalSpace M]

def IsTameBall (β : C(SkeinCube, M)) : Prop :=
  ∃ T : C(SkeinCube, M), IsEmbedding T ∧ β = T.comp SkeinCube.halfBall

/-- The balls joined to `β₀` by a path of tame balls.

Convention: the part of the skein module defined here is the ball of a local relation alone: when two tame ball charts are isotopic. The module and its relations are `Kauffman.laurentSkeinModule` and `Kauffman.skeinRelations`. -/
def isotopicBalls (β₀ : C(SkeinCube, M)) : Set C(SkeinCube, M) :=
  {β | ∃ H : C(I × SkeinCube, M), (∀ t, IsTameBall M (H.curry t)) ∧
    (∀ x, H (0, x) = β₀ x) ∧ ∀ x, H (1, x) = β x}

end BallOrientation

section TameCharts

theorem SkeinCube.exists_stretch {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ StrictMono ρ ∧ (∀ t, |t| ≤ 1 / 2 → ρ t = 2 * t) ∧
      ∀ t, |t| ≤ 1 → ∃ y, |y| ≤ 1 ∧ |ρ t - y| ≤ δ := by
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = max (-(1 / 2)) (min t (1 / 2)) := ⟨_, fun _ => rfl⟩
  have hc_lo : ∀ t, -(1 / 2) ≤ c t := fun t => by rw [hc]; exact le_max_left _ _
  have hc_hi : ∀ t, c t ≤ 1 / 2 := fun t => by
    rw [hc]; exact max_le (by norm_num) (min_le_right _ _)
  have hc_mono : ∀ a b, a ≤ b → c a ≤ c b := fun a b hab => by
    rw [hc, hc]; exact max_le_max le_rfl (min_le_min hab le_rfl)
  have hc_id : ∀ t, |t| ≤ 1 / 2 → c t = t := fun t ht => by
    rw [hc, min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  have hc_near : ∀ t, |t| ≤ 1 → |t - c t| ≤ 1 / 2 := fun t ht => by
    have h1 := (abs_le.1 ht).1
    have h2 := (abs_le.1 ht).2
    have h3 : t - 1 / 2 ≤ c t := by
      rw [hc]; exact le_max_of_le_right (le_min (by linarith) (by linarith))
    have h4 : c t ≤ t + 1 / 2 := by
      rw [hc]; exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc_cont : Continuous c := by
    rw [show c = fun t => max (-(1 / 2)) (min t (1 / 2)) from funext hc]
    exact continuous_const.max (continuous_id.min continuous_const)
  refine ⟨fun t => 2 * c t + 2 * ε * (t - c t), ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul hc_cont).add (continuous_const.mul (continuous_id.sub hc_cont))
  · intro a b hab
    have h1 : 0 ≤ (2 - 2 * ε) * (c b - c a) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (hc_mono a b hab.le))
    have h2 : 0 < ε * (b - a) := mul_pos hε0 (sub_pos.2 hab)
    show 2 * c a + 2 * ε * (a - c a) < 2 * c b + 2 * ε * (b - c b)
    nlinarith [h1, h2]
  · intro t ht
    show 2 * c t + 2 * ε * (t - c t) = 2 * t
    rw [hc_id t ht]; ring
  · intro t ht
    refine ⟨2 * c t, abs_le.2 ⟨by linarith [hc_lo t], by linarith [hc_hi t]⟩, ?_⟩
    show |2 * c t + 2 * ε * (t - c t) - 2 * c t| ≤ δ
    rw [show 2 * c t + 2 * ε * (t - c t) - 2 * c t = 2 * ε * (t - c t) by ring, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
    have h5 : 0 ≤ ε * (1 / 2 - |t - c t|) := mul_nonneg hε0.le (sub_nonneg.2 (hc_near t ht))
    nlinarith [h5]

section OrientedChart

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {IM : ModelWithCorners ℝ E₀ H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E₀ = 3)]

theorem SkeinCube.isTameBall_of_mem_orientedCharts (o : ManifoldOrientation IM M)
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o) : IsTameBall M β := by
  obtain ⟨hT2, U, T, hU, hmem, hsm, hinj, -, hβT⟩ := hβ
  have hK : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U := fun p hp =>
    hmem (⟨p.1, hp.1.1, hp.2.1⟩, ⟨p.2.1, hp.1.2.1, hp.2.2.1⟩, ⟨p.2.2, hp.1.2.2, hp.2.2.2⟩)
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc (a := (-1 : ℝ × ℝ × ℝ)) (b := 1)).exists_cthickening_subset_open hU hK
  obtain ⟨ρ,hρc, hρm, hρ2, hρb⟩ := SkeinCube.exists_stretch hδ
  have hsU : ∀ p : SkeinCube, (ρ p.1.1, ρ p.1.2.1, ρ p.1.2.2) ∈ U := fun p => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    obtain ⟨y1, hy1, hd1⟩ := hρb p.1.1 (abs_le.2 ⟨h1, h4⟩)
    obtain ⟨y2, hy2, hd2⟩ := hρb p.1.2.1 (abs_le.2 ⟨h2, h5⟩)
    obtain ⟨y3, hy3, hd3⟩ := hρb p.1.2.2 (abs_le.2 ⟨h3, h6⟩)
    refine hδU (Metric.mem_cthickening_of_dist_le _ (y1, y2, y3) δ _ ?_ ?_)
    · exact ⟨⟨(abs_le.1 hy1).1, (abs_le.1 hy2).1, (abs_le.1 hy3).1⟩,
        (abs_le.1 hy1).2, (abs_le.1 hy2).2, (abs_le.1 hy3).2⟩
    · simp only [Prod.dist_eq, Real.dist_eq]
      exact max_le hd1 (max_le hd2 hd3)
  have hsc : Continuous fun p : SkeinCube => (ρ p.1.1, ρ p.1.2.1, ρ p.1.2.2) :=
    (hρc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((hρc.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (hρc.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hTs : Continuous fun p : SkeinCube => T (ρ p.1.1, ρ p.1.2.1, ρ p.1.2.2) :=
    hsm.continuousOn.comp_continuous hsc hsU
  refine ⟨⟨fun p => T (ρ p.1.1, ρ p.1.2.1, ρ p.1.2.2), hTs⟩, ?_, ?_⟩
  · have := hT2
    refine (hTs.isClosedEmbedding ?_).isEmbedding
    intro p q hpq
    have h := hinj (hsU p) (hsU q) hpq
    exact Subtype.ext (Prod.ext (hρm.injective (congrArg Prod.fst h))
      (Prod.ext (hρm.injective (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h))
        (hρm.injective (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h))))
  · refine ContinuousMap.ext fun p => ?_
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    have hb : β p = T (p.1.1, p.1.2.1, p.1.2.2) :=
      hβT (⟨p.1.1, h1, h4⟩, ⟨p.1.2.1, h2, h5⟩, ⟨p.1.2.2, h3, h6⟩)
    have e : ∀ t : ℝ, |t| ≤ 1 → ρ ((1 / 2 : ℝ) * t) = t := fun t ht => by
      rw [hρ2 ((1 / 2 : ℝ) * t)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)]
      ring
    have key : T (ρ ((1 / 2 : ℝ) * p.1.1), ρ ((1 / 2 : ℝ) * p.1.2.1), ρ ((1 / 2 : ℝ) * p.1.2.2)) =
        T (p.1.1, p.1.2.1, p.1.2.2) := by
      rw [e p.1.1 (abs_le.2 ⟨h1, h4⟩), e p.1.2.1 (abs_le.2 ⟨h2, h5⟩),
        e p.1.2.2 (abs_le.2 ⟨h3, h6⟩)]
    exact hb.trans key.symm

end OrientedChart

section ExistsOrientedChart

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

theorem SkeinCube.norm_le_one_of_mem_cube (v : ℝ × ℝ × ℝ)
    (hv : v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1) : ‖v‖ ≤ 1 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := hv
  rw [Prod.norm_def, Prod.norm_def]
  simp only [max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩

theorem SkeinCube.orientedCharts_nonempty [T2Space M] [Nonempty M]
    (o : ManifoldOrientation IM M) :
    (SkeinCube.orientedCharts o).Nonempty := by
  classical
  obtain ⟨sb, hsb⟩ : ∃ sb : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      Canon.Skein.StandardBall.orientation = sb.orientation := ⟨_, rfl⟩
  obtain ⟨x₁⟩ := ‹Nonempty M›
  have h3 : Module.finrank ℝ E = 3 := Fact.out
  have hV := o.eventually_det_pos x₁
  have hS : (extChartAt IM x₁).target ∩ (extChartAt IM x₁).symm ⁻¹'
      {y | ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun y →
        0 < b.det fun i ↦ mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) y (b' i)}
      ∈ 𝓝[range IM] (extChartAt IM x₁ x₁) := by
    apply Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₁)
    apply mem_nhdsWithin_of_mem_nhds
    have hc : ContinuousAt (extChartAt IM x₁).symm (extChartAt IM x₁ x₁) :=
      continuousAt_extChartAt_symm x₁
    apply hc.preimage_mem_nhds
    rw [extChartAt_to_inv]
    exact hV
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.mp hS
  have hcl : extChartAt IM x₁ x₁ ∈ closure (interior (range IM)) :=
    IM.range_subset_closure_interior (mem_range_self _)
  obtain ⟨w₀, hw₀O, hw₀I⟩ := mem_closure_iff.mp hcl O hO hxO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.inter isOpen_interior) w₀ ⟨hw₀O, hw₀I⟩
  have : Nonempty (Fin (Module.finrank ℝ E)) := by rw [h3]; infer_instance
  let b₁ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (Module.finBasis ℝ E).adjustToOrientation (o.toFun x₁)
  have hb₁ : b₁.orientation = o.toFun x₁ := Module.Basis.orientation_adjustToOrientation _ _
  let τ : Fin 3 ≃ Fin (Module.finrank ℝ E) := (finCongr h3).symm
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] E := (sb.equiv b₁ τ).toContinuousLinearEquiv
  have hL : ∀ i, L (sb i) = b₁ (τ i) := fun i => Module.Basis.equiv_apply _ _ _ _
  set ε : ℝ := r / (‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ + 1) with hε
  have hεpos : 0 < ε := by positivity
  let A : ℝ × ℝ × ℝ → E := fun p => w₀ + ε • L p
  have hAcont : Continuous A := by fun_prop
  let U : Set (ℝ × ℝ × ℝ) := A ⁻¹' ball w₀ r
  have hUopen : IsOpen U := isOpen_ball.preimage hAcont
  let T : ℝ × ℝ × ℝ → M := fun p => (extChartAt IM x₁).symm (A p)
  have hcube : ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 → v ∈ U := by
    intro v hv
    change w₀ + ε • L v ∈ ball w₀ r
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
    have h1 : ‖L v‖ ≤ ‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ * 1 :=
      ((L : (ℝ × ℝ × ℝ) →L[ℝ] E).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have h2 : ε * (‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ + 1) = r := by
      rw [hε]; field_simp
    nlinarith [norm_nonneg (L : (ℝ × ℝ × ℝ) →L[ℝ] E), norm_nonneg (L v)]
  have hU : ∀ p ∈ U, A p ∈ (extChartAt IM x₁).target ∧ A p ∈ interior (range IM) ∧
      ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun (T p) →
        0 < b.det fun i ↦ mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) (T p) (b' i) := by
    intro p hp
    have h1 := hball hp
    have h2 := hOS ⟨h1.1, interior_subset h1.2⟩
    exact ⟨h2.1, h1.2, h2.2⟩
  have hTsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ T U := by
    refine (contMDiffOn_extChartAt_symm x₁).comp (?_ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ A U)
      (fun p hp => (hU p hp).1)
    rw [contMDiffOn_iff_contDiffOn]
    fun_prop
  have hTinj : InjOn T U := by
    intro p hp p' hp' hpp'
    have h1 : A p = A p' := (extChartAt IM x₁).symm.injOn (hU p hp).1 (hU p' hp').1 hpp'
    have h2 : ε • L p = ε • L p' := add_left_cancel h1
    exact L.injective (smul_right_injective E hεpos.ne' h2)
  have hder : ∀ p ∈ U, ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E) = fderiv ℝ (fun y ↦ extChartAt IM (T p) (T y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          (o.toFun (T p)) := by
    intro p hp
    obtain ⟨hApt, hApi, hor⟩ := hU p hp
    set z := T p with hz
    have hzs : z ∈ (extChartAt IM x₁).source := (extChartAt IM x₁).map_target hApt
    have hzc : z ∈ (chartAt H x₁).source := by rwa [extChartAt_source] at hzs
    have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hmd : MDifferentiableAt IM 𝓘(ℝ, E) (extChartAt IM x₁) z :=
      mdifferentiableAt_extChartAt hzc
    let D : E →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) z
    have hD : HasFDerivWithinAt (fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) D
        (range IM) (extChartAt IM z z) := hmd.hasMFDerivAt.2
    let g : ℝ × ℝ × ℝ → E := fun y ↦ extChartAt IM z (T y)
    have hTp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ T p :=
      hTsmooth.contMDiffAt (hUopen.mem_nhds hp)
    have hgs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ g p :=
      ContMDiffAt.comp p (contMDiffAt_extChartAt (x := z)) hTp
    have hgd : DifferentiableAt ℝ g p :=
      (contMDiffAt_iff_contDiffAt.mp hgs).differentiableAt (by simp)
    have hG := hgd.hasFDerivAt
    have hcomp : HasFDerivAt ((fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) ∘ g)
        (D ∘L fderiv ℝ g p) p :=
      HasFDerivWithinAt.comp_hasFDerivAt p hD hG
        (Filter.Eventually.of_forall fun y => mem_range_self _)
    have heq : A =ᶠ[𝓝 p] (fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) ∘ g := by
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ U := hUopen.mem_nhds hp
      have h2 : ∀ᶠ y in 𝓝 p, T y ∈ (extChartAt IM z).source :=
        hTp.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z)
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [Function.comp_apply, g]
      rw [(extChartAt IM z).left_inv hy2]
      exact ((extChartAt IM x₁).right_inv (hU y hy1).1).symm
    have hA : HasFDerivAt A (ε • (L : (ℝ × ℝ × ℝ) →L[ℝ] E)) p :=
      ((L : (ℝ × ℝ × ℝ) →L[ℝ] E).hasFDerivAt.const_smul ε).const_add w₀
    have hDG : D ∘L fderiv ℝ g p = ε • (L : (ℝ × ℝ × ℝ) →L[ℝ] E) :=
      (hcomp.congr_of_eventuallyEq heq).unique hA
    have hDG' : ∀ v, D (fderiv ℝ g p v) = ε • L v := fun v => by
      have := congrArg (fun f : (ℝ × ℝ × ℝ) →L[ℝ] E => f v) hDG
      simpa using this
    have hGinj : Function.Injective (fderiv ℝ g p) := by
      intro v v' hvv'
      have h1 : ε • L v = ε • L v' := by rw [← hDG', ← hDG', hvv']
      exact L.injective (smul_right_injective E hεpos.ne' h1)
    have hfr : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by
      rw [h3]; simp
    let el : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E :=
      LinearMap.linearEquivOfInjective (fderiv ℝ g p : (ℝ × ℝ × ℝ) →ₗ[ℝ] E) hGinj hfr
    let e : (ℝ × ℝ × ℝ) ≃L[ℝ] E := el.toContinuousLinearEquiv
    have he : ∀ v, e v = fderiv ℝ g p v := fun v => rfl
    have hDsurj : Function.Surjective D := by
      intro w
      obtain ⟨v, hv⟩ := L.surjective (ε⁻¹ • w)
      refine ⟨fderiv ℝ g p v, ?_⟩
      rw [hDG', hv, smul_inv_smul₀ hεpos.ne']
    have hDinj : Function.Injective D :=
      (LinearMap.injective_iff_surjective (f := (D : E →ₗ[ℝ] E))).mpr hDsurj
    let Dl : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) ⟨hDinj, hDsurj⟩
    let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := (sb.map el).reindex τ
    have hb' : ∀ j, D (b' j) = ε • b₁ j := by
      intro j
      simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply]
      change D (fderiv ℝ g p (sb (τ.symm j))) = _
      rw [hDG', hL, Equiv.apply_symm_apply]
    have hb'or : b'.orientation = o.toFun z := by
      let c := b'.adjustToOrientation (o.toFun z)
      have hc : c.orientation = o.toFun z := Module.Basis.orientation_adjustToOrientation _ _
      have hpos := hor b₁ c hb₁ hc
      have h1 : (c.map Dl).orientation = b₁.orientation := by
        symm
        rw [Module.Basis.orientation_eq_iff_det_pos]
        exact hpos
      have h2 : (b'.map Dl).orientation = b₁.orientation := by
        symm
        rw [Module.Basis.orientation_eq_iff_det_pos]
        have : (⇑(b'.map Dl) : Fin (Module.finrank ℝ E) → E) = fun j => ε • b₁ j := by
          funext j
          rw [Module.Basis.map_apply]
          exact hb' j
        rw [this, AlternatingMap.map_smul_univ, Module.Basis.det_self]
        simp only [Finset.prod_const, smul_eq_mul, mul_one]
        positivity
      rw [Module.Basis.orientation_map] at h1 h2
      rw [hc] at h1
      exact (Orientation.map _ Dl).injective (h2.trans h1.symm)
    refine ⟨e, ?_, ?_⟩
    · exact ContinuousLinearMap.ext he
    · rw [hsb, ← hb'or, ← Module.Basis.orientation_map,
        ← Module.Basis.orientation_reindex]
      congr 1
      ext i
      simp only [b', τ, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_symm]
      rfl
  let β : C(SkeinCube, M) := ⟨fun q => T q.1,
    hTsmooth.continuousOn.comp_continuous continuous_subtype_val
      (fun q => hcube _ (SkeinCube.norm_le_one_of_mem_cube _ q.2))⟩
  refine ⟨β, ‹T2Space M›, U, T, hUopen, ?_, hTsmooth, hTinj, hder, fun q => rfl⟩
  intro q
  exact hcube _ (SkeinCube.norm_le_one_of_mem_cube _ (SkeinCube.ofStandardBall q).2)

end ExistsOrientedChart

variable {M : Type*} [TopologicalSpace M]

theorem SkeinCube.mem_isotopicBalls_self {β : C(SkeinCube, M)} (h : IsTameBall M β) :
    β ∈ isotopicBalls M β :=
  ⟨β.comp ⟨Prod.snd, continuous_snd⟩, fun t => by
    rw [show (β.comp (⟨Prod.snd, continuous_snd⟩ : C(I × SkeinCube, SkeinCube))).curry t = β from
      ContinuousMap.ext fun _ => rfl]
    exact h, fun _ => rfl, fun _ => rfl⟩

theorem SkeinCube.comp_mem_isotopicBalls {N : Type*} [TopologicalSpace N] (e : C(M, N))
    (he : Topology.IsEmbedding e) {β₀ β : C(SkeinCube, M)} (h : β ∈ isotopicBalls M β₀) :
    e.comp β ∈ isotopicBalls N (e.comp β₀) := by
  obtain ⟨K, hK, h0, h1⟩ := h
  refine ⟨e.comp K, fun t => ?_, fun x => congrArg e (h0 x), fun x => congrArg e (h1 x)⟩
  obtain ⟨T, hT, hTe⟩ := hK t
  refine ⟨e.comp T, he.comp hT, ?_⟩
  rw [show (e.comp K).curry t = e.comp (K.curry t) from ContinuousMap.ext fun _ => rfl, hTe]
  exact ContinuousMap.ext fun _ => rfl

theorem SkeinCube.isotopicBalls_trans {β₀ β₁ β₂ : C(SkeinCube, M)}
    (h₁ : β₁ ∈ isotopicBalls M β₀) (h₂ : β₂ ∈ isotopicBalls M β₁) : β₂ ∈ isotopicBalls M β₀ := by
  obtain ⟨K₁, t₁, a₁, b₁⟩ := h₁
  obtain ⟨K₂, t₂, a₂, b₂⟩ := h₂
  obtain ⟨G₁, hG₁⟩ : ∃ G : ContinuousMap.Homotopy β₀ β₁, ∀ x, G x = K₁ x :=
    ⟨⟨K₁, a₁, b₁⟩, fun _ => rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G : ContinuousMap.Homotopy β₁ β₂, ∀ x, G x = K₂ x :=
    ⟨⟨K₂, a₂, b₂⟩, fun _ => rfl⟩
  refine ⟨(G₁.trans G₂).toContinuousMap, fun t => ?_, fun x => (G₁.trans G₂).map_zero_left x,
    fun x => (G₁.trans G₂).map_one_left x⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · obtain ⟨s, hs⟩ : ∃ s : I, ∀ x, (G₁.trans G₂) (t, x) = K₁ (s, x) :=
      ⟨⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩, fun x => by
        rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs with h
        · exact hG₁ _
        · exact absurd ht h⟩
    rw [show (G₁.trans G₂).toContinuousMap.curry t = K₁.curry s from
      ContinuousMap.ext fun x => hs x]
    exact t₁ s
  · obtain ⟨s, hs⟩ : ∃ s : I, ∀ x, (G₁.trans G₂) (t, x) = K₂ (s, x) :=
      ⟨⟨2 * (t : ℝ) - 1, by linarith [not_le.1 ht], by linarith [t.2.2]⟩, fun x => by
        rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs with h
        · exact absurd h ht
        · exact hG₂ _⟩
    rw [show (G₁.trans G₂).toContinuousMap.curry t = K₂.curry s from
      ContinuousMap.ext fun x => hs x]
    exact t₂ s

end TameCharts

/-- A **framed link** in a space `M`, given by closed tubes.  The data are a finite index type
`ι` of components and, for each component, a continuous map of the solid torus
`S¹ × [0,1] × [0,1]` into `M`; together these maps are injective on `ι × (S¹ × [0,1] × [0,1])`, so
each tube is injective and the tubes of different components are disjoint.  The annulus of a
component is the band `S¹ × [1/4, 3/4] × {1/2}` in the middle of its tube (`FramedLink.ribbon`),
and its core is the circle `S¹ × {1/2} × {1/2}` (`FramedLink.core`).  Nothing is oriented.  The
empty family is the empty framed link (`FramedLink.empty`), and isotopy of framed links
(`FramedLink.Isotopic`) compares the unions of the annuli.

In a Hausdorff space the tubes and the annuli are closed embeddings.  In a manifold of dimension
three, with or without boundary, the annuli lie in the interior of the manifold, by invariance of
domain, and the tube of a component is a collar of its annulus on both sides.

See more: przytycki-sikora p.3
See more: bullock-characters p.2
Convention: the annuli of a framed link are the bands `1/4 ≤ s ≤ 3/4` at height `1/2` of disjoint closed tubes `S¹ × I × I`, `I` the unit interval; isotopy sees only the annuli. In a Hausdorff 3-manifold injectivity makes them embedded, tame and interior (invariance of domain); other spaces are a default.
-/
structure FramedLink (M : Type*) [TopologicalSpace M] where
  ι : Type
  [fintype : Fintype ι]
  toFun : ι → C(Circle × I × I, M)
  injective : Function.Injective fun p : ι × (Circle × I × I) => toFun p.1 p.2

attribute [instance] FramedLink.fintype

namespace FramedLink

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def band (s : I) : I :=
  ⟨(1 + 2 * (s : ℝ)) / 4, by linarith [s.2.1], by linarith [s.2.2]⟩

def ribbon (L : FramedLink M) : Set M :=
  {x | ∃ k θ s, L.toFun k (θ, band s, ⟨1 / 2, by norm_num, by norm_num⟩) = x}

def ribbonMap (L : FramedLink M) (x : L.ι × Circle × I) : M :=
  L.toFun x.1 (x.2.1, band x.2.2, ⟨1 / 2, by norm_num, by norm_num⟩)

def arcBand (L : FramedLink M) (k : L.ι) (a ℓ : ℝ) : Set (L.ι × Circle × I) :=
  {x | x.1 = k ∧ x.2.1 ∈ Circle.exp '' Icc a (a + ℓ)}

def arcFibre (L : FramedLink M) (k : L.ι) (θ : ℝ) : Set (L.ι × Circle × I) :=
  {x | x.1 = k ∧ x.2.1 = Circle.exp θ}

def bands (L : FramedLink M) :
    Set (Set (L.ι × Circle × I) × Set (L.ι × Circle × I) × Set (L.ι × Circle × I)) :=
  {b | ∃ (k : L.ι) (a ℓ : ℝ), 0 < ℓ ∧ ℓ < 2 * Real.pi ∧
    b = (L.arcBand k a ℓ, L.arcFibre k a, L.arcFibre k (a + ℓ))}

/-- The core circle of the component `k`: the middle curve of its band.

Convention: the part of the skein module of links defined here is the link underlying a framed link alone: the middle circle of the band of one component, a parametrised knot; no orientation class, module or relation is defined by it. -/
def core (L : FramedLink M) (k : L.ι) : C(Circle, M) :=
  (L.toFun k).comp ⟨fun θ =>
    (θ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩

/-- The union of the cores of a framed link.

Convention: the part of the skein module of links defined here is the link underlying a framed link alone, as a subset: the union of the middle circles of its bands; no orientation, module or relation is defined by it. -/
def coreSet (L : FramedLink M) : Set M := {x | ∃ k θ, L.core k θ = x}

def Isotopic (L L' : FramedLink M) : Prop :=
  ∃ φ : C(M, M), (ContinuousMap.id M).HomotopicWith φ (fun f => ∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧
    φ '' L.ribbon = L'.ribbon

def empty (M : Type*) [TopologicalSpace M] : FramedLink M where
  ι := Empty
  toFun := Empty.elim
  injective p _ _ := p.1.elim

def parallelCopy (n : ℕ) (j : Fin n) : C(Circle × I × I, Circle × I × I) where
  toFun x := (x.1, ⟨((n : ℝ) - 1 + 2 * (j : ℕ) + (x.2.1 : ℝ)) / (4 * n - 3), by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hd : (0 : ℝ) < 4 * n - 3 := by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    exact ⟨div_nonneg (by linarith [x.2.1.2.1, Nat.cast_nonneg (α := ℝ) (j : ℕ)]) hd.le,
      (div_le_one hd).2 (by linarith [x.2.1.2.2])⟩⟩, x.2.2)
  continuous_toFun := continuous_fst.prodMk
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (continuous_snd.comp continuous_snd))

def cable (L : FramedLink M) (i : L.ι → ℕ) : FramedLink M where
  ι := Σ k, Fin (i k)
  toFun a := (L.toFun a.1).comp (parallelCopy (i a.1) a.2)
  injective := by
    rintro ⟨⟨k, j⟩, θ, s, u⟩ ⟨⟨k', j'⟩, θ', s', u'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj (@L.injective (k, _) (k', _) h)
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    have hd : (4 * (i k : ℝ) - 3) ≠ 0 := by
      have : ((j : ℕ) : ℝ) + 1 ≤ i k := by exact_mod_cast j.2
      linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have h' := (div_left_inj' hd).1 (congrArg Subtype.val h)
    dsimp only at h'
    have hj : j = j' := by
      refine Fin.ext (le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_))
      · have : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
        linarith [s.2.1, s'.2.2]
      · have : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast hlt
        linarith [s.2.2, s'.2.1]
    subst hj
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl

end FramedLink

abbrev FramedLinkClass (M : Type*) [TopologicalSpace M] : Type _ :=
  Quot (FramedLink.Isotopic (M := M))

namespace Kauffman

def crossingRibbon : Set SkeinCube :=
  {p | (|p.1.2.1 - p.1.1 / 2| ≤ 1 / 8 ∧ p.1.2.2 = (1 - |p.1.1|) / 2) ∨
    (|p.1.2.1 + p.1.1 / 2| ≤ 1 / 8 ∧ p.1.2.2 = -((1 - |p.1.1|) / 2))}

def aSmoothingRibbon : Set SkeinCube :=
  {p | p.1.2.2 = 0 ∧ 3 / 8 ≤ |p.1.1| ∧ |p.1.2.1| ≤ 5 / 8 ∧ ¬(5 / 8 < |p.1.1| ∧ |p.1.2.1| < 3 / 8)}

def bSmoothingRibbon : Set SkeinCube :=
  {p | p.1.2.2 = 0 ∧ (|p.1.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.1.2.1 + 1 / 2| ≤ 1 / 8)}

/-- The cores of the two strands of a crossing in the model ball, seen along the third axis: the
strand of slope `1 / 2` lies over the strand of slope `-1 / 2`.

Convention: the part of `K_A(T)` defined here is the picture of a crossing in its skein relation, the middle curves of the bands, drawn in the model ball `SkeinCube`. -/
def crossingCore : Set SkeinCube :=
  {p | (p.1.2.1 = p.1.1 / 2 ∧ p.1.2.2 = (1 - |p.1.1|) / 2) ∨
    (p.1.2.1 = -(p.1.1 / 2) ∧ p.1.2.2 = -((1 - |p.1.1|) / 2))}

/-- The cores of the A-smoothing of the crossing `Kauffman.crossingCore`: two vertical arcs, joined
horizontally to the same four ends.

Convention: the part of `K_A(T)` defined here is the picture of weight `A` in its skein relation, the middle curves of the bands, drawn in the model ball `SkeinCube`. -/
def aSmoothingCore : Set SkeinCube :=
  {p | p.1.2.2 = 0 ∧
    ((|p.1.1| = 1 / 2 ∧ |p.1.2.1| ≤ 1 / 2) ∨ (1 / 2 ≤ |p.1.1| ∧ |p.1.2.1| = 1 / 2))}

/-- The cores of the B-smoothing of the crossing `Kauffman.crossingCore`: two horizontal segments
through the same four ends.

Convention: the part of `K_A(T)` defined here is the picture of weight `A⁻¹` in its skein relation, the middle curves of the bands, drawn in the model ball `SkeinCube`. -/
def bSmoothingCore : Set SkeinCube := {p | p.1.2.2 = 0 ∧ |p.1.2.1| = 1 / 2}

def unknotRibbon : Set SkeinCube :=
  {p | p.1.2.2 = 0 ∧ 1 / 16 ≤ p.1.1 ^ 2 + p.1.2.1 ^ 2 ∧ p.1.1 ^ 2 + p.1.2.1 ^ 2 ≤ 1 / 4}

def endSeg (s y₀ : ℝ) : Set SkeinCube :=
  {p | p.1.1 = s ∧ |p.1.2.1 - y₀| ≤ 1 / 8 ∧ p.1.2.2 = 0}

def endSW : Set SkeinCube := endSeg (-1) (-1 / 2)

def endNW : Set SkeinCube := endSeg (-1) (1 / 2)

def endSE : Set SkeinCube := endSeg 1 (-1 / 2)

def endNE : Set SkeinCube := endSeg 1 (1 / 2)

def overStrip : Set SkeinCube :=
  {p | |p.1.2.1 - p.1.1 / 2| ≤ 1 / 8 ∧ p.1.2.2 = (1 - |p.1.1|) / 2}

def underStrip : Set SkeinCube :=
  {p | |p.1.2.1 + p.1.1 / 2| ≤ 1 / 8 ∧ p.1.2.2 = -((1 - |p.1.1|) / 2)}

def leftCap : Set SkeinCube := aSmoothingRibbon ∩ {p | p.1.1 ≤ 0}

def rightCap : Set SkeinCube := aSmoothingRibbon ∩ {p | 0 ≤ p.1.1}

def bottomBand : Set SkeinCube := {p | p.1.2.2 = 0 ∧ |p.1.2.1 + 1 / 2| ≤ 1 / 8}

def topBand : Set SkeinCube := {p | p.1.2.2 = 0 ∧ |p.1.2.1 - 1 / 2| ≤ 1 / 8}

section FibreClause

variable {M : Type*} [TopologicalSpace M] {P P₀ P₁ : Type*}

def BandOnto (ρ : P → M) (β : C(SkeinCube, M)) (b : Set P × Set P × Set P)
    (S E E' : Set SkeinCube) : Prop :=
  ρ '' b.1 = β '' S ∧
    ((ρ '' b.2.1 = β '' E ∧ ρ '' b.2.2 = β '' E') ∨ (ρ '' b.2.1 = β '' E' ∧ ρ '' b.2.2 = β '' E))

def FibreClause (ρ : P → M) (bands : Set (Set P × Set P × Set P)) (β : C(SkeinCube, M))
    (S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube) : Prop :=
  ∃ b₁ ∈ bands, ∃ b₂ ∈ bands, Disjoint b₁.1 b₂.1 ∧ ρ ⁻¹' range β = b₁.1 ∪ b₂.1 ∧
    BandOnto ρ β b₁ S₁ E₁ E₁' ∧ BandOnto ρ β b₂ S₂ E₂ E₂'

def IsFibredRibbonTriple (ρ : P → M) (bands : Set (Set P × Set P × Set P))
    (ρ₀ : P₀ → M) (bands₀ : Set (Set P₀ × Set P₀ × Set P₀))
    (ρ₁ : P₁ → M) (bands₁ : Set (Set P₁ × Set P₁ × Set P₁)) (β : C(SkeinCube, M)) : Prop :=
  FibreClause ρ bands β overStrip endSW endNE underStrip endNW endSE ∧
    FibreClause ρ₀ bands₀ β leftCap endSW endNW rightCap endSE endNE ∧
    FibreClause ρ₁ bands₁ β bottomBand endSW endSE topBand endNW endNE

def IsFibredTriple (β : C(SkeinCube, M)) (L L₀ L₁ : FramedLink M) : Prop :=
  IsFibredRibbonTriple L.ribbonMap L.bands L₀.ribbonMap L₀.bands L₁.ribbonMap L₁.bands β

end FibreClause

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation IM M)

def skeinRelations : Set (FramedLinkClass M →₀ ℤ[T;T⁻¹]) :=
  {x | ∃ β ∈ SkeinCube.orientedCharts o, ∃ L L₀ L₁ : FramedLink M,
    L₀.ribbon \ range β = L.ribbon \ range β ∧
    L₁.ribbon \ range β = L.ribbon \ range β ∧ β ⁻¹' L.ribbon = crossingRibbon ∧
    β ⁻¹' L₀.ribbon = aSmoothingRibbon ∧ β ⁻¹' L₁.ribbon = bSmoothingRibbon ∧
    IsFibredTriple β L L₀ L₁ ∧
    x = .single (Quot.mk _ L) 1 - .single (Quot.mk _ L₀) (T 1) -
      .single (Quot.mk _ L₁) (T (-1))} ∪
  {x | ∃ β ∈ SkeinCube.orientedCharts o, ∃ L L' : FramedLink M, Disjoint (range β) L.ribbon ∧
    L'.ribbon = L.ribbon ∪ β '' unknotRibbon ∧
    x = .single (Quot.mk _ L') 1 + .single (Quot.mk _ L) (T 2 + T (-2))}

abbrev laurentSkeinModule : Type _ :=
  (FramedLinkClass M →₀ ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹] (skeinRelations M o)

def skeinClass (L : FramedLink M) : laurentSkeinModule M o :=
  Submodule.Quotient.mk (.single (Quot.mk _ L) 1)

end Kauffman

/-- The standard ball of `ℝ³`: the inclusion of the model ball.

Convention: the part of the multi-bracket defined here is the standard ball of `ℝ³` alone, whose chart fixes the orientation for which the bracket is taken; the bracket itself is `Kauffman.multiBracket`. -/
def euclideanChart : C(SkeinCube, ℝ × ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The open solid torus `S¹ × ℝ²`.

Convention: the part of `K_A(T)` defined here is the space `T` alone, in its open form `S¹ × ℝ²`, circle factor first, the interior of `D² × S¹`: framed links and their isotopies avoid the boundary, so the skein module is the same; the core is `SolidTorus.core`. -/
abbrev SolidTorus : Type := Circle × ℝ × ℝ

namespace SolidTorus

abbrev model : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ × ℝ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (ℝ × ℝ)) :=
  (𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)

instance fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ × ℝ) = 3) :=
  ⟨by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
    Module.finrank_self, Nat.reduceAdd]⟩

def chart : C(SkeinCube, SolidTorus) :=
  ⟨fun p => (Circle.exp (p.1.1 / 4), p.1.2.1, p.1.2.2), by fun_prop⟩

def core : FramedLink SolidTorus where
  ι := Unit
  toFun _ := ⟨fun x => (x.1, (x.2.1 : ℝ) - 1 / 4, ((x.2.2 : ℝ) - 1 / 2) / 4), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨hs, hu⟩ := Prod.mk.inj h
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rfl

/-- The standard orientation-preserving embedding of the solid torus in `ℝ³`, around the `z`-axis.

Convention: the part of the multi-bracket defined here is the standard unknotted embedding of the solid torus `T` in `ℝ³` alone, through which the core becomes the unknot; it preserves orientation, and the bracket and its values are `Kauffman.multiBracket`. -/
def toEuclidean : C(SolidTorus, ℝ × ℝ × ℝ) :=
  ⟨fun p => (Real.exp p.2.1 * (p.1 : ℂ).re, Real.exp p.2.1 * (p.1 : ℂ).im, -p.2.2), by fun_prop⟩

end SolidTorus

namespace Kauffman

def solidTorusSkeinMap (o : ManifoldOrientation SolidTorus.model SolidTorus) :
    Polynomial ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] laurentSkeinModule SolidTorus o :=
  (Polynomial.basisMonomials _).constr ℤ[T;T⁻¹] fun i =>
    skeinClass _ _ (SolidTorus.core.cable fun _ => i)

def bracket (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :
    laurentSkeinModule (ℝ × ℝ × ℝ) o →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := by
  classical
  exact if h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty _)))
    then (LinearEquiv.ofBijective _ h).symm.toLinearMap else 0

def multiBracketSkein (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (L : FramedLink (ℝ × ℝ × ℝ)) :
    (⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] laurentSkeinModule (ℝ × ℝ × ℝ) o :=
  (Basis.piTensorProduct fun _ => Polynomial.basisMonomials _).constr ℤ[T;T⁻¹] fun i =>
    skeinClass _ _ (L.cable i)

def multiBracket (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (L : FramedLink (ℝ × ℝ × ℝ)) :
    (⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  bracket o ∘ₗ multiBracketSkein o L

end Kauffman

/-- The unknot with framing `0`: the image of the core of the solid torus in `ℝ³`.

Convention: the part of the multi-bracket defined here is the framed link of its first example alone: the round unknot with the planar annulus as band, of framing `0`; its colourings are evaluated by `Kauffman.unknotBracket`. -/
def FramedLink.unknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun k := SolidTorus.toEuclidean.comp (SolidTorus.core.toFun k)
  injective := by
    suffices hinj : Function.Injective SolidTorus.toEuclidean from fun a b h =>
      SolidTorus.core.injective
        (@hinj (SolidTorus.core.toFun a.1 a.2) (SolidTorus.core.toFun b.1 b.2) h)
    rintro ⟨θ, a, b⟩ ⟨θ', a', b'⟩ h
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    have hre : ((Real.exp a : ℂ) * θ).re = ((Real.exp a' : ℂ) * θ').re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact h1
    have him : ((Real.exp a : ℂ) * θ).im = ((Real.exp a' : ℂ) * θ').im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact h2
    have hc := Complex.ext hre him
    have hn := congrArg norm hc
    simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one] at hn
    obtain rfl := Real.exp_injective hn
    obtain rfl : θ = θ' :=
      Circle.ext (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos a).ne') hc)
    obtain rfl : b = b' := neg_inj.1 h3
    rfl

def Kauffman.unknotBracket (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (P : Polynomial ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  Kauffman.multiBracket o FramedLink.unknot (⨂ₜ[ℤ[T;T⁻¹]] _, P)

/-- `n` is the framing number of the component `k`: the linking number of the two edges of its
band.

Convention: the part of `J_{L,i+1}` defined here is the exponent `w_k` of its framing factor: for the blackboard framing of a diagram the self-crossing sign sum of the `k`-th component is the linking number of the two edges of its band, which is `n` here; no diagram is used. -/
def FramedLink.IsFramingNumber (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι) (n : ℤ) : Prop :=
  ∃ b : KnottedBand, b.IsSelfLinkingNumber n ∧
    (fun p : Circle × ℝ => (b.toFun p 0, b.toFun p 1, b.toFun p 2)) '' (univ ×ˢ Icc 0 1) =
      range fun p : Circle × I => L.ribbonMap (k, p)

def FramedLink.framedColoredJones (L : FramedLink (ℝ × ℝ × ℝ))
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (i : L.ι → ℤ) : ℤ[T;T⁻¹] :=
  ((∑ k, (i k - 1)).negOnePow : ℤ) •
    Kauffman.multiBracket o L (⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i k - 1))

def FramedLink.coloredJones (L : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
      euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (i : L.ι → ℤ) : ℤ[T;T⁻¹] :=
  (((∑ k, (i k - 1) * fr.1 k).negOnePow : ℤ) • T (-∑ k, (i k ^ 2 - 1) * fr.1 k)) *
    L.framedColoredJones o.1 i

def FramedLink.coloredJonesUniform (L : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
      euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (n : ℤ) : ℤ[T;T⁻¹] :=
  L.coloredJones o fr fun _ => n
