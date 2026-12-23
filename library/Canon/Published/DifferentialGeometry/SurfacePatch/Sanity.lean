/-
Tests for regular surface patches.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published.DifferentialGeometry.SurfacePatch
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Tests for regular surface patches

Graphs of smooth functions, the plane and the upper hemisphere have their usual patches. The vertex
of a cone has none, a parametrisation that stops at a point is none, and neither is an injective
immersion that comes back to one of its points. Two patches of one set differ by a smooth change of
parameters.
-/

namespace Published.DifferentialGeometry.SurfacePatchTests

open Set Function Topology
open scoped ContDiff Manifold

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projection of space to the plane of the first two coordinates. -/
noncomputable def shadow : Space →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- The coordinates of the projection. -/
theorem shadow_apply (p : Space) : shadow p = !₂[p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

/-- A map of the plane to space with smooth coordinates is smooth. -/
theorem contDiffOn_space {U : Set Plane} {f g h : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun u => !₂[f u, g u, h u]) U := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  exacts [hf, hg, hh]

/-- **Graphs.** If a set `S` meets the open set `V` in the graph of a smooth function on the open
set `U` of the plane, the usual parametrisation of the graph is a patch of `S`. -/
theorem isRegularSurfacePatch_graph {S V : Set Space} {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f U)
    (hS : S ∩ V = {p | shadow p ∈ U ∧ p 2 = f (shadow p)}) :
    IsRegularSurfacePatch S U fun u => !₂[u 0, u 1, f u] := by
  have hx : ContDiffOn ℝ ∞ (fun u : Plane => !₂[u 0, u 1, f u]) U :=
    contDiffOn_space (by fun_prop) (by fun_prop) hf
  have hs : ∀ u : Plane, shadow !₂[u 0, u 1, f u] = u := fun u => by
    rw [shadow_apply]
    ext i
    fin_cases i <;> rfl
  refine ⟨by simp, hU, ⟨V, hV, ?_⟩, ?_, hx, ?_⟩
  · rw [hS]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hs u).symm ▸ hu, by rw [hs]; rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨shadow p, h1, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact h2.symm
  · refine IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.1 hx.continuousOn)
      shadow.continuous ?_
    have : shadow ∘ (fun q : U => !₂[(q : Plane) 0, (q : Plane) 1, f q]) = Subtype.val :=
      funext fun q => hs q
    rw [this]
    exact IsEmbedding.subtypeVal
  · intro q hq v w hvw
    have hd : HasFDerivAt (fun u : Plane => !₂[u 0, u 1, f u])
        (fderiv ℝ (fun u : Plane => !₂[u 0, u 1, f u]) q) q :=
      ((hx.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h1 := shadow.hasFDerivAt.comp q hd
    have h2 : shadow ∘ (fun u : Plane => !₂[u 0, u 1, f u]) = id := funext hs
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id q)
    have h4 := congrArg shadow hvw
    simpa using (DFunLike.congr_fun h3 v).symm.trans (h4.trans (DFunLike.congr_fun h3 w))

/-- **The unit sphere.** The upper hemisphere, as the graph of `√(1 - u² - v²)` over the open unit
disc, is a patch of the unit sphere. -/
theorem isRegularSurfacePatch_hemisphere :
    IsRegularSurfacePatch (Metric.sphere (0 : Space) 1) (Metric.ball (0 : Plane) 1)
      fun u => !₂[u 0, u 1, √(1 - u 0 ^ 2 - u 1 ^ 2)] := by
  have hball : ∀ u : Plane, u ∈ Metric.ball (0 : Plane) 1 ↔ 0 < 1 - u 0 ^ 2 - u 1 ^ 2 := fun u => by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg u), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> linarith
  have hsphere : ∀ p : Space, p ∈ Metric.sphere (0 : Space) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 :=
    fun p => by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
  refine isRegularSurfacePatch_graph (V := {p | 0 < p 2}) Metric.isOpen_ball
    (isOpen_lt continuous_const (by fun_prop)) ?_ ?_
  · refine ContDiffOn.sqrt (by fun_prop) fun u hu => ((hball u).1 hu).ne'
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, hsphere, hball, shadow_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · simp
        nlinarith [pow_pos h2 2]
      · rw [← Real.sqrt_sq h2.le]
        congr 1
        simp
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2 ▸ Real.sqrt_pos.2 h1⟩
      rw [h2, Real.sq_sqrt h1.le]
      simp

/-- The two partial derivatives of a patch are linearly independent. -/
theorem linearIndependent_partials {S : Set F} {U : Set Plane} {x : Plane → F}
    (h : IsRegularSurfacePatch S U x) {q : Plane} (hq : q ∈ U) :
    LinearIndependent ℝ ![lineDeriv ℝ x q (EuclideanSpace.single 0 1),
      lineDeriv ℝ x q (EuclideanSpace.single 1 1)] := by
  have hd : DifferentiableAt ℝ x q :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)
  rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
  have h1 : ![fderiv ℝ x q (EuclideanSpace.single 0 1), fderiv ℝ x q (EuclideanSpace.single 1 1)] =
      (fderiv ℝ x q).toLinearMap ∘ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i
    fin_cases i <;> simp
  rw [h1]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    (fderiv ℝ x q).toLinearMap (LinearMap.ker_eq_bot.2 (h.injective_fderiv q hq))

/-- **The classical definition.** A map of an open set `U` of the plane to space is a patch of `S`
exactly if it is smooth, its two partial derivatives are linearly independent at every point, and
it has a continuous inverse, defined on the part of `S` in an open set of space. -/
theorem isRegularSurfacePatch_iff_partials {S : Set Space} {U : Set Plane} {x : Plane → Space} :
    IsRegularSurfacePatch S U x ↔ IsOpen U ∧ ContDiffOn ℝ ∞ x U ∧
      (∀ q ∈ U, LinearIndependent ℝ ![lineDeriv ℝ x q (EuclideanSpace.single 0 1),
        lineDeriv ℝ x q (EuclideanSpace.single 1 1)]) ∧
      ∃ (V : Set Space) (y : Space → Plane), IsOpen V ∧ ContinuousOn y (S ∩ V) ∧
        MapsTo x U (S ∩ V) ∧ MapsTo y (S ∩ V) U ∧ InvOn y x U (S ∩ V) := by
  constructor
  · intro h
    obtain ⟨V, hV, hxV⟩ := h.exists_image_eq
    have hinj : InjOn x U := fun a ha b hb hab =>
      congrArg Subtype.val (h.isEmbedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    refine ⟨h.isOpen, h.contDiffOn, fun q hq => linearIndependent_partials h hq, V,
      invFunOn x U, hV, ?_, hxV ▸ mapsTo_image x U, hxV ▸ fun p hp => invFunOn_mem hp,
      fun q hq => hinj.leftInvOn_invFunOn hq, hxV ▸ fun p hp => invFunOn_eq hp⟩
    rw [← hxV, continuousOn_iff_continuous_domRestrict]
    let e := h.isEmbedding.toHomeomorph
    have h1 : ∀ p : x '' U, (p : Space) ∈ range fun q : U => x q := fun p => by
      obtain ⟨q, hq, hqp⟩ := p.2
      exact ⟨⟨q, hq⟩, hqp⟩
    have h2 : (x '' U).domRestrict (invFunOn x U) =
        fun p : ↥(x '' U) => (e.symm ⟨p.1, h1 p⟩ : Plane) := by
      funext p
      refine hinj (invFunOn_mem p.2) (e.symm ⟨p, h1 p⟩).2 ?_
      exact (invFunOn_eq p.2).trans (congrArg Subtype.val (e.apply_symm_apply ⟨p, h1 p⟩)).symm
    rw [h2]
    fun_prop
  · rintro ⟨hU, hx, hli, V, y, hV, hy, hxm, hym, hl, hr⟩
    refine ⟨by simp, hU, ⟨V, hV, ?_⟩, ?_, hx, fun q hq => ?_⟩
    · exact (image_subset_iff.2 hxm).antisymm fun p hp => ⟨y p, hym hp, hr hp⟩
    · have h1 : IsEmbedding fun q : U => (⟨x q, hxm q.2⟩ : ↥(S ∩ V)) := by
        refine IsEmbedding.of_comp (g := (S ∩ V).domRestrict y) ?_
          (continuousOn_iff_continuous_domRestrict.1 hy) ?_
        · exact (continuousOn_iff_continuous_domRestrict.1 hx.continuousOn).subtype_mk _
        · have : (S ∩ V).domRestrict y ∘ (fun q : U => (⟨x q, hxm q.2⟩ : ↥(S ∩ V))) =
              Subtype.val := funext fun q => hl q.2
          rw [this]
          exact IsEmbedding.subtypeVal
      exact IsEmbedding.subtypeVal.comp h1
    · have hd : DifferentiableAt ℝ x q :=
        (hx.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
      have h1 := hli q hq
      rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv] at h1
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h2 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp
      rw [h2, map_add, map_smul, map_smul] at hv
      obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h1 _ _ hv
      rw [h2, h3, h4, zero_smul, zero_smul, add_zero]

/-- A homeomorphic smooth parametrisation that stops at a point, such as `(u³, v, 0)`, is no
patch. -/
theorem not_isRegularSurfacePatch_cube {S : Set Space} :
    ¬ IsRegularSurfacePatch S univ fun u : Plane => (!₂[u 0 ^ 3, u 1, 0] : Space) := by
  intro h
  have h1 := linearIndependent_partials h (mem_univ 0)
  refine h1.ne_zero 0 ?_
  have h2 : HasLineDerivAt ℝ (fun u : Plane => (!₂[u 0 ^ 3, u 1, 0] : Space)) 0 0
      (EuclideanSpace.single 0 1) := by
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 • (EuclideanSpace.single 0 1 : Space)) 0 0 := by
      simpa using (hasDerivAt_pow (𝕜 := ℝ) 3 0).smul_const (EuclideanSpace.single 0 1 : Space)
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ext i
    fin_cases i <;> simp
  exact h2.lineDeriv

/-- The plane `z = 0` is parametrised by `(u, v, 0)`, a patch of this plane. -/
theorem isRegularSurfacePatch_plane :
    IsRegularSurfacePatch {p : Space | p 2 = 0} univ fun u : Plane => (!₂[u 0, u 1, 0] : Space) :=
  isRegularSurfacePatch_graph isOpen_univ isOpen_univ contDiffOn_const (by simp)

/-- The restriction of a patch to a smaller open set is a patch. -/
theorem isRegularSurfacePatch_mono {S : Set F} {U V : Set E} {x : E → F}
    (h : IsRegularSurfacePatch S U x) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRegularSurfacePatch S V x := by
  obtain ⟨A, hA, hxA⟩ := h.exists_image_eq
  obtain ⟨B, hB, hVB⟩ := h.isEmbedding.isInducing.isOpen_iff.1
    (hV.preimage continuous_subtype_val : IsOpen ((↑) ⁻¹' V : Set U))
  have hmem : ∀ v ∈ U, x v ∈ B ↔ v ∈ V := fun v hv => Set.ext_iff.1 hVB ⟨v, hv⟩
  refine ⟨h.finrank_eq, hV, ⟨A ∩ B, hA.inter hB, ?_⟩,
    h.isEmbedding.comp (IsEmbedding.inclusion hVU), h.contDiffOn.mono hVU,
    fun q hq => h.injective_fderiv q (hVU hq)⟩
  rw [← inter_assoc, ← hxA]
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem x (hVU hv), (hmem v (hVU hv)).2 hv⟩
  · rintro ⟨⟨v, hv, rfl⟩, hvB⟩
    exact mem_image_of_mem x ((hmem v hv).1 hvB)

/-- No map is a patch of the whole space: a smooth image of a piece of the plane is not open. -/
theorem not_isRegularSurfacePatch_univ {U : Set Plane} {x : Plane → Space} (hU : U.Nonempty) :
    ¬ IsRegularSurfacePatch univ U x := by
  intro h
  obtain ⟨q, hq⟩ := hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 h.isOpen q hq
  have h1 := isRegularSurfacePatch_mono h Metric.isOpen_ball hrU
  obtain ⟨V, hV, hxV⟩ := h1.exists_image_eq
  have hd : Dense (x '' Metric.ball q r)ᶜ := by
    refine (h1.contDiffOn.of_le (by simp)).dense_compl_image_of_dimH_lt_finrank
      (convex_ball q r) subset_rfl ((dimH_mono (subset_univ _)).trans_lt ?_)
    rw [Real.dimH_univ_eq_finrank]
    exact Nat.cast_lt.2 (by simp)
  rw [univ_inter] at hxV
  rw [hxV] at hd
  obtain ⟨p, hp, hpV⟩ := hd.inter_open_nonempty V hV
    ⟨x q, hxV ▸ mem_image_of_mem x (Metric.mem_ball_self hr)⟩
  exact hpV hp

/-- **The one-sheeted cone.** No patch of the cone `z = √(x² + y²)` contains the vertex. -/
theorem not_isRegularSurfacePatch_cone {U : Set Plane} {x : Plane → Space}
    (h0 : (0 : Space) ∈ x '' U) :
    ¬ IsRegularSurfacePatch {p : Space | p 2 = √(p 0 ^ 2 + p 1 ^ 2)} U x := by
  intro h
  obtain ⟨q, hq, hq0⟩ := h0
  obtain ⟨V, -, hV⟩ := h.exists_image_eq
  have hmem : ∀ u ∈ U, x u 2 = √(x u 0 ^ 2 + x u 1 ^ 2) := fun u hu =>
    (hV.subset (mem_image_of_mem x hu)).1
  have hd : HasFDerivAt x (fderiv ℝ x q) q :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hi : ∀ i : Fin 3, HasFDerivAt (fun u => x u i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘L fderiv ℝ x q) q := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q hd
  -- the height is smallest at the vertex
  have hmin : IsLocalMin (fun u => x u 2) q := by
    filter_upwards [h.isOpen.mem_nhds hq] with u hu
    rw [hq0, hmem u hu]
    exact Real.sqrt_nonneg _
  have h2 : (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ) ∘L fderiv ℝ x q = 0 :=
    hmin.hasFDerivAt_eq_zero (hi 2)
  -- the other coordinates are no larger than the height
  have hle : ∀ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘L fderiv ℝ x q = 0 := by
    intro i
    refine (hi i).unique ?_
    have h3 := hi 2
    rw [h2, hasFDerivAt_iff_isLittleO] at h3
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h3
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [h.isOpen.mem_nhds hq] with u hu
    have : |x u i| ≤ |x u 2| := by
      match i with
      | 0 =>
        rw [hmem u hu, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x u 1)])
      | 1 =>
        rw [hmem u hu, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x u 0)])
      | 2 => exact le_rfl
    simpa [hq0] using this
  have hzero : fderiv ℝ x q = 0 := by
    ext v i
    simpa using DFunLike.congr_fun (hle i) v
  have hne : (EuclideanSpace.single 0 1 : Plane) = 0 :=
    h.injective_fderiv q hq (by rw [hzero]; rfl)
  simpa using congrArg (fun v : Plane => v 0) hne

/-- **A surface with an edge.** The closed half plane with its edge is not parametrised by the
closed half plane of parameters: the domain of a patch is open. -/
theorem not_isRegularSurfacePatch_halfPlane :
    ¬ IsRegularSurfacePatch {p : Space | 0 ≤ p 0 ∧ p 2 = 0} {u : Plane | 0 ≤ u 0}
      fun u => !₂[u 0, u 1, 0] := by
  intro h
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 h.isOpen 0 (by simp)
  have h1 : (EuclideanSpace.single 0 (-(r / 2)) : Plane) ∈ Metric.ball (0 : Plane) r := by
    simp [abs_of_pos hr, hr]
  have h2 : (0 : ℝ) ≤ (EuclideanSpace.single 0 (-(r / 2)) : Plane) 0 := hrU h1
  simp at h2
  linarith

/-- **Curves.** The real line, though it is parametrised smoothly and openly by itself, has no
surface patches: these need two parameters. -/
theorem not_isRegularSurfacePatch_line : ¬ IsRegularSurfacePatch (univ : Set ℝ) univ (id : ℝ → ℝ) :=
  fun h => by simpa using h.finrank_eq

/-- The cylinder over a figure eight, traced by `(sin 2t, sin t)`. -/
noncomputable def eightCylinder (u : Plane) : Space := !₂[Real.sin (2 * u 0), Real.sin (u 0), u 1]

/-- The open strip over one period. -/
def strip : Set Plane := {u | u 0 ∈ Ioo (-Real.pi) Real.pi}

/-- The cylinder over the figure eight runs through each of its points once. -/
theorem injOn_eightCylinder : InjOn eightCylinder strip := by
  intro u hu v hv h
  have h0 : Real.sin (2 * u 0) = Real.sin (2 * v 0) := congrArg (fun p : Space => p 0) h
  have h1 : Real.sin (u 0) = Real.sin (v 0) := congrArg (fun p : Space => p 1) h
  have h2 : u 1 = v 1 := congrArg (fun p : Space => p 2) h
  have h3 : u 0 = v 0 := by
    rw [Real.sin_two_mul, Real.sin_two_mul, ← h1] at h0
    by_cases hs : Real.sin (u 0) = 0
    · rw [(Real.sin_eq_zero_iff_of_lt_of_lt hu.1 hu.2).1 hs,
        (Real.sin_eq_zero_iff_of_lt_of_lt hv.1 hv.2).1 (h1 ▸ hs)]
    · have hc : Real.cos (u 0) = Real.cos (v 0) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) h0
      have ha := Real.Angle.cos_sin_inj hc h1
      rw [← Real.Angle.toReal_coe_eq_self_iff.2 ⟨hu.1, hu.2.le⟩, ha,
        Real.Angle.toReal_coe_eq_self_iff.2 ⟨hv.1, hv.2.le⟩]
  ext i
  match i with
  | 0 => exact h3
  | 1 => exact h2

/-- The cylinder over the figure eight is immersed. -/
theorem injective_fderiv_eightCylinder (q : Plane) : Injective (fderiv ℝ eightCylinder q) := by
  have hd : DifferentiableAt ℝ eightCylinder q := by
    rw [differentiableAt_euclidean]
    intro i
    match i with
    | 0 => exact (by fun_prop : DifferentiableAt ℝ (fun u : Plane => Real.sin (2 * u 0)) q)
    | 1 => exact (by fun_prop : DifferentiableAt ℝ (fun u : Plane => Real.sin (u 0)) q)
    | 2 => exact (by fun_prop : DifferentiableAt ℝ (fun u : Plane => u 1) q)
  have hp : ∀ i : Fin 2, HasFDerivAt (fun u : Plane => u i)
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have hi : ∀ i : Fin 3, HasFDerivAt (fun u => eightCylinder u i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘L fderiv ℝ eightCylinder q) q := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q hd.hasFDerivAt
  have h0 := (hi 0).unique ((hp 0).const_mul 2).sin
  have h1 := (hi 1).unique (hp 0).sin
  have h2 := (hi 2).unique (hp 1)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e0 : Real.cos (2 * q 0) * (2 * v 0) = 0 := by
    simpa [hv] using (DFunLike.congr_fun h0 v).symm
  have e1 : Real.cos (q 0) * v 0 = 0 := by
    simpa [hv] using (DFunLike.congr_fun h1 v).symm
  have e2 : v 1 = 0 := by
    simpa [hv] using (DFunLike.congr_fun h2 v).symm
  have e3 : v 0 = 0 := by
    by_contra hv0
    have h3 : Real.cos (q 0) = 0 := by simpa [hv0] using e1
    have h4 : Real.cos (2 * q 0) = 0 := by simpa [hv0] using e0
    rw [Real.cos_two_mul, h3] at h4
    norm_num at h4
  ext i
  match i with
  | 0 => exact e3
  | 1 => exact e2

/-- **A surface through itself.** The cylinder over the figure eight, although it is an injective
immersion and covers its image, is no patch: its inverse is not continuous. -/
theorem not_isRegularSurfacePatch_eightCylinder :
    ¬ IsRegularSurfacePatch (eightCylinder '' strip) strip eightCylinder := by
  intro h
  have hV : IsOpen {u : Plane | u 0 ∈ Ioo (-1) 1} := isOpen_Ioo.preimage (by fun_prop)
  have hVU : {u : Plane | u 0 ∈ Ioo (-1) 1} ⊆ strip := fun u hu =>
    ⟨by linarith [hu.1, Real.two_le_pi], by linarith [hu.2, Real.two_le_pi]⟩
  obtain ⟨W, hW, hxW⟩ := (isRegularSurfacePatch_mono h hV hVU).exists_image_eq
  -- the curve comes back to the crossing at the end of the period
  have hc : Continuous fun t : ℝ => eightCylinder !₂[t, 0] := by
    have : Continuous fun t : ℝ => (!₂[Real.sin (2 * t), Real.sin t, 0] : Space) := by fun_prop
    exact this
  have hπ : eightCylinder !₂[Real.pi, 0] = eightCylinder 0 := by
    ext i
    fin_cases i <;> simp [eightCylinder]
  have h0 : (0 : Plane) ∈ {u : Plane | u 0 ∈ Ioo (-1) 1} := ⟨by simp, by simp⟩
  have hmem : eightCylinder !₂[Real.pi, 0] ∈ W :=
    hπ ▸ (hxW.subset (mem_image_of_mem _ h0)).2
  have hev : ∀ᶠ t in 𝓝[<] Real.pi, t ∈ Ioo 1 Real.pi ∧ eightCylinder !₂[t, 0] ∈ W :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (by linarith [Real.two_le_pi]))
      (nhdsWithin_le_nhds (hc.continuousAt (hW.mem_nhds hmem)))
  obtain ⟨t, ht, htW⟩ := hev.exists
  have hts : (!₂[t, 0] : Plane) ∈ strip := ⟨by simp; linarith [ht.1, Real.two_le_pi], ht.2⟩
  obtain ⟨v, hv, hvt⟩ := hxW.superset ⟨mem_image_of_mem _ hts, htW⟩
  have : v = !₂[t, 0] := injOn_eightCylinder (hVU hv) hts hvt
  rw [this] at hv
  exact absurd hv.2 (not_lt.2 ht.1.le)

/-- **Change of parameters.** The parameters of one patch of `S` depend smoothly on those of
another one where the two patches overlap, and the overlap is an open set of parameters. -/
theorem exists_contDiffOn_transition [FiniteDimensional ℝ F] {S : Set F} {U : Set E} {x : E → F}
    {V : Set E'} {y : E' → F} (hx : IsRegularSurfacePatch S U x)
    (hy : IsRegularSurfacePatch S V y) :
    IsOpen (U ∩ x ⁻¹' (y '' V)) ∧ ∃ g : E → E', ContDiffOn ℝ ∞ g (U ∩ x ⁻¹' (y '' V)) ∧
      ∀ q ∈ U ∩ x ⁻¹' (y '' V), g q ∈ V ∧ y (g q) = x q := by
  classical
  have : FiniteDimensional ℝ E' := .of_finrank_pos (by rw [hy.finrank_eq]; norm_num)
  obtain ⟨A, hA, hAx⟩ := hx.exists_image_eq
  obtain ⟨B, hB, hBy⟩ := hy.exists_image_eq
  have hopen : IsOpen (U ∩ x ⁻¹' (y '' V)) := by
    have : U ∩ x ⁻¹' (y '' V) = U ∩ x ⁻¹' B := by
      ext q
      simp only [mem_inter_iff, mem_preimage, hBy, and_congr_right_iff, and_iff_right_iff_imp]
      exact fun hq _ => (hAx.subset (mem_image_of_mem x hq)).1
    rw [this]
    exact hx.contDiffOn.continuousOn.isOpen_inter_preimage hx.isOpen hB
  have : Nonempty E' := ⟨0⟩
  have hg : ∀ q ∈ U ∩ x ⁻¹' (y '' V), invFunOn y V (x q) ∈ V ∧ y (invFunOn y V (x q)) = x q :=
    fun q hq => ⟨invFunOn_mem hq.2, invFunOn_eq hq.2⟩
  refine ⟨hopen, fun q => invFunOn y V (x q), fun q₀ hq₀ => ?_, hg⟩
  obtain ⟨r₀, hr₀, hr₀q⟩ := hq₀.2
  obtain ⟨p, -, L, Θ, V', hV', hr₀V', hV'V, hΘ, -, hΘy⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) hy.isOpen hr₀ hy.contDiffOn
      (hy.injective_fderiv r₀ hr₀)
  obtain ⟨W, hW, hWV'⟩ := hy.isEmbedding.isInducing.isOpen_iff.1
    (hV'.preimage continuous_subtype_val : IsOpen ((↑) ⁻¹' V' : Set V))
  have hmem : ∀ v ∈ V, y v ∈ W ↔ v ∈ V' := fun v hv => Set.ext_iff.1 hWV' ⟨v, hv⟩
  have hxq₀ : x q₀ ∈ W := hr₀q ▸ (hmem r₀ hr₀).2 hr₀V'
  have heq : ∀ q ∈ U ∩ x ⁻¹' (y '' V), x q ∈ W →
      invFunOn y V (x q) = (L.symm (Θ (x q))).1 := by
    intro q hq hqW
    obtain ⟨h1, h2⟩ := hg q hq
    have h3 := (hΘy _ ((hmem _ h1).1 (h2.symm ▸ hqW))).2
    rw [h2] at h3
    simp [h3]
  have hc : ContDiffWithinAt ℝ ∞ x (U ∩ x ⁻¹' (y '' V)) q₀ :=
    (hx.contDiffOn q₀ hq₀.1).mono inter_subset_left
  have hΘ' : ContDiffAt ℝ ∞ Θ (x q₀) := by
    have : x q₀ ∈ Θ.source := hr₀q ▸ (hΘy r₀ hr₀V').1
    exact (hΘ _ this).contDiffAt (Θ.open_source.mem_nhds this)
  refine ((contDiff_fst.contDiffAt.comp _ (L.symm.contDiff.contDiffAt.comp _
    hΘ')).comp_contDiffWithinAt q₀ hc).congr_of_eventuallyEq ?_ (heq q₀ hq₀ hxq₀)
  filter_upwards [self_mem_nhdsWithin, hc.continuousWithinAt (hW.mem_nhds hxq₀)] with q hq hqW
  exact heq q hq hqW

/-- The differential of the inclusion of an open set is the identity. -/
theorem hasMFDerivAt_subtypeVal {U : TopologicalSpace.Opens E} (q : U) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) q (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := q)
  simp only [writtenInExtChartAt, mfld_simps] at h ⊢
  exact ((hasFDerivAt_id (q : E)).congr_of_eventuallyEq h.symm).hasFDerivWithinAt

/-- **Patches are smooth embeddings.** A map of an open set of a plane is a patch of `S` exactly
if it is a smooth embedding of this surface whose image is an open piece of `S`. -/
theorem isRegularSurfacePatch_iff_isSmoothEmbedding [FiniteDimensional ℝ F]
    (hE : Module.finrank ℝ E = 2) {S : Set F} {U : TopologicalSpace.Opens E} {x : E → F} :
    IsRegularSurfacePatch S U x ↔
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun q : U => x q) ∧
        ∃ V : Set F, IsOpen V ∧ x '' U = S ∩ V := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hE]; norm_num)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun q : U => x q) ↔ ContDiffOn ℝ ∞ x U := by
    refine ⟨fun h q hq => ?_, fun h q => ?_⟩
    · exact (contMDiffAt_iff_contDiffAt.1
        (contMDiffAt_subtype_iff.1 (h ⟨q, hq⟩))).contDiffWithinAt
    · exact contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2
        (h.contDiffAt (U.isOpen.mem_nhds q.2)))
  have hd : ContDiffOn ℝ ∞ x U → ∀ q : U,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun q : U => x q) q = fderiv ℝ x q := fun h q => by
    have h1 := ((h.contDiffAt (U.isOpen.mem_nhds q.2)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
    exact (h1.comp q (hasMFDerivAt_subtypeVal q)).mfderiv
  rw [Manifold.isSmoothEmbedding_iff, Manifold.isImmersion_iff_injective_mfderiv (by simp), hsm]
  constructor
  · intro h
    exact ⟨⟨⟨h.contDiffOn, fun q => hd h.contDiffOn q ▸ h.injective_fderiv q q.2⟩,
      h.isEmbedding⟩, h.exists_image_eq⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨hE, U.isOpen, h4, h3, h1, fun q hq => hd h1 ⟨q, hq⟩ ▸ h2 ⟨q, hq⟩⟩
end Published.DifferentialGeometry.SurfacePatchTests
