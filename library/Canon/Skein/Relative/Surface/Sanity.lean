/-
Tests and examples for surfaces.
-/
import Canon.Skein.Relative.Surface
import Canon.Surface.Basic
import Canon.Geometry.Manifold.Classical.Basic
import Canon.Manifold.ModelChangeEuclidean
import Canon.Models.Annulus.Manifold
import Canon.Models.ClosedMobiusBand
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.TwoOriginLine
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Tests for surfaces

* Examples: the closed half-plane, with the line `x 0 = 0` as its boundary; its open subsets; the
  compact annulus, with two boundary circles; the closed Möbius band, which has no orientation;
  the two-sphere, without boundary; two disjoint half-planes.
* Properties: a surface is metrizable and paracompact, its tangent planes have dimension two,
  its charts are smooth, it has countably many components.
* Agreement: a surface is exactly a smooth manifold, in the sense of
  `Manifold.IsSmoothManifold`, over the half-plane; a compact Hausdorff smooth manifold over the
  half-plane is a surface, in particular a smooth one of type `(g, 0, 0)`.
* What fails: the half-plane with a doubled ray (not Hausdorff), uncountably many half-planes (no
  countable basis) and the half-plane with the extra chart bent along a line (not smooth).
-/

noncomputable section

namespace FurtherTheory.SurfaceSanity

open scoped Manifold ContDiff Topology
open Set

variable (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The closed half-plane is a surface. -/
theorem isSurface_halfPlane : IsSurface (EuclideanHalfSpace 2) :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  {}

/-- Its boundary is the edge, which is neither empty nor everything. -/
theorem boundary_halfPlane :
    (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {x | x.val 0 = 0} ∧
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)).Nonempty ∧
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ≠ univ := by
  have h : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {x | x.val 0 = 0} := by
    ext x
    show (𝓡∂ 2).IsBoundaryPoint x ↔ x.val 0 = 0
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    simp only [Set.mem_ofPred_eq]
    exact eq_comm
  refine ⟨h, ⟨⟨0, le_rfl⟩, by rw [h]; rfl⟩, fun hu => ?_⟩
  have h1 : (⟨EuclideanSpace.single 0 1, by simp⟩ : EuclideanHalfSpace 2) ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := hu ▸ mem_univ _
  rw [h] at h1
  have h2 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := h1
  simp at h2

/-- An open subset of a surface is a surface. -/
theorem isSurface_opens [IsSurface F] (U : TopologicalSpace.Opens F) : IsSurface U := {}

/-- The empty surface: surfaces may be empty. -/
theorem isSurface_empty :
    IsEmpty (⊥ : TopologicalSpace.Opens (EuclideanHalfSpace 2)) ∧
      IsSurface (⊥ : TopologicalSpace.Opens (EuclideanHalfSpace 2)) :=
  have := isSurface_halfPlane
  ⟨⟨fun x => x.2⟩, isSurface_opens _ _⟩

open scoped Canon.Models.Annulus in
/-- The closed annulus is a compact surface whose boundary is its two end circles. -/
theorem isSurface_annulus :
    IsSurface Canon.Models.Annulus.Ann ∧ CompactSpace Canon.Models.Annulus.Ann ∧
      (𝓡∂ 2).boundary Canon.Models.Annulus.Ann = {p | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1} :=
  ⟨{}, inferInstance, Canon.Models.Annulus.boundary_ann⟩

/-- The two-sphere, charted over the half-plane, is a surface without boundary. -/
theorem isSurface_sphere :
    letI := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
    IsSurface (Manifold.OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      BoundarylessManifold (𝓡∂ 2)
        (Manifold.OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  letI := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  exact ⟨{}, inferInstance⟩

/-- Two disjoint half-planes form a surface: surfaces need not be connected. -/
theorem isSurface_sum [IsSurface F] (F' : Type*) [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [IsSurface F'] : IsSurface (F ⊕ F') := {}

open Canon.Models.MobiusBand in
/-- The open Möbius band is Hausdorff and has a countable basis. -/
theorem t2Space_band : T2Space Band ∧ SecondCountableTopology Band := by
  let f : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p => (Real.cos (2 * Real.pi * p.1),
    Real.sin (2 * Real.pi * p.1), p.2 * Real.cos (Real.pi * p.1), p.2 * Real.sin (Real.pi * p.1))
  have hinv : ∀ (n : ℤ) (p : ℝ × ℝ), f (deck n p) = f p := by
    rintro n ⟨t, y⟩
    have e1 : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
    have e2 : Real.pi * (t + n) = Real.pi * t + n * Real.pi := by ring
    simp only [f, deck, e1, e2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Prod.mk.injEq, true_and]
    have h : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
    exact ⟨by linear_combination (y * Real.cos (Real.pi * t)) * h,
      by linear_combination (y * Real.sin (Real.pi * t)) * h⟩
  let g : Band → ℝ × ℝ × ℝ × ℝ := Quotient.lift f fun p q ⟨n, hn⟩ => by rw [hn, hinv]
  have hg : Continuous g := (show Continuous f by fun_prop).quotient_lift _
  have hinj : Function.Injective g := by
    rintro ⟨⟨t, y⟩⟩ ⟨⟨t', y'⟩⟩ h
    have h' : f (t, y) = f (t', y') := h
    simp only [f, Prod.mk.injEq] at h'
    obtain ⟨hc, hs, hyc, hys⟩ := h'
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have hn' : t' = t + ((-n : ℤ) : ℝ) := by
      have : Real.pi * (2 * (t - t' - n)) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
      push_cast
      linarith
    refine mk_eq_mk.2 ⟨-n, Prod.ext hn' ?_⟩
    show y' = (-1 : ℝ) ^ (-n) * y
    subst hn'
    have e2 : Real.pi * (t + ((-n : ℤ) : ℝ)) = Real.pi * t + ((-n : ℤ) : ℝ) * Real.pi := by ring
    rw [e2, Real.cos_add_int_mul_pi] at hyc
    rw [e2, Real.sin_add_int_mul_pi] at hys
    have hs2 : (-1 : ℝ) ^ (-n) * (-1) ^ (-n) = 1 := by rw [← mul_zpow]; simp
    linear_combination (-((-1 : ℝ) ^ (-n) * Real.cos (Real.pi * t))) * hyc -
      (-1 : ℝ) ^ (-n) * Real.sin (Real.pi * t) * hys +
      ((-1 : ℝ) ^ (-n) * y - y' * ((-1 : ℝ) ^ (-n) * (-1) ^ (-n))) *
        Real.cos_sq_add_sin_sq (Real.pi * t) - y' * hs2
  exact ⟨T2Space.of_injective_continuous hinj hg,
    Topology.IsQuotientMap.secondCountableTopology (π := mk) isQuotientMap_quotient_mk'
      isOpenMap_mk⟩

open Canon.Models.MobiusBand in
/-- The closed Möbius band is a surface; it carries no orientation
(`Canon.Models.ClosedMobiusBand.not_exists_continuous_orientation`): surfaces need not be
orientable. -/
theorem isSurface_mobius : IsSurface Canon.Models.ClosedMobiusBand.ClosedBand :=
  have : T2Space Band := t2Space_band.1
  have : SecondCountableTopology Band := t2Space_band.2
  have : T2Space Canon.Models.ClosedMobiusBand.ClosedBand :=
    inferInstanceAs (T2Space Canon.Models.ClosedMobiusBand.K)
  have : SecondCountableTopology Canon.Models.ClosedMobiusBand.ClosedBand :=
    inferInstanceAs (SecondCountableTopology Canon.Models.ClosedMobiusBand.K)
  {}

/-- The tangent spaces of a surface are planes. -/
theorem finrank_tangentSpace [IsSurface F] (x : F) :
    Module.finrank ℝ (TangentSpace (𝓡∂ 2) x) = 2 := by
  show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
  simp

/-- A surface is metrizable. -/
theorem metrizableSpace [IsSurface F] : TopologicalSpace.MetrizableSpace F :=
  have := (𝓡∂ 2).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) F
  have : SigmaCompactSpace F := inferInstance
  Manifold.metrizableSpace (𝓡∂ 2) F

/-- A surface has countably many connected components. -/
theorem countable_components [IsSurface F] : Countable (ConnectedComponents F) := by
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 := fun v =>
    ⟨WithLp.toLp 2 ![|v 0|, v 1], by simp⟩
  have hq : Topology.IsQuotientMap r := Topology.IsQuotientMap.of_inverse (g := r)
    (f := Subtype.val) continuous_subtype_val (by fun_prop) fun x => Subtype.ext (by
      ext i; fin_cases i <;> simp [r, abs_of_nonneg x.property])
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 2) :=
    hq.locallyPathConnectedSpace
  have : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
  have : DiscreteTopology (ConnectedComponents F) := inferInstance
  have : SecondCountableTopology (ConnectedComponents F) :=
    ConnectedComponents.isQuotientMap_coe.secondCountableTopology
      fun _ _ => isOpen_discrete _
  exact countable_of_Lindelof_of_discrete

/-- Every chart of the atlas of a surface is smooth on its domain. -/
theorem contMDiffOn_chart [IsSurface F] {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) F) : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e e.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

/-- A surface is exactly a smooth manifold over the half-plane. -/
theorem isSurface_iff_isSmoothManifold :
    IsSurface F ↔ Manifold.IsSmoothManifold (𝓡∂ 2) F := by
  constructor
  · intro h
    exact { t2Space := h.toT2Space, secondCountableTopology := h.toSecondCountableTopology }
  · intro h
    exact { toT2Space := h.t2Space, toSecondCountableTopology := h.secondCountableTopology }

/-- A compact Hausdorff smooth manifold over the half-plane is a surface. -/
theorem isSurface_of_compactSpace [T2Space F] [CompactSpace F] [IsManifold (𝓡∂ 2) ∞ F] :
    IsSurface F :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) F
  {}

/-- A Hausdorff smooth manifold over the half-plane which is a closed surface of genus `g` is a
surface in this sense: second countability is no further hypothesis. -/
theorem isSurface_of_isOfType [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {g : ℕ}
    (h : Surface.IsOfType F g 0 0) : IsSurface F :=
  have : SecondCountableTopology F := by
    obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
    exact e.isEmbedding.secondCountableTopology
  {}

/-! ### What fails -/

/-- The half-plane with a doubled perpendicular ray: the closed half-line times the line with
two origins, charted over the half-plane. -/
abbrev DoubledRay : Type :=
  Manifold.ProdOverHalfSpace 1 (EuclideanHalfSpace 1 × TwoOriginLine)

/-- The half-plane with a doubled ray has a smooth atlas over the half-plane and is no surface:
the two rays cannot be separated. -/
theorem not_isSurface_doubledRay :
    IsManifold (𝓡∂ 2) ∞ DoubledRay ∧ ¬ IsSurface DoubledRay := by
  refine ⟨inferInstance, fun h => TwoOriginLine.not_t2Space ?_⟩
  have h2 : T2Space DoubledRay := h.toT2Space
  have h3 : T2Space (EuclideanHalfSpace 1 × TwoOriginLine) := h2
  let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  exact (isEmbedding_prodMkRight (Y := TwoOriginLine) z).t2Space

/-- An uncountable index set with the discrete topology. -/
def Index : Type := ℝ

instance : TopologicalSpace Index := ⊥

instance : DiscreteTopology Index := ⟨rfl⟩

/-- Uncountably many half-planes, one for each real number. -/
abbrev Sheets : Type := Index × EuclideanHalfSpace 2

/-- Uncountably many half-planes, with their charts, form a Hausdorff smooth manifold over the
half-plane and are no surface. -/
theorem not_isSurface_sheets :
    letI := Manifold.copiesChartedSpace Index (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)
    T2Space Sheets ∧ IsManifold (𝓡∂ 2) ∞ Sheets ∧ ¬ IsSurface Sheets := by
  letI := Manifold.copiesChartedSpace Index (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨inferInstance, Manifold.isManifold_copies, fun h => ?_⟩
  have : SecondCountableTopology Sheets := h.toSecondCountableTopology
  let z : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  have : SecondCountableTopology Index :=
    (isEmbedding_prodMkLeft (X := Index) z).secondCountableTopology
  have : Countable Index := countable_of_Lindelof_of_discrete
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 (inferInstanceAs (Countable Index)))

/-- The half-plane, to be charted by two atlases' worth of charts. -/
def Bent : Type := EuclideanHalfSpace 2

instance : TopologicalSpace Bent := inferInstanceAs (TopologicalSpace (EuclideanHalfSpace 2))

/-- The bend `t ↦ t + max t 0` of the line, with its inverse. -/
def bendLine : ℝ ≃ₜ ℝ where
  toFun t := t + max t 0
  invFun t := t - max (t / 2) 0
  left_inv t := by
    show t + max t 0 - max ((t + max t 0) / 2) 0 = t
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  right_inv t := by
    show t - max (t / 2) 0 + max (t - max (t / 2) 0) 0 = t
    rcases le_total t 0 with h | h
    · rw [max_eq_right (by linarith : t / 2 ≤ 0), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ t / 2), max_eq_left (by linarith)]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The half-plane bent along the line `x 1 = 0`. -/
def bend : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun x := ⟨WithLp.toLp 2 ![x.val 0, bendLine (x.val 1)], by simpa using x.property⟩
  invFun x := ⟨WithLp.toLp 2 ![x.val 0, bendLine.symm (x.val 1)], by simpa using x.property⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identity and the bend, as charts. -/
def bentChart (b : Bool) : OpenPartialHomeomorph Bent (EuclideanHalfSpace 2) :=
  (if b then bend else Homeomorph.refl _).toOpenPartialHomeomorph

instance : ChartedSpace (EuclideanHalfSpace 2) Bent where
  atlas := range bentChart
  chartAt _ := bentChart false
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_range_self _

/-- The bent chart is not smooth: it has a kink along `x 1 = 0`. -/
theorem not_contMDiffOn_bentChart :
    ¬ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (bentChart true) (bentChart true).source := by
  intro h
  set x : Bent := (⟨EuclideanSpace.single 0 1, by simp⟩ : EuclideanHalfSpace 2) with hx
  have h1 : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) 1 (bentChart true) univ x :=
    (h.mono (fun y _ => mem_univ y) x (mem_univ x)).of_le (by norm_num)
  have h2 := ((contMDiffWithinAt_iff.1 h1).2).differentiableWithinAt (by norm_num)
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => WithLp.toLp 2 ![1, t] with hγ
  have hγd : DifferentiableAt ℝ γ 0 := by
    rw [differentiableAt_piLp]
    intro i; fin_cases i <;> simp [hγ]
  have hγ0 : extChartAt (𝓡∂ 2) x x = γ 0 := by
    show (x : EuclideanHalfSpace 2).val = γ 0
    ext i; fin_cases i <;> simp [hx, hγ]
  rw [hγ0] at h2
  have h3 := (h2.comp (0 : ℝ) (hγd.differentiableWithinAt (s := univ)) fun t _ => ?_)
  · rw [differentiableWithinAt_univ] at h3
    have h4 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      |>.differentiableAt.comp (0 : ℝ) h3
    have h5 : DifferentiableAt ℝ (fun t : ℝ => t + max t 0) 0 := by
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp [extChartAt, chartAt, bentChart, bend, bendLine, hγ, modelWithCornersEuclideanHalfSpace]
      rfl
    have h6 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      have e : (fun t : ℝ => |t|) = fun t => 2 * (t + max t 0) - 3 * t := by
        funext t
        rcases le_total t 0 with ht | ht <;> simp [ht, abs_of_nonpos, abs_of_nonneg] <;> ring
      rw [e]
      exact (h5.const_mul 2).sub (differentiableAt_id.const_mul 3)
    exact not_differentiableAt_abs_zero h6
  · refine ⟨mem_univ _, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [hγ]

/-- The half-plane with the bent chart added to its atlas is Hausdorff and second countable and is
no surface. -/
theorem not_isSurface_bent : T2Space Bent ∧ SecondCountableTopology Bent ∧ ¬ IsSurface Bent :=
  ⟨inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0}),
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0}),
    fun _ => not_contMDiffOn_bentChart (contMDiffOn_chart Bent (mem_range_self true))⟩

end FurtherTheory.SurfaceSanity

end
