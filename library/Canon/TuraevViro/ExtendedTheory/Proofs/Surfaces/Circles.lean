/-
The union of finitely many circles.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Triangulation.SumPoints
import Canon.Lemmas.Triangulation.TriangulatedCircle
import Canon.TuraevViro.ExtendedTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Straighten
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The circles that carry the marked points

The union of `n` circles has regular arcs, an index that tells the circles apart, and a
triangulation with vertices at the marked points.

## Main results

* `TuraevViro.Surfaces.hasRegularArcs_circles`: every arc has a regular parametrisation.
* `TuraevViro.Surfaces.exists_circleIndex`: the index of the circle of a point.
* `TuraevViro.Surfaces.exists_triangulation_circles`: the triangulation.
-/

open Function Set Oriented AbstractSimplicialComplex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace TuraevViro.Surfaces

/-- The circle has regular arcs. -/
theorem hasRegularArcs_circle : HasRegularArcs Circle := by
  intro γ hγ
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (γ 0)
  obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ θ₀ hθ₀.symm
  have hθ' : ∀ s, Circle.exp (θ s) = γ s := congrFun hθ
  let Θ : ℝ → ℝ := fun s => θ (projIcc 0 1 zero_le_one s)
  have hΘc : Continuous Θ := θ.continuous.comp continuous_projIcc
  have hΘs : ∀ s : I, Θ s = θ s := fun s => congrArg θ (projIcc_val zero_le_one s)
  have hinj : InjOn Θ I := fun s hs t ht he => congrArg Subtype.val (hγ (by
    rw [← hθ', ← hθ', ← hΘs ⟨s, hs⟩, ← hΘs ⟨t, ht⟩]
    exact congrArg Circle.exp he) : (⟨s, hs⟩ : I) = ⟨t, ht⟩)
  set d := Θ 1 - Θ 0
  have hd : d ≠ 0 := fun h => zero_ne_one (hinj (by simp) (by simp) (sub_eq_zero.1 h).symm)
  let A : ℝ → ℝ := fun t => Θ 0 + t * d
  have hA : ∀ t, HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) A t (ContinuousLinearMap.toSpanSingleton ℝ d) := fun t =>
    (((hasDerivAt_id t).mul_const d).const_add (Θ 0)).hasFDerivAt.congr_fderiv
      (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) (one_mul d)) |>.hasMFDerivAt
  refine ⟨Circle.exp ∘ A, fun s => (Θ s - Θ 0) / d, ?_, fun t => ?_, by fun_prop, ?_, by simp,
    div_self hd, fun s => ?_⟩
  · exact contMDiff_circleExp.comp
      (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 A))
  · have hE := Manifold.isLocalDiffeomorph_circleExp (n := 1) (A t)
    rw [mfderiv_comp t (hE.mdifferentiableAt one_ne_zero) (hA t).mdifferentiableAt, (hA t).mfderiv]
    rw [← hE.mfderivToContinuousLinearEquiv_coe one_ne_zero]
    intro (a : ℝ) (b : ℝ) he
    have h₂ := (hE.mfderivToContinuousLinearEquiv one_ne_zero).injective he
    exact mul_right_cancel₀ (b := d) hd (h₂ : a * d = b * d)
  · intro s hs t ht hst
    show (Θ s - Θ 0) / d < (Θ t - Θ 0) / d
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have := (hΘc.continuousOn.strictAntiOn_of_injOn_Icc zero_le_one
        (by linarith [show d = Θ 1 - Θ 0 from rfl]) hinj) hs ht hst
      exact div_lt_div_of_neg_of_lt hneg (by linarith)
    · have := (hΘc.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one
        (by linarith [show d = Θ 1 - Θ 0 from rfl]) hinj) hs ht hst
      exact (div_lt_div_iff_of_pos_right hpos).2 (by linarith)
  · show Circle.exp (Θ 0 + (Θ s - Θ 0) / d * d) = γ s
    rw [div_mul_cancel₀ _ hd, add_sub_cancel, hΘs, hθ']

/-- A disjoint union of curves with regular arcs has regular arcs. -/
theorem HasRegularArcs.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
    [IsManifold (𝓡 1) 1 X] [IsManifold (𝓡 1) 1 Y]
    (hX : HasRegularArcs X) (hY : HasRegularArcs Y) : HasRegularArcs (X ⊕ Y) := by
  intro γ hγ
  have hpre := (isPreconnected_range γ.continuous)
  rcases hpre.subset_or_subset isOpen_range_inl isOpen_range_inr
      isCompl_range_inl_range_inr.disjoint
    (range_inl_union_range_inr.symm ▸ subset_univ _) with hl | hr
  · choose γ' hγ' using fun s => hl (mem_range_self s)
    have hc : Continuous γ' := Topology.IsEmbedding.inl.continuous_iff.2
      (γ.continuous.congr fun s => (hγ' s).symm)
    obtain ⟨g, h, hg, hgd, hh⟩ := hX ⟨γ', hc⟩ fun s t e =>
      hγ (by rw [← hγ', ← hγ']; exact congrArg _ e)
    obtain ⟨hh₁, hh₂, hh₃, hh₄, hh₅⟩ := hh
    refine ⟨Sum.inl ∘ g, h, ContMDiff.inl.comp hg, fun t => ?_, hh₁, hh₂, hh₃, hh₄,
      fun s => (congrArg Sum.inl (hh₅ s)).trans (hγ' s)⟩
    have hl : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) 1 (Sum.inl : X → X ⊕ Y) (g t) :=
      isLocalDiffeomorphAt_inl _
    rw [mfderiv_comp t (hl.mdifferentiableAt one_ne_zero) (hg.mdifferentiableAt one_ne_zero)]
    refine (Injective.comp ?_ (hgd t) : _)
    rw [← hl.mfderivToContinuousLinearEquiv_coe one_ne_zero]
    exact (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective
  · choose γ' hγ' using fun s => hr (mem_range_self s)
    have hc : Continuous γ' := Topology.IsEmbedding.inr.continuous_iff.2
      (γ.continuous.congr fun s => (hγ' s).symm)
    obtain ⟨g, h, hg, hgd, hh⟩ := hY ⟨γ', hc⟩ fun s t e =>
      hγ (by rw [← hγ', ← hγ']; exact congrArg _ e)
    obtain ⟨hh₁, hh₂, hh₃, hh₄, hh₅⟩ := hh
    refine ⟨Sum.inr ∘ g, h, ContMDiff.inr.comp hg, fun t => ?_, hh₁, hh₂, hh₃, hh₄,
      fun s => (congrArg Sum.inr (hh₅ s)).trans (hγ' s)⟩
    have hl : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) 1 (Sum.inr : Y → X ⊕ Y) (g t) :=
      isLocalDiffeomorphAt_inr _
    rw [mfderiv_comp t (hl.mdifferentiableAt one_ne_zero) (hg.mdifferentiableAt one_ne_zero)]
    refine (Injective.comp ?_ (hgd t) : _)
    rw [← hl.mfderivToContinuousLinearEquiv_coe one_ne_zero]
    exact (hl.mfderivToContinuousLinearEquiv one_ne_zero).injective

/-- The union of the circles has regular arcs. -/
theorem hasRegularArcs_circles : ∀ n, HasRegularArcs (CobBicat.as (circles n)).carrier
  | 0 => fun γ => (γ 0).elim
  | n + 1 => HasRegularArcs.sum (X := Circle) (Y := (CobBicat.as (circles n)).carrier)
      hasRegularArcs_circle (hasRegularArcs_circles n)

/-- The index of the circle of a point. -/
theorem exists_circleIndex : ∀ n, ∃ c : (CobBicat.as (circles n)).carrier → Fin n,
    Continuous c ∧ (∀ j, IsPreconnected (c ⁻¹' {j})) ∧ ∀ j, c (markedPoint n j) = j
  | 0 => ⟨fun x => (x : Empty).elim, continuous_def.2 fun _ _ => by
      convert isOpen_empty; exact eq_empty_of_forall_notMem fun x => (x : Empty).elim,
      fun j => j.elim0, fun j => j.elim0⟩
  | n + 1 => by
    obtain ⟨c, hc, hconn, hmk⟩ := exists_circleIndex n
    let c' : Circle ⊕ (CobBicat.as (circles n)).carrier → Fin (n + 1) :=
      Sum.elim (fun _ => 0) fun x => (c x).succ
    refine ⟨c', continuous_const.sumElim
      ((continuous_of_discreteTopology (f := (Fin.succ : Fin n → Fin (n + 1)))).comp hc),
      fun j => ?_,
      fun j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · have h0 : c' ⁻¹' {0} = Sum.inl '' (Circle.exp '' univ) := by
          ext x
          rcases x with x | x
          · simp only [c', mem_preimage, Sum.elim_inl, mem_singleton_iff, true_iff]
            exact ⟨x, by rw [image_univ, Circle.exp_surjective.range_eq]; exact mem_univ x, rfl⟩
          · simp [c', Fin.succ_ne_zero]
        show IsPreconnected (c' ⁻¹' {0})
        rw [h0]
        exact ((isPreconnected_univ.image _ Circle.exp.continuous.continuousOn)).image _
          continuous_inl.continuousOn
      · have hi : c' ⁻¹' {i.succ} = Sum.inr '' (c ⁻¹' {i}) := by
          ext x
          rcases x with x | x
          · simp [c', (Fin.succ_ne_zero i).symm]
          · simp [c', Sum.inr_injective.mem_set_image]
        show IsPreconnected (c' ⁻¹' {i.succ})
        rw [hi]
        exact (hconn i).image _ continuous_inr.continuousOn
    · refine Fin.cases rfl (fun i => ?_) j
      exact congrArg Fin.succ (hmk i)

/-- A triangulation of the circle with a vertex at `1`. -/
theorem exists_triangulation_circle :
    ∃ (T : TriangulationB Circle) (v : Fin T.numVertices),
      T.toHomeomorph (T.complex.vertex v) = 1 := by
  let e := (hollowTriangleHomeomorph.trans (Homeomorph.funUnique (Fin 1) (AddCircle (1 : ℝ)))).trans
    (AddCircle.homeomorphCircle one_ne_zero)
  let z := e (hollowTriangle.vertex 0)
  refine ⟨TriangulationB.ofHomeomorph hollowTriangle (e.trans (Homeomorph.mulLeft z⁻¹)),
    (0 : Fin 3), ?_⟩
  exact inv_mul_cancel z

/-- A vertex of the first summand is a vertex of the sum. -/
theorem exists_vertex_inl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T₁ : TriangulationB X) (T₂ : TriangulationB Y) (v : Fin T₁.numVertices) :
    ∃ v', (T₁.sum T₂).toHomeomorph ((T₁.sum T₂).complex.vertex v') =
      Sum.inl (T₁.toHomeomorph (T₁.complex.vertex v)) :=
  ⟨Fin.castAdd _ v, T₁.sum_toHomeomorph_of_castAdd T₂ _ _ fun _ =>
    (vertex_apply _ _ _).trans ((if_congr (Fin.castAdd_injective _ _).eq_iff rfl rfl).trans
      (vertex_apply _ _ _).symm)⟩

/-- A vertex of the second summand is a vertex of the sum. -/
theorem exists_vertex_inr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T₁ : TriangulationB X) (T₂ : TriangulationB Y) (v : Fin T₂.numVertices) :
    ∃ v', (T₁.sum T₂).toHomeomorph ((T₁.sum T₂).complex.vertex v') =
      Sum.inr (T₂.toHomeomorph (T₂.complex.vertex v)) :=
  ⟨Fin.natAdd _ v, T₁.sum_toHomeomorph_of_natAdd T₂ _ _ fun _ =>
    (vertex_apply _ _ _).trans ((if_congr (Fin.natAdd_injective _ _).eq_iff rfl rfl).trans
      (vertex_apply _ _ _).symm)⟩

/-- A triangulation of the circles with a vertex at every marked point. -/
theorem exists_triangulation_circles : ∀ n,
    ∃ T : TriangulationB (CobBicat.as (circles n)).carrier,
      ∀ j, ∃ v, T.toHomeomorph (T.complex.vertex v) = markedPoint n j
  | 0 => ⟨{
      numVertices := 0
      faces := ∅
      nonempty_of_mem := fun s hs => absurd hs (notMem_empty s)
      down_closed := fun s hs => absurd hs (notMem_empty s)
      singleton_mem := fun v => v.elim0
      toHomeomorph := @Homeomorph.empty _ _ _ _ ⟨fun x => by simpa using x.2⟩
        ⟨fun x => (x : Empty).elim⟩ }, fun j => j.elim0⟩
  | n + 1 => by
    obtain ⟨T₁, v, hv⟩ := exists_triangulation_circle
    obtain ⟨T₂, hT₂⟩ := exists_triangulation_circles n
    refine ⟨TriangulationB.sum (X := Circle) (Y := (CobBicat.as (circles n)).carrier) T₁ T₂,
      fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · obtain ⟨v', hv'⟩ := exists_vertex_inl (Y := (CobBicat.as (circles n)).carrier) T₁ T₂ v
      exact ⟨v', hv'.trans (congrArg Sum.inl hv)⟩
    · obtain ⟨w, hw⟩ := hT₂ i
      obtain ⟨v', hv'⟩ := exists_vertex_inr (Y := (CobBicat.as (circles n)).carrier) T₁ T₂ w
      exact ⟨v', hv'.trans (congrArg Sum.inr hw)⟩

end TuraevViro.Surfaces
