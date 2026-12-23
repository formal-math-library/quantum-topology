/-
The volume form of the boundary of a manifold given by a volume form and an outward vector field.
-/
import Canon.Geometry.Manifold.Orientation
import Canon.Lemmas.Manifold.ChartPath
import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# The volume form of the boundary

Let `W` be a smooth manifold with boundary, `α` a volume form of `W`, that is, a smooth top form
without zeros, and `ν` a smooth vector field along the boundary that points out of `W`.  The
contraction of `α` with `ν`, restricted to the tangent vectors of the boundary, is a volume form
of the boundary:

`w₁, …, wₙ ↦ α (ν, w₁, …, wₙ)`.

Another outward field multiplies it by a positive function, so its orientation depends on that of
`α` alone: it is the boundary orientation, outward normal first.

Mathlib has no manifold structure on the boundary of `W`, so the boundary is a manifold `M` of
one dimension less together with a map `j : M → W`, the inclusion of the boundary.

## Main definitions

* `Published.Manifold.boundaryFormAt`: the contraction at one point, an alternating form on a
  tangent space of the boundary.
* `Published.Manifold.boundaryForm`: the volume form of the boundary.

They are stated with `Published.Manifold.IsBoundaryInclusion`, for the map `j`, and
`Published.Manifold.IsOutwardField`, for the field `ν`.
-/

open Manifold Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] {n : ℕ}

/-- The map `j` is the inclusion of the manifold `M` as the boundary of the manifold `W`: it is a
smooth embedding, that is, a smooth topological embedding with injective differentials, its image
is the boundary of `W`, and the dimension of `W` is one more than that of `M`. -/
def IsBoundaryInclusion (j : M → W) : Prop :=
  ContMDiff I J ∞ j ∧ Topology.IsEmbedding j ∧ (∀ x, Function.Injective (mfderiv I J j x)) ∧
    range j = J.boundary W ∧ finrank ℝ E + 1 = finrank ℝ E'

/-- The vectors `ν x` form a smooth vector field of the manifold `W` along its boundary, included
by `j : M → W`, and point out of `W` at every point. -/
def IsOutwardField [IsManifold J ∞ W] (j : M → W) (ν : ∀ x, TangentSpace J (j x)) : Prop :=
  ContMDiff I J.tangent ∞ (fun x => (⟨j x, ν x⟩ : TangentBundle J W)) ∧
    ∀ x, PointsOutOf J (j x) (ν x)

variable {J}

/-- The contraction of an alternating form `a` of degree `n + 1` on the tangent space of `W` at
the boundary point `j x` with a tangent vector `v` of `W` at this point, restricted to the tangent
space of the boundary, which is that of `M` at `x`: the form
`(w₁, …, wₙ) ↦ a (v, dj w₁, …, dj wₙ)`.

See more: watanabe-smale-conjecture-disproof p.70
Convention: the boundary is a manifold `M` with a map `j : M → W`; `v` is any tangent vector, in the source a vector that points out of `W`. -/
def boundaryFormAt (j : M → W) (x : M) (a : TangentSpace J (j x) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ)
    (v : TangentSpace J (j x)) : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (a.curryLeft v).compLinearMap (mfderiv I J j x).toLinearMap

/-- The value of the contracted form. -/
theorem boundaryFormAt_apply (j : M → W) (x : M)
    (a : TangentSpace J (j x) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (v : TangentSpace J (j x))
    (w : Fin n → TangentSpace I x) :
    boundaryFormAt I j x a v w = a (Matrix.vecCons v fun i => mfderiv I J j x (w i)) :=
  rfl

variable {I}

/-- A volume form evaluated on vector fields that are smooth along a map is a smooth function. -/
theorem contMDiffAt_volumeForm_apply [FiniteDimensional ℝ E'] [IsManifold J ∞ W]
    (α : VolumeForm J W n) {j : M → W} {x₁ : M} (hj : ContMDiffAt I J ∞ j x₁)
    {U : Fin n → ∀ x, TangentSpace J (j x)}
    (hU : ∀ k, ContMDiffAt I J.tangent ∞ (fun x => (⟨j x, U k x⟩ : TangentBundle J W)) x₁) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => α.toFun (j x) fun k => U k x) x₁ := by
  let b := finBasis ℝ E'
  let c : Fin n → M → E' := fun k x => tangentCoordChange J (j x) (j x₁) (j x) (U k x)
  have hc : ∀ k, ContMDiffAt I 𝓘(ℝ, E') ∞ (c k) x₁ := fun k =>
    (Bundle.contMDiffAt_totalSpace.1 (hU k)).2
  have hs : ∀ᶠ x in 𝓝 x₁, j x ∈ (chartAt H' (j x₁)).source :=
    hj.continuousAt.eventually ((chartAt H' (j x₁)).open_source.mem_nhds (mem_chart_source _ _))
  have key : (fun x => α.toFun (j x) fun k => U k x) =ᶠ[𝓝 x₁] fun x =>
      ∑ r : Fin n → Fin (finrank ℝ E'), (∏ k, b.repr (c k x) (r k)) *
        α.toFun (j x) fun k => tangentCoordChange J (j x₁) (j x) (j x) (b (r k)) := by
    filter_upwards [hs] with x hx
    have hx' : j x ∈ (extChartAt J (j x₁)).source := by rwa [extChartAt_source]
    have hUc : ∀ k, U k x = tangentCoordChange J (j x₁) (j x) (j x) (c k x) := fun k =>
      ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source (j x), hx'⟩,
        mem_extChartAt_source (j x)⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source (j x)))).symm
    let β : E' [⋀^Fin n]→ₗ[ℝ] ℝ := AlternatingMap.compLinearMap (α.toFun (j x))
      (tangentCoordChange J (j x₁) (j x) (j x)).toLinearMap
    calc α.toFun (j x) (fun k => U k x) = β fun k => c k x :=
          congrArg (α.toFun (j x)) (funext hUc)
      _ = β.toMultilinearMap fun k => ∑ l, b.repr (c k x) l • b l := by
          simp only [b.sum_repr]; rfl
      _ = _ := by
          rw [MultilinearMap.map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [MultilinearMap.map_smul_univ]
          rfl
  refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_finsetSum fun r _ => ContMDiffAt.mul ?_ ?_)
    key
  · exact contMDiffAt_finsetProd fun k _ =>
      (b.coord (r k)).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x₁ (hc k)
  · exact ((α.contMDiffOn_coord (j x₁) fun k => b (r k)).contMDiffAt
      ((chartAt H' (j x₁)).open_source.mem_nhds (mem_chart_source _ _))).comp x₁ hj

/-- The vector field with constant coordinates `v` in the chart at `x₀` is smooth. -/
theorem contMDiffOn_tangentCoordChange_const [IsManifold I ∞ M] (x₀ : M) (v : E) :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, tangentCoordChange I x₀ x x v⟩ : TangentBundle I M))
      (chartAt H x₀).source := by
  refine (Bundle.Trivialization.contMDiffOn_section_baseSet_iff (n := ∞) (IB := I)
    (trivializationAt E (TangentSpace I) x₀)).2 (contMDiffOn_const (c := v) |>.congr fun x hx => ?_)
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  exact (tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source x⟩, hx'⟩).trans
    (tangentCoordChange_self hx')

/-- The differential of the inclusion of the boundary takes its values in the tangent space of
the boundary. -/
theorem IsBoundaryInclusion.mfderiv_mem_boundaryTangentSpace [IsManifold I ∞ M]
    [BoundarylessManifold I M] {j : M → W} (hj : IsBoundaryInclusion I J j) (x : M)
    (u : TangentSpace I x) : mfderiv I J j x u ∈ boundaryTangentSpace J (j x) := by
  have hr : {t : ℝ | extChartAt I x x + t • @id E u ∈ range I} ∈ 𝓝 (0 : ℝ) := by
    have hc : ContinuousAt (fun t : ℝ => extChartAt I x x + t • @id E u) 0 := by fun_prop
    refine hc.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  obtain ⟨δ, hδ, hδr⟩ := Metric.mem_nhds_iff.1 hr
  obtain ⟨ε, hε, hεt⟩ := exists_forall_mem_target (I := I) x (@id E u) (s := Metric.ball 0 δ) hδr
  have hJ : ∀ t ∈ Ioo (-min δ ε) (min δ ε),
      extChartAt I x x + t • @id E u ∈ (extChartAt I x).target := fun t ht =>
    hεt t ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_left δ ε)).trans_lt ht.1, ht.2.trans_le (min_le_left δ ε)⟩,
      (neg_le_neg (min_le_right δ ε)).trans_lt ht.1, ht.2.trans_le (min_le_right δ ε)⟩
  have hpos : 0 < min δ ε := lt_min hδ hε
  have h0 : Ioo (-min δ ε) (min δ ε) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hpos) hpos
  have hp := contMDiffOn_chartPath x (@id E u) hJ
  refine Submodule.subset_span ⟨min δ ε, hpos, j ∘ chartPath I x (@id E u),
    hj.1.comp_contMDiffOn hp, fun t _ => hj.2.2.2.1.le (mem_range_self _), by simp, ?_⟩
  have hd : mfderiv 𝓘(ℝ) I (chartPath I x (@id E u)) 0 (1 : ℝ) = u := by
    rw [← mfderivWithin_of_mem_nhds h0]
    exact mfderivWithin_chartPath x (@id E u) (mem_of_mem_nhds h0) hJ
      (isOpen_Ioo.uniqueDiffWithinAt (mem_of_mem_nhds h0))
  have hy : ∀ y, y = x → (mfderiv I J j y : E →L[ℝ] E') = mfderiv I J j x := by rintro y rfl; rfl
  have hpd : MDifferentiableAt 𝓘(ℝ) I (chartPath I x (@id E u)) 0 :=
    (hp.contMDiffAt h0).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (I'' := J) (g := j) 0
    (hj.1.contMDiffAt.mdifferentiableAt (by simp)) hpd (1 : ℝ)
  have hv := DFunLike.congr_fun (hy (chartPath I x (@id E u) 0) (chartPath_zero x (@id E u)))
    (mfderiv 𝓘(ℝ) I (chartPath I x (@id E u)) 0 (1 : ℝ))
  exact hcomp.trans (hv.trans (congrArg (mfderiv I J j x) hd))

/-- The contraction of a non-zero form of top degree with a vector outside a hyperplane is not zero
on the hyperplane. -/
theorem curryLeft_compLinearMap_ne_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n + 1) {L : E →ₗ[ℝ] E'}
    (hL : Function.Injective L) {a : E' [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ} (ha : a ≠ 0) {v : E'}
    (hv : v ∉ LinearMap.range L) : (a.curryLeft v).compLinearMap L ≠ 0 := by
  let e : Basis (Fin n) ℝ E := finBasisOfFinrankEq ℝ E hE
  have hli : LinearIndependent ℝ (Fin.cons (α := fun _ => E') v fun i => L (e i)) := by
    refine linearIndependent_finCons.2
      ⟨e.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL), fun h => hv ?_⟩
    exact Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_range_self L (e i)) h
  let b : Basis (Fin (n + 1)) ℝ E' := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hE'])
  have hb : ⇑b = Fin.cons (α := fun _ => E') v fun i => L (e i) :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  intro h0
  refine (AlternatingMap.map_basis_ne_zero_iff b a).2 ha ?_
  rw [hb]
  exact DFunLike.congr_fun h0 fun i => e i

/-- **The volume form of the boundary.**  Let `W` be a smooth manifold of dimension `n + 1` with
boundary, whose boundary is the manifold `M` with the inclusion `j : M → W`, let `α` be a volume
form of `W` and `ν` a smooth vector field along the boundary that points out of `W`.  The volume
form of the boundary is the contraction of `α` with `ν`: at the point `x` of `M` it is
`(w₁, …, wₙ) ↦ α (ν x, dj w₁, …, dj wₙ)`.  Its orientation is the boundary orientation, outward
normal first.

See more: watanabe-smale-conjecture-disproof p.70
Convention: the boundary is a manifold `M` with a smooth embedding `j` onto the boundary of `W`; `ν` is any smooth field that points out of `W`, not only a unit normal, and another one multiplies the form by a positive function. -/
def boundaryForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
    [IsManifold J ∞ W] [BoundarylessManifold I M] {j : M → W} (hj : IsBoundaryInclusion I J j)
    (α : VolumeForm J W (n + 1)) {ν : ∀ x, TangentSpace J (j x)} (hν : IsOutwardField I J j ν) :
    VolumeForm I M n where
  toFun x := boundaryFormAt I j x (α.toFun (j x)) (ν x)
  finrank_eq := Nat.succ_injective (hj.2.2.2.2.trans α.finrank_eq)
  ne_zero x := by
    refine curryLeft_compLinearMap_ne_zero (Nat.succ_injective (hj.2.2.2.2.trans α.finrank_eq))
      α.finrank_eq (L := (mfderiv I J j x).toLinearMap) (hj.2.2.1 x) (α.ne_zero (j x)) ?_
    rintro ⟨u, hu⟩
    exact (hν.2 x).2.1 (hu ▸ hj.mfderiv_mem_boundaryTangentSpace x u)
  contMDiffOn_coord x₀ v x hx := by
    have h := contMDiffAt_volumeForm_apply α hj.1.contMDiffAt (x₁ := x)
      (U := Fin.cons ν fun i x => mfderiv I J j x (tangentCoordChange I x₀ x x (v i)))
      (Fin.cases (hν.1 x) fun i =>
        ((hj.1.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x
          ((contMDiffOn_tangentCoordChange_const x₀ (v i)).contMDiffAt
            ((chartAt H x₀).open_source.mem_nhds hx))))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).contMDiffWithinAt
    exact congrArg (α.toFun (j y)) (funext (Fin.cases rfl fun _ => rfl))

end Published.Manifold
