import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- An affine map `g : E → F` of real topological vector spaces, `E` Hausdorff, is continuous on
the convex hull of a finite set `s`, with no continuity asked of `g` on the whole of `E`: the hull
lies in the finite-dimensional span of `s`, on which the linear part of `g` is continuous. -/
theorem continuousOn_affineMap_convexHull (g : E →ᵃ[ℝ] F) (s : Finset E) :
    ContinuousOn g (convexHull ℝ (s : Set E)) := by
  have hV : convexHull ℝ (s : Set E) ⊆ Submodule.span ℝ (s : Set E) :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ (s : Set E)).convex
  have hL : Continuous (g.linear.comp (Submodule.span ℝ (s : Set E)).subtype) :=
    LinearMap.continuous_of_finiteDimensional _
  have hφ : Continuous fun x : convexHull ℝ (s : Set E) =>
      (⟨x, hV x.2⟩ : Submodule.span ℝ (s : Set E)) :=
    continuous_subtype_val.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (convexHull ℝ (s : Set E)).domRestrict g =
      fun x : convexHull ℝ (s : Set E) =>
        g.linear.comp (Submodule.span ℝ (s : Set E)).subtype ⟨x, hV x.2⟩ + g 0 := by
    funext x
    exact congrFun g.decomp x
  rw [heq]
  exact (hL.comp hφ).add continuous_const

/-- A piecewise linear map `f : |K| → F` (in the sense of `IsPLMap`) is continuous for the
subspace topology on `|K|` (`E` Hausdorff). -/
theorem IsPLMap.continuous {K : SimplicialComplex ℝ E} {f : K.space → F} (hf : K.IsPLMap f) :
    Continuous f := by
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  have : Finite T.faces := hT.to_subtype
  let A : T.faces → Set K.space := fun s => Subtype.val ⁻¹' convexHull ℝ ((s : Finset E) : Set E)
  refine (locallyFinite_of_finite A).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    have hx : (x : E) ∈ T.space := by
      rw [hTK]
      exact x.2
    obtain ⟨s, hs, hxs⟩ := (mem_space_iff (K := T)).1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · intro s
    exact ((s : Finset E).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
      continuous_subtype_val
  · intro s
    obtain ⟨g, hg⟩ := hg s s.2
    exact ((continuousOn_affineMap_convexHull g s).comp continuous_subtype_val.continuousOn
      fun _ hx => hx).congr fun x hx => hg x hx

/-- The forward map of a PL homeomorphism `K ≃ L` is continuous (`E` Hausdorff). -/
theorem PLEquiv.continuous_toFun {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : PLEquiv K L) : Continuous e.toFun :=
  continuous_induced_rng.2 e.isPLMap_toFun.continuous

omit [T2Space E] in
/-- The inverse map of a PL homeomorphism `K ≃ L` is continuous (`F` Hausdorff). -/
theorem PLEquiv.continuous_invFun {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    [T2Space F] (e : PLEquiv K L) : Continuous e.invFun :=
  continuous_induced_rng.2 e.isPLMap_invFun.continuous

/-- The homeomorphism `|K| ≃ₜ |L|` given by a PL homeomorphism `e : K ≃ L`: the same bijection,
whose two maps are continuous by `PLEquiv.continuous_toFun` and `PLEquiv.continuous_invFun`
(`E` and `F` Hausdorff). -/
def PLEquiv.toHomeomorph {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    [T2Space F] (e : PLEquiv K L) : K.space ≃ₜ L.space where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

/-- The homeomorphism of a PL homeomorphism `e` has the underlying map `e.toFun`. -/
theorem PLEquiv.coe_toHomeomorph {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    [T2Space F] (e : PLEquiv K L) : ⇑e.toHomeomorph = e.toFun :=
  rfl

/-- The inverse of the homeomorphism of a PL homeomorphism `e` has the underlying map
`e.invFun`. -/
theorem PLEquiv.coe_toHomeomorph_symm {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    [T2Space F] (e : PLEquiv K L) : ⇑e.toHomeomorph.symm = e.invFun :=
  rfl

end Geometry.SimplicialComplex
