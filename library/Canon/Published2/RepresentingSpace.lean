/-
The representing space of a sheaf on the smooth manifolds.
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Published2.Concordance
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The representing space of a sheaf

A sheaf on the smooth manifolds is for instance the sheaf of families of submanifolds: its elements
over `X` are the families with parameters in `X`, which are pulled back along smooth maps.  With the
families over the simplices Madsen and Weiss build a space that classifies the families over every
manifold up to concordance.

## Main definitions

* `Published2.RepresentingSpace.extendedSimplices`: the extended simplices as manifolds.
* `Published2.RepresentingSpace.simplicialSet F`: the simplicial set of the elements of `F` over the
  extended simplices.
* `Published2.RepresentingSpace.representingSpace F`: the representing space of `F`.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe w

noncomputable section

namespace Published2.RepresentingSpace

/-- The affine coordinates of an extended simplex are smooth. -/
theorem contMDiff_chart (n : ℕ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (ExtendedSimplex.chart n) :=
  fun x => (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
    Filter.univ_mem

/-- A point of an extended simplex depends smoothly on its affine coordinates. -/
theorem contMDiff_chart_symm (n : ℕ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (ExtendedSimplex.chart n).symm :=
  fun x => (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
    ((ExtendedSimplex.chart n).symm x))).contMDiffAt Filter.univ_mem

/-- The affine maps of the extended simplices are smooth. -/
theorem contMDiff_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ (ExtendedSimplex.map f) := by
  have h : ContMDiff (𝓡 m) (𝓡 m) ∞ fun t : ExtendedSimplex m =>
      (⟨ExtendedSimplex.chart m t, trivial⟩ : (ExtendedSimplex.cartesianSpace m).carrier) :=
    (ContMDiff.subtypeVal_comp_iff ⊤ _).1 (contMDiff_chart m)
  refine ((contMDiff_chart_symm n).comp (contMDiff_subtype_val.comp
    ((ContMDiffMap.contMDiff (ExtendedSimplex.cartesianMap f)).comp h))).congr fun t => ?_
  change _ = (ExtendedSimplex.chart n).symm (ExtendedSimplex.chart n (ExtendedSimplex.map f
    ((ExtendedSimplex.chart m).symm (ExtendedSimplex.chart m t))))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- The **extended simplices** `Δ^ℓ`, the hyperplanes `t 0 + ⋯ + t ℓ = 1`, as smooth manifolds
without boundary.  A monotone map of the vertices acts by the affine map that extends it.

See more: gmtw-homotopy-type-cobordism p.8 -/
def extendedSimplices : SimplexCategory ⥤ Concordance.Base where
  obj l := ⟨⟨EuclideanSpace ℝ (Fin l.len), EuclideanSpace ℝ (Fin l.len), 𝓡 l.len,
    ExtendedSimplex l.len⟩⟩
  map θ := (⟨ExtendedSimplex.map θ.toOrderHom, contMDiff_map _⟩ : C^∞⟮𝓡 _, _; 𝓡 _, _⟯)
  map_id l := ContMDiffMap.ext fun t => by
    change ExtendedSimplex.map (𝟙 l : l ⟶ l).toOrderHom t = t
    exact Subtype.ext (by simp [ExtendedSimplex.map])
  map_comp θ φ := ContMDiffMap.ext fun t => by
    change ExtendedSimplex.map (θ ≫ φ).toOrderHom t =
      ExtendedSimplex.map φ.toOrderHom (ExtendedSimplex.map θ.toOrderHom t)
    exact Subtype.ext (by simp [ExtendedSimplex.map, FunOnFinite.linearMap_comp])

variable (F : Concordance.Baseᵒᵖ ⥤ Type w)

/-- The simplicial set of the sheaf `F` on the smooth manifolds: its `ℓ`-simplices are the elements
of `F` over the extended simplex `Δ^ℓ`, and a monotone map of vertices acts by pullback.

See more: gmtw-homotopy-type-cobordism p.8
Convention: the sheaf condition plays no part in the construction and is not asked for. -/
def simplicialSet : SSet.{w} :=
  extendedSimplices.op ⋙ F

/-- The **representing space** `|F|` of the sheaf `F` on the smooth manifolds: the geometric
realisation of the simplicial set of its elements over the extended simplices.

See more: gmtw-homotopy-type-cobordism p.8
Convention: the sheaf condition plays no part in the construction and is not asked for. -/
def representingSpace : TopCat.{w} :=
  SSet.toTop.obj (simplicialSet F)

end Published2.RepresentingSpace

end
