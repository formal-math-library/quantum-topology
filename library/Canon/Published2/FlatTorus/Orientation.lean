/-
The standard orientation of the torus `ℝᵈ / ℤᵈ`, and the torus as a closed oriented manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The oriented torus

The torus `ℝᵈ / ℤᵈ` is a smooth manifold whose charts are local inverses of the projection
`ℝᵈ → ℝᵈ / ℤᵈ`.  The changes of charts are translations, so the standard orientation of `ℝᵈ`
passes to the torus.

## Main definitions

* `Published2.FlatTorus.orientation d`: the standard orientation of `ℝᵈ / ℤᵈ`.
* `Published2.FlatTorus.orientedTorus d`: the torus with this orientation, as a closed oriented
  manifold; for `d = 2` it is a closed oriented surface.
-/

open scoped Manifold

noncomputable section

namespace Published2.FlatTorus

/-- The **standard orientation** of the torus `ℝᵈ / ℤᵈ`: the charts are local inverses of the
projection `ℝᵈ → ℝᵈ / ℤᵈ`, so that the tangent space at every point is `ℝᵈ`, and it is given the
standard orientation of `ℝᵈ`.  The changes of charts are translations, whose derivative is the
identity, and so these orientations are locally constant.

See more: standard textbooks
Convention: the images of the standard basis vectors `e₀, …, e_{d-1}` of `ℝᵈ`, in this order, are a positive basis of every tangent space of the torus. -/
def orientation (d : ℕ) : Manifold.Orientation (𝓡 d) (Manifold.FlatTorus d) where
  toFun _ := (Manifold.Orientation.euclidean d).toFun 0
  locally_const x₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 d) x₀] with x hx
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)), fun v => ?_, ?_⟩
    · rw [Manifold.FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
      rfl
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin d)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) _

/-- The **oriented torus** of dimension `d`: the closed manifold `ℝᵈ / ℤᵈ` with its standard
orientation.  For `d = 2` this is the torus as a closed oriented surface.

See more: standard textbooks -/
def orientedTorus (d : ℕ) : BordismB.ClosedOrientedManifold d where
  carrier := Manifold.FlatTorus d
  orientation := orientation d

end Published2.FlatTorus
