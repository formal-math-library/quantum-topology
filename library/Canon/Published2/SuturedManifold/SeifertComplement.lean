import Canon.Knot.SeifertSurface
import Canon.Sutured.Basic

/-!
# The sutured manifold complementary to a Seifert surface

## Main definition

* `Published2.SuturedManifold.IsSeifertComplement γ oY L F j`: by the map `j`, the sutured manifold
  `(M, γ)` is what is left of the oriented 3-manifold `(Y, oY)` when a thickened Seifert surface `F`
  of the link `L` is removed.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}

/-- The sutured manifold `(M, γ)` is, by the map `j`, the **complement of the Seifert surface** `F`
of the link `L` in the oriented 3-manifold `Y`. The surface has a thickening `F × [-1, 1]` in `Y`,
in which it is the middle copy `F × {0}`. The map `j` is an oriented smooth embedding of `M` onto
the part of `Y` outside the interior of the thickening, and it carries `R₊` and `R₋` onto the two
outer copies of `F`; so the annuli are the remaining part `L × [-1, 1]` of the boundary.

See more: juhasz-floer-homology-surface p.4 ; kronheimer-mrowka-knots-sutures-excision p.29
Convention: a Seifert surface carries no orientation here, so either outer copy may be `R₊`; the thickening is a topological embedding, since its corners along `L` are rounded. -/
def IsSeifertComplement (γ : Sutured.SuturedManifold o) (oY : Manifold.Orientation (𝓡 3) Y)
    (L : Knot.Link (𝓡 3) Y n) (F : Set Y) (j : M → Y) : Prop :=
  L.IsSeifertSurface F ∧ (IsEmbedding j ∧ ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j ∧ o.Preserves oY j) ∧
    ∃ h : F × Icc (-1 : ℝ) 1 → Y, IsEmbedding h ∧ (∀ x, h (x, ⟨0, by norm_num⟩) = x) ∧
      range j = (h '' {p | (p.1 : Y) ∉ L.carrier ∧ |(p.2 : ℝ)| < 1})ᶜ ∧
      j '' γ.rPlus = h '' {p | (p.2 : ℝ) = 1} ∧ j '' γ.rMinus = h '' {p | (p.2 : ℝ) = -1}

end Published2.SuturedManifold
