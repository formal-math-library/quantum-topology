/-
The sutured manifold complementary to a Seifert surface.
-/
import Canon.Knot.SeifertSurface
import Canon.Sutured.Basic

/-!
# The sutured manifold complementary to a Seifert surface

Let `F` be a Seifert surface of the oriented link `L` in a closed oriented 3-manifold `Y`.  Thicken
`F` to a product `F × [-1, 1]` and remove the interior.  What is left is a sutured manifold `Y(F)`:
its annuli are `L × [-1, 1]` and its sutures are the components of `L`, and the two copies
`F × {-1}` and `F × {1}` of `F` are `R₊` and `R₋`.

## Main definition

* `Published5.IsSeifertComplement oY L F γ j`: by the map `j` the sutured manifold `(M, γ)` is
  `Y(F)`.
-/

open scoped Manifold ContDiff
open Set Topology Sutured

namespace Published5

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- By the map `j` the sutured manifold `(M, γ)` is the sutured manifold `Y(F)` **complementary to
the Seifert surface** `F` of the oriented link `L` in the closed oriented 3-manifold `(Y, oY)`.

The map `j` embeds `M` smoothly in `Y`, with its orientation, onto the complement of the interior of
a thickened surface, the image of an embedding `θ` of `F × [-1, 1]` that is the identity on
`F × {0}`.  The annuli of `M` go onto `L × [-1, 1]`, the surface `R₊` onto `F × {-1}` and `R₋` onto
`F × {1}`, and there are no tori.  Every suture goes onto a component of the link, with its
direction.

See more: juhasz-floer-homology-surface p.2 ; juhasz-floer-homology-surface p.3 ; juhasz-floer-homology-surface p.4
Convention: the sutured manifold is given by its embedding in Y; the thickening is continuous, as M has no corners along the boundary of F × {-1, 1}; L is the oriented boundary of F for the normal in the direction of [-1, 1], so that the sutures run as the boundary of R₊; Y need not be connected. -/
structure IsSeifertComplement (oY : Manifold.Orientation (𝓡 3) Y) (L : Knot.Link (𝓡 3) Y n)
    (F : Set Y) (γ : SuturedManifold o) (j : M → Y) : Prop where
  /-- The map `j` is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  /-- It is injective. -/
  injective : Function.Injective j
  /-- Its differential is invertible and preserves orientation. -/
  preserves : o.Preserves oY j
  /-- The manifold is the complement of the thickened surface. -/
  exists_thickening : ∃ θ : F × Icc (-1 : ℝ) 1 → Y, IsEmbedding θ ∧
    (∀ x, θ (x, ⟨0, by norm_num⟩) = x) ∧ range j = (interior (range θ))ᶜ ∧
      j '' γ.annuli = θ '' {p | (p.1 : Y) ∈ L.carrier} ∧
        j '' γ.rPlus = θ '' {p | (p.2 : ℝ) = -1} ∧ j '' γ.rMinus = θ '' {p | (p.2 : ℝ) = 1}
  /-- The sutures are the components of the link, with their directions. -/
  exists_equiv : ∃ e : Fin γ.numAnnuli ≃ Fin n, ∀ i, ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧
    ∀ t, j (γ.suture i (Circle.exp t)) = L (e i) (φ t)
  /-- There are no tori. -/
  tori_eq_empty : γ.tori = ∅
  /-- The set `F` is a Seifert surface of the link. -/
  isSeifertSurface : L.IsSeifertSurface F

end Published5
