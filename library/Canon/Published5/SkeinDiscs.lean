/-
The value of skein categories on families of discs in a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonDiagram.Figure
import Canon.RibbonGraph.Surface.Induced
import Canon.RibbonGraph.Surface.Traced
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Skein categories on discs

Let `C` be a ribbon category.  A family of `r` disjoint discs in a surface `U` turns `r` objects of
`C` into an object of the skein category of `U`, with one coloured point in each disc, and `r`
morphisms into a morphism, with one coupon in each disc.  An isotopy of families moves the points
and so traces a ribbon tangle.  Together this is a functor from the fundamental groupoid of the
space of families to the functors from `C^r` to the skein category.

## Main definitions

* `Published5.SkeinDiscs.DiscFamily r U`: families of `r` disjoint discs in `U`, with the smooth
  compact-open topology.
* `Published5.SkeinDiscs.DiscFamily.points`, `Published5.SkeinDiscs.DiscFamily.coupons`: coloured
  points and coupons in the discs.
* `Published5.SkeinDiscs.strands`: the strands traced by a moving family.
* `Published5.SkeinDiscs.IsDiscValue k θ Φ`: the functor `Φ` has these values.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace Published5.SkeinDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A family of `r` disjoint discs in the oriented surface `U`: a smooth embedding of `r` disjoint
copies of the plane, which preserves the orientation.

See more: cooke-excision-skein-categories p.22 -/
structure DiscFamily (r : ℕ) (U : Opens M) where
  /-- The disc with number `i`. -/
  map : Fin r → ℝ × ℝ → M
  mem (i : Fin r) (p : ℝ × ℝ) : map i p ∈ U
  contMDiff (i : Fin r) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (map i)
  det_pos (i : Fin r) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (map i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det
  injective (i j : Fin r) (p q : ℝ × ℝ) (h : map i p = map j q) : i = j ∧ p = q

namespace DiscFamily

variable {r : ℕ} {U : Opens M}

/-- The smooth compact-open topology: a family is near `e` if on a compact set, in a chart, its
derivatives up to some order are near those of `e`. -/
instance : TopologicalSpace (DiscFamily r U) :=
  .generateFrom {S | ∃ (e : DiscFamily r U) (i : Fin r),
    ∃ c ∈ atlas (ℝ × ℝ) M, ∃ (K : Set (ℝ × ℝ)) (n : ℕ) (ε : ℝ),
      IsCompact K ∧ MapsTo (e.map i) K c.source ∧ 0 < ε ∧
        S = {e' | MapsTo (e'.map i) K c.source ∧ ∀ p ∈ K, ∀ m ≤ n,
          ‖iteratedFDeriv ℝ m (c ∘ e'.map i) p - iteratedFDeriv ℝ m (c ∘ e.map i) p‖ < ε}}

variable {C : Type u}

/-- The object with one point in each disc: the image of the centre `(1/2, 1/2)` of the unit square,
with the image of the first coordinate direction for its framing, the colour `X i` and the direction
upwards. -/
def points (e : DiscFamily r U) (X : Fin r → C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := range fun i => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map i)
    (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X i, true)
  finite := finite_range _
  mem_surface := by
    rintro _ ⟨i, rfl⟩
    exact e.mem i _
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    refine (map_ne_zero_iff _ (injective_of_det_pos (e.det_pos i _))).2 ?_
    exact fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [(e.injective i j _ _ h).1]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon diagram with one coupon in each disc: the coupon over the centre of the unit square
with the colour `f i` and one leg on each side. -/
def coupons (e : DiscFamily r U) {X Y : Fin r → C} (f : X ⟶ Y) : SurfaceFigure M C :=
  ⨆ i, (RibbonDiagramB.figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (X i, true))
    (FreeMonoidalCategory.of (Y i, true)) (f i))).toSurface.image (e.map i)

end DiscFamily

variable {r : ℕ} {U : Opens M} {C : Type u}

/-- The strand traced on the point in the disc `i` by the moving family `σ`: at the height `s` it is
over the place of the point at the time of this height. -/
def strand (σ : ℝ → Fin r → ℝ × ℝ → M) (i : Fin r) (s : ℝ) : M × ℝ :=
  (σ (SkeinCat.traced.time s) i (1 / 2, 1 / 2), s)

/-- The framing of this strand: the image of the first coordinate direction. -/
def framing (σ : ℝ → Fin r → ℝ × ℝ → M) (i : Fin r) (s : ℝ) : ℝ × ℝ × ℝ :=
  surfaceMapDeriv (σ (SkeinCat.traced.time s) i) (1 / 2, 1 / 2) (1, 0, 0)

variable [Category.{v} C]

/-- The ribbon diagram of these strands, with the colours `X i` and without coupons: its points with
their upward tangent vectors and their framings, as half-lines and half-planes. -/
def strands (σ : ℝ → Fin r → ℝ × ℝ → M) (X : Fin r → C) : SurfaceFigure M C :=
  ({z | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (strand σ i s, a • spaceDeriv (strand σ i) s 1,
      b • framing σ i s + c • spaceDeriv (strand σ i) s 1, X i)}, ∅)

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The functor `Φ` is the *value* of skein categories on the families of `r` discs in the surface
`U`.  A family of discs takes `r` objects of `C` to the points in the discs with these colours, and
`r` morphisms to the coupons in the discs with these colours.  An isotopy of families acts by the
ribbon tangle that it traces.

See more: cooke-excision-skein-categories p.31
See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.9 -/
structure IsDiscValue
    (Φ : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U)) : Prop where
  obj_obj (e : DiscFamily r U) (X : Fin r → C) :
    (Φ.obj ⟨e⟩).obj X = SkeinCat.obj k θ (e.points X)
  obj_map (e : DiscFamily r U) {X Y : Fin r → C} (f : X ⟶ Y) :
    ∃ T : SurfaceDiagram U (e.points X) (e.points Y), T.figure = e.coupons f ∧
      HEq ((Φ.obj ⟨e⟩).map f) (SkeinCat.homMk k θ T)
  map_app {e e' : DiscFamily r U} (γ : Path e e') (σ : ℝ → Fin r → ℝ × ℝ → M)
    (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2)
    (h : ∀ t : unitInterval, (γ t).map = σ t) (X : Fin r → C) :
    ∃ T : SurfaceDiagram U (e.points X) (e'.points X), T.figure = strands σ X ∧
      HEq ((Φ.map (FundamentalGroupoid.fromPath (.mk γ))).app X) (SkeinCat.homMk k θ T)

end Published5.SkeinDiscs
