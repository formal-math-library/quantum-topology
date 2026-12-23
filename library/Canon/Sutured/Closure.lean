/-
Closures of sutured manifolds in the sense of Kronheimer and Mrowka.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Surface.Basic
import Canon.Sutured.Basic
import Canon.TopManifold.Boundary

/-!
# Closures of sutured manifolds

Let `(M, γ)` be a balanced sutured manifold and `T` a compact connected orientable surface with one
boundary circle for each suture.  Gluing `[-1, 1] × T` to `M` along the annuli gives a manifold with
two closed boundary surfaces `R̄₊ = R₊(γ) ∪ {1} × T` and `R̄₋ = R₋(γ) ∪ {-1} × T`, and identifying
them gives a closed manifold `Y` with a surface `R̄`, a closure of `(M, γ)`.

A closure is recorded by the maps of the two pieces into `Y`.  They are injective away from either
of the two surfaces, they agree only where the gluing says so, and each surface goes bijectively
onto `R̄`; so they determine the diffeomorphism `h : R̄₊ → R̄₋`, and `Y` is the quotient of the
pieces.  The class of `R̄` is recorded by a map `dual : Y → S¹` of which `R̄` is a regular fibre.

Monopole homology is defined from closures that meet two conditions on `T`: `R̄` has genus at least
two, and a closed curve on `T` has non-separating copies in `R̄₊` and `R̄₋`.  For instanton homology
genus one suffices.

## Main definitions

* `Sutured.SuturedManifold.Closure γ oY g`: closures of `(M, γ)` on the oriented manifold `(Y, oY)`;
  if `g` is positive, `(M, γ)` is balanced, `Y` is closed and both conditions hold, for genus at
  least `g`.
* `Sutured.SuturedManifold.Closure.surface`: the surface `R̄`.
* `Sutured.SuturedManifold.Closure.fibreSurface`: the same with the function.
* `Sutured.SuturedManifold.Closure.genus`: its genus.
* `Sutured.SuturedManifold.Closure.HasNonseparatingCurve`: the second of the two conditions on
  the auxiliary surface.
-/

open scoped Manifold ContDiff
open Module Set Topology
open InstantonFloer.Admissible (FibreSurface)

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- The corners `∂A(γ)`: the edges `t = ±1` of the annuli. -/
def corners (γ : SuturedManifold o) : Set M :=
  ⋃ i, γ.collar i '' {p | p.2 = 1 ∨ p.2 = -1}

/-- A closure `(Y, R̄)` of the sutured manifold `(M, γ)` on the oriented 3-manifold `(Y, oY)`.  The
auxiliary surface `T` is compact, connected and orientable, with one boundary circle for each
suture.  The product `[-1, 1] × T` is glued to `M` along the annuli, height to height, which puts
`{1} × ∂T` on the edges next to `R₊`, and the two closed surfaces so obtained are identified.  The
orientation of `M` is that of `Y`.  The surface `R̄`, with the orientation of `R₊`, is given as the
regular fibre over `1` of the circle-valued function `dual`, which increases in the direction that
leaves `M` through `R₊`.

For `g = 2` these are the closures of the source: `(M, γ)` is balanced, `Y` is closed, (C1) `R̄` has
genus at least `g`, and (C2) a simple closed curve on `T` has non-separating copies at the top and at
the bottom.  Those of instanton homology have `g = 1`.  The default `g = 0`, outside the source's
domain, is the construction alone, before any condition on `T`; there `γ.IsBalanced`, the closedness
of `Y`, `2 ≤ C.genus` and `C.HasNonseparatingCurve` are hypotheses where needed.

See more: kronheimer-mrowka-knots-sutures-excision p.19
Convention: `g = 2` is p. 19, `g = 1` p. 44; default 0, outside the source's domain, drops balance, closedness, (C1), (C2). `T`, the gluing (height to height) and `h`, fixed by the maps, are topological; `M → Y` is smooth off `∂A`. `R̄` is a regular fibre of a map to `S¹`, which exists, unique up to homotopy. -/
structure Closure (γ : SuturedManifold o) (oY : Manifold.Orientation I Y) (g : ℕ := 0) where
  /-- The auxiliary surface `T`. -/
  T : Type
  /-- Its topology. -/
  [topT : TopologicalSpace T]
  /-- The genus of `T`. -/
  genusT : ℕ
  /-- `T` is compact, connected and orientable of this genus, with one boundary circle for each
  suture. -/
  isOfType : Surface.IsOfType T genusT γ.numAnnuli 0
  /-- The boundary circle of `T` that is glued to the `i`-th annulus. -/
  edge : Fin γ.numAnnuli → C(Circle, T)
  /-- The boundary circles are embedded. -/
  edge_isEmbedding : ∀ i, IsEmbedding (edge i)
  /-- Different sutures get different circles. -/
  edge_disjoint : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j))
  /-- The circles make up the boundary of `T`. -/
  boundary_eq : TopManifold.boundary 2 T = ⋃ i, range (edge i)
  /-- The map of `M` to `Y`. -/
  inclM : C(M, Y)
  /-- The map of `[-1, 1] × T` to `Y`. -/
  inclT : C(Icc (-1 : ℝ) 1 × T, Y)
  /-- The annuli `[-1, 1] × ∂T` are glued to the annuli of `γ`. -/
  glue : ∀ i z (t : Icc (-1 : ℝ) 1), inclT (t, edge i z) = inclM (γ.collar i (z, (t : ℝ)))
  /-- The two pieces fill `Y`. -/
  cover : range inclM ∪ range inclT = univ
  /-- Away from `R₋` no two points of `M` are identified. -/
  injOn_inclM_plus : InjOn inclM γ.rMinusᶜ
  /-- Away from `R₊` no two points of `M` are identified. -/
  injOn_inclM_minus : InjOn inclM γ.rPlusᶜ
  /-- Away from `{-1} × T` no two points of the product are identified. -/
  injOn_inclT_plus : InjOn inclT {p | (p.1 : ℝ) ≠ -1}
  /-- Away from `{1} × T` no two points of the product are identified. -/
  injOn_inclT_minus : InjOn inclT {p | (p.1 : ℝ) ≠ 1}
  /-- Away from the bottom the pieces meet only in the annuli. -/
  meet_plus : ∀ x ∉ γ.rMinus, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ -1 → ∀ y,
    inclM x = inclT (t, y) → ∃ i z, y = edge i z ∧ x = γ.collar i (z, (t : ℝ))
  /-- Away from the top the pieces meet only in the annuli. -/
  meet_minus : ∀ x ∉ γ.rPlus, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ 1 → ∀ y,
    inclM x = inclT (t, y) → ∃ i z, y = edge i z ∧ x = γ.collar i (z, (t : ℝ))
  /-- The top surface and the bottom surface have one image. -/
  top_eq_bottom : inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1} =
    inclM '' γ.rMinus ∪ inclT '' {p | (p.1 : ℝ) = -1}
  /-- The map of `M` is smooth off the corners. -/
  contMDiffOn_inclM : ContMDiffOn (𝓡∂ 3) I ∞ inclM γ.cornersᶜ
  /-- Off the corners the differential carries positive bases to positive bases. -/
  positive : ∀ x ∉ γ.corners,
    ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x))
      (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace I (inclM x))),
      b.orientation = o.toFun x ∧ b'.orientation = oY.toFun (inclM x) ∧
        ∀ j, b' j = mfderiv (𝓡∂ 3) I inclM x (b j)
  /-- A circle-valued function dual to `R̄`. -/
  dual : Y → ℂ
  /-- It is smooth. -/
  contMDiff_dual : ContMDiff I 𝓘(ℝ, ℂ) ∞ dual
  /-- It has values in the circle. -/
  norm_dual : ∀ y, ‖dual y‖ = 1
  /-- Its fibre over `1` is `R̄`. -/
  dual_eq_one : ∀ y, dual y = 1 ↔ y ∈ inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1}
  /-- The fibre is regular. -/
  dual_regular : ∀ y, dual y = 1 → Manifold.angularForm I dual y ≠ 0
  /-- It increases outwards along `R₊`. -/
  dual_outward : ∀ x ∈ γ.rPlus \ γ.annuli, ∀ ν : TangentSpace (𝓡∂ 3) x,
    Manifold.IsOutwardPointing (𝓡∂ 3) x ν →
      0 < Manifold.angularForm I dual (inclM x) (fun _ => mfderiv (𝓡∂ 3) I inclM x ν)
  /-- Condition (C1), asked for if `g` is positive: the genus of `R̄`, which is `1 - χ(R̄) / 2`, is
  at least `g`. -/
  le_genus : 0 < g → (g : ℤ) ≤ 1 - AlgebraicTopology.eulerCharacteristic
    ↥(inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1}) / 2 := by simp
  /-- Condition (C2), asked for if `g` is positive: a simple closed curve off the boundary of `T`
  has copies at the top and at the bottom that do not separate `R̄`. -/
  exists_nonseparating : 0 < g → ∃ c : C(Circle, T),
    IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 T) ∧
      IsConnected ((inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1}) \
        inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
      IsConnected ((inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1}) \
        inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c}) := by simp
  /-- The sutured manifold is balanced, if `g` is positive. -/
  balanced : 0 < g → γ.IsBalanced := by simp
  /-- The manifold `Y` is closed, if `g` is positive. -/
  closed : 0 < g → CompactSpace Y ∧ T2Space Y ∧ BoundarylessManifold I Y := by simp

/-- The topology of the auxiliary surface of a closure. -/
instance Closure.instTopologicalSpace {γ : SuturedManifold o} {oY : Manifold.Orientation I Y}
    {g : ℕ} (C : γ.Closure oY g) : TopologicalSpace C.T :=
  C.topT

namespace Closure

variable {γ : SuturedManifold o} {oY : Manifold.Orientation I Y} {g : ℕ} (C : γ.Closure oY g)

/-- The closed surface `R̄ ⊆ Y`, the common image of `R₊ ∪ {1} × T` and `R₋ ∪ {-1} × T`. -/
def surface : Set Y :=
  C.inclM '' γ.rPlus ∪ C.inclT '' {p | (p.1 : ℝ) = 1}

/-- The genus of `R̄`, from its Euler characteristic `2 - 2g`.

See more: kronheimer-mrowka-knots-sutures-excision p.19
Convention: if the sutured manifold is not balanced, outside the source's domain, `R̄` may have several components, and the value is `1 - χ(R̄) / 2` there too. -/
def genus : ℤ :=
  1 - AlgebraicTopology.eulerCharacteristic C.surface / 2

/-- Condition (C2): the auxiliary surface has a simple closed curve off its boundary whose copies
at the top and at the bottom are non-separating in `R̄₊` and `R̄₋`; both surfaces are identified
with `R̄`.

See more: kronheimer-mrowka-knots-sutures-excision p.19
Convention: the curve is a topological embedding in the interior of `T`. -/
def HasNonseparatingCurve : Prop :=
  ∃ c : C(Circle, C.T), IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
    IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
    IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c})

/-- The surface `R̄` with the orientation of `R₊`.

See more: kronheimer-mrowka-knots-sutures-excision p.19
Convention: the orientation is carried by the circle-valued function of the closure, which increases where one leaves `M` through `R₊`; it has `R̄` as a regular fibre and is unique up to homotopy. -/
def fibreSurface : FibreSurface I Y :=
  .ofMap C.contMDiff_dual C.norm_dual C.dual_regular

/-- Its points are those of `R̄`. -/
theorem carrier_fibreSurface : C.fibreSurface.carrier = C.surface :=
  Set.ext C.dual_eq_one

/-- Where a surface is asked for, a closure stands for `R̄`. -/
instance : CoeOut (γ.Closure oY g) (FibreSurface I Y) :=
  ⟨fibreSurface⟩

/-- So does the function of the closure. -/
instance : CoeDep (Y → ℂ) C.dual (FibreSurface I Y) :=
  ⟨C.fibreSurface⟩

end Closure

end Sutured.SuturedManifold
