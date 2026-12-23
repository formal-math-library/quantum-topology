import Canon.Other.Proofs.Knot.Framed.FramingNumber

/-!
# Kirby moves on framed links

The two moves on framed links in `ℝ³` that do not change the manifold obtained by surgery:
inserting or deleting a split unknot with framing `±1`, and sliding one component over another.
Each is defined from a standard local picture and closed under isotopy of framed links.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The closed cube `[-2, 2]³` in which a band is drawn. -/
def bandCube : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| ≤ 2}

/-- The straight segment `x = a`, `z = 0` crossing the cube in the direction of the `y`-axis. -/
def bandSide (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 = a ∧ |q 1| ≤ 2 ∧ q 2 = 0}

/-- The unit circle in the horizontal plane. -/
def horizontalUnitCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = 0}

namespace SpatialFramedLink

/-- The framing vectors push component `j` through an embedded annulus of width `ε` that misses
the other components, so that its outer edge is a parallel copy of the component. -/
def IsParallelWidth (L : SpatialFramedLink) (j : Fin L.numComponents) (ε : ℝ) : Prop :=
  0 < ε ∧
    (∀ s ∈ Set.Icc 0 ε, ∀ t,
      LinearIndependent ℝ ![deriv (L.pushOff j s) t, L.framing j t]) ∧
    (∀ s ∈ Set.Icc 0 ε, ∀ r ∈ Set.Icc 0 ε, ∀ t u,
      L.pushOff j s t = L.pushOff j r u → s = r ∧ ∃ m : ℤ, u = t + m) ∧
    ∀ k, k ≠ j → ∀ s ∈ Set.Icc 0 ε, ∀ t u, L.pushOff j s t ≠ L.curve k u

/-- The vector field `v` along the curve `γ` is a positive multiple of the chart's vertical
direction wherever the curve runs inside the image of the cube. -/
def IsVerticalInCube (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t, ∀ q ∈ bandCube, φ q = γ t →
    ∃ c : ℝ, 0 < c ∧ v t = c • fderiv ℝ φ q (EuclideanSpace.single 2 1)

/-- Away from the set `S`, wherever the curve `γ'` follows `γ` its vector field is a positive
multiple of that of `γ`. -/
def KeepsFraming (S : Set (EuclideanSpace ℝ (Fin 3)))
    (γ v γ' v' : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t s, γ' t ∉ S → γ' t = γ s → ∃ c : ℝ, 0 < c ∧ v' t = c • v s

/-- The `i`-th component of `L` is banded to a parallel copy of the `j`-th. In a chart the two
curves are the sides `x = -1` and `x = 1` of a flat band, with vertical framings; the new
component follows them outside the cube, keeping their framings, and inside stays in the plane of
the band, vertically framed, without crossing its middle line. The band does not meet the annulus
between the `j`-th component and its copy. -/
def IsBandedAlong (L L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (i j : Fin L.numComponents) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  i ≠ j ∧ L.IsParallelWidth j ε ∧
  ContDiff ℝ ∞ φ ∧ φ.Injective ∧ (∀ q, Function.Injective (fderiv ℝ φ q)) ∧
  (∀ k, k ≠ i → L'.curve (e k) = L.curve k ∧ L'.framing (e k) = L.framing k) ∧
  (∀ k, k ≠ i → Disjoint (Set.range (L.curve k)) (φ '' bandCube)) ∧
  φ ⁻¹' Set.range (L.curve i) ∩ bandCube = bandSide (-1) ∧
  φ ⁻¹' Set.range (L.pushOff j ε) ∩ bandCube = bandSide 1 ∧
  (∀ s ∈ Set.Ico 0 ε, ∀ t, ∀ q ∈ bandCube, q 2 = 0 → φ q ≠ L.pushOff j s t) ∧
  Set.range (L'.curve (e i)) \ φ '' bandCube =
    (Set.range (L.curve i) ∪ Set.range (L.pushOff j ε)) \ φ '' bandCube ∧
  φ ⁻¹' Set.range (L'.curve (e i)) ∩ bandCube ⊆ {q | q 1 ≠ 0 ∧ q 2 = 0} ∧
  IsVerticalInCube φ (L.curve i) (L.framing i) ∧
  IsVerticalInCube φ (L.pushOff j ε) (L.framing j) ∧
  IsVerticalInCube φ (L'.curve (e i)) (L'.framing (e i)) ∧
  KeepsFraming (φ '' bandCube) (L.curve i) (L.framing i) (L'.curve (e i)) (L'.framing (e i)) ∧
  KeepsFraming (φ '' bandCube) (L.pushOff j ε) (L.framing j) (L'.curve (e i)) (L'.framing (e i))

/-- Some component of `L` is banded to a parallel copy of another one to give `L'`. -/
def IsBandSlide (L L' : SpatialFramedLink) : Prop :=
  ∃ e i j ε φ, L.IsBandedAlong L' e i j ε φ

/-- Kirby's second move, the handle slide of one component over another.

-/
def IsHandleSlide (L L' : SpatialFramedLink) : Prop :=
  ∃ A B : SpatialFramedLink, L.IsIsotopicUnoriented A ∧ IsBandSlide A B ∧
    B.IsIsotopicUnoriented L'

/-- `B` consists of `A`, lying outside the closed ball of radius two, and the horizontal unit
circle with framing `+1` or `-1`. -/
def IsUnitCircleAdded (A B : SpatialFramedLink) : Prop :=
  ∃ e : Option (Fin A.numComponents) ≃ Fin B.numComponents,
    Set.range (B.curve (e none)) = horizontalUnitCircle ∧
    (B.framingNumber (e none) = 1 ∨ B.framingNumber (e none) = -1) ∧
    ∀ k, B.curve (e (some k)) = A.curve k ∧ B.framing (e (some k)) = A.framing k ∧
      ∀ t, 2 < ‖A.curve k t‖

/-- Kirby's first move in the inserting direction: a blow-up.

-/
def IsBlowUp (L L' : SpatialFramedLink) : Prop :=
  ∃ A B : SpatialFramedLink, L.IsIsotopicUnoriented A ∧ IsUnitCircleAdded A B
      ∧ B.IsIsotopicUnoriented L'

/-- A Kirby move: a blow-up, its inverse (a blow-down) or a handle slide.
-/
def IsKirbyMove (L L' : SpatialFramedLink) : Prop :=
  L.IsBlowUp L' ∨ L'.IsBlowUp L ∨ L.IsHandleSlide L'

/-- Kirby equivalence: a finite chain of Kirby moves and isotopies of framed links joins the
two links.

-/
def IsKirbyEquivalent (L L' : SpatialFramedLink) : Prop :=
  Relation.EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ A.IsKirbyMove B) L L'

end SpatialFramedLink
end Canon
