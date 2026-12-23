/-
Framings of the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.StatementNotions.FlowCategory
import Canon.StatementNotions.FlowRealization
import Canon.Topology.StableSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Framings of the flow category of a diagram on the cube

The cube flow category is framed: its spaces of morphisms are embedded in Euclidean spaces, with
frames of their normal bundles. The flow category of a diagram on the cube covers the cube flow
category. Several morphisms of it lie over one morphism of the cube flow category; they are placed
side by side in the tube around its point, with its frame. This gives a framed embedding of the flow
category of the diagram, and then the construction of Cohen, Jones and Segal gives a space.

* `StatementNotions.FlowCategory.IsFramedFamily`: a smooth family of framed neat immersions.
* `StatementNotions.FlowCategory.IsIsotopy`: a smooth family of framed neat embeddings.
* `StatementNotions.FlowCategory.IsCubicalEmbedding`: an embedding over one of the cube flow category.
* `StatementNotions.IsFlowRealization F X`: the formal suspension `X` comes from the flow category of
  the diagram `F` in this way.
-/

universe u

open CategoryTheory
open scoped ContDiff

namespace StatementNotions

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

namespace FlowCategory

/-- The level of an object of the flow category: the number of ones of its vertex, plus `b`. -/
def level (b : ℕ) (x : FlowCategory F) : ℕ :=
  b + x.vertex.weight

/-- A point `ι(f)` of the space for every morphism `f` of the flow category. -/
abbrev PointMap (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) (d : Fin N → ℕ) : Type u :=
  ∀ ⦃x y : FlowCategory F⦄, (x ⟶ y) → FlowSpace d

/-- A family of vectors `φₖ(f)` for every morphism `f` of the flow category, with one vector for
every coordinate `k` of the spaces `ℝ^{dᵢ}`. -/
abbrev FrameMap (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) (d : Fin N → ℕ) : Type u :=
  ∀ ⦃x y : FlowCategory F⦄, (x ⟶ y) → (Σ i : Fin N, Fin (d i)) → FlowSpace d

/-- The rules by which the points `ι(f)` and the vectors `φₖ(f)` of all morphisms fit together.
Let `f` be a morphism from an object of level `m` to an object of level `l`.

* `ι(f)` and `φₖ(f)` lie in the part of the space between the levels `l` and `m`, and `φₖ(f)` is
  zero if `k` is not a coordinate of one of the spaces `ℝ^{dᵢ}` with `l ≤ i < m`.
* The point of a composite is the sum of the points, and its vectors are the sums of the vectors,
  which means that they are the vectors of the two morphisms, one after the other.
* The coordinates `rᵢ` of `ι(f)` are not negative, and for a level `i` strictly between `l` and `m`
  the coordinate `rᵢ` is zero if and only if `f` is a composite of two morphisms through an object
  of the level `i`. -/
def IsCoherent (b : ℕ) (ι : PointMap F d) (φ : FrameMap F d) : Prop :=
  ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    (ι f).IsBetween (y.level b) (x.level b) ∧
    (∀ k, (φ f k).IsBetween (y.level b) (x.level b)) ∧
    (∀ k, ¬ (y.level b ≤ k.1 ∧ k.1 < x.level b) → φ f k = 0) ∧
    (∀ ⦃z : FlowCategory F⦄ (h : y ⟶ z), ι (f ≫ h) = ι f + ι h ∧ φ (f ≫ h) = φ f + φ h) ∧
    (∀ i : Fin N, 0 ≤ ι f (.inl i)) ∧
    ∀ i : Fin N, y.level b < i → i < x.level b → (ι f (.inl i) = 0 ↔
      ∃ (z : FlowCategory F) (h : x ⟶ z) (h' : z ⟶ y), z.level b = i ∧ h ≫ h' = f)

/-- The conditions on a framed neat immersion at a point of a space of morphisms between the levels
`l` and `m`. The tangent space of the space of morphisms is `V`, the derivative of the immersion is
`D`, the image of the point is `v` and the vectors of the frame are `w k`.

* `D` is injective on `V`.
* If the coordinate `rᵢ` of `v` is zero, then the image of `V` contains the unit vector of this
  coordinate: it is perpendicular to the face of the space.
* The vectors of the frame are linearly independent modulo the image of `V`: they are a frame of the
  normal space. -/
def IsNeatAt (l m : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (D : (Fin n → ℝ) →L[ℝ] FlowSpace d)
    (v : FlowSpace d) (w : (Σ i : Fin N, Fin (d i)) → FlowSpace d) : Prop :=
  (∀ τ ∈ V, D τ = 0 → τ = 0) ∧
  (∀ i : Fin N, l < i → i < m → v (.inl i) = 0 →
    EuclideanSpace.single (.inl i) 1 ∈ V.map D.toLinearMap) ∧
  LinearIndependent ℝ fun k : {k : Σ i : Fin N, Fin (d i) // l ≤ k.1 ∧ k.1 < m} =>
    (V.map D.toLinearMap).mkQ (w k)

/-- A smooth family over the unit interval of framed neat immersions of a flow category. The spaces
of morphisms consist of permutohedra `P`, one for every sheet. On each of them the points `ι(f)` and
the vectors `φₖ(f)` are given by maps that are smooth on a neighbourhood of the product of the unit
interval and `P`. -/
def IsFramedFamily (b : ℕ) (ι : unitInterval → PointMap F d) (φ : unitInterval → FrameMap F d) :
    Prop :=
  (∀ t, IsCoherent b (ι t) (φ t)) ∧
    ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y), ∃ (U : Set (ℝ × (Fin n → ℝ)))
      (v : ℝ × (Fin n → ℝ) → FlowSpace d)
      (w : (Σ i : Fin N, Fin (d i)) → ℝ × (Fin n → ℝ) → FlowSpace d),
      IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ (∀ k, ContDiffOn ℝ ∞ (w k) U) ∧
        ∀ (t : unitInterval) (p : permutohedron (dropped x.vertex y.vertex)),
          (t.1, p.1) ∈ U ∧ v (t, p) = ι t (show x ⟶ y from (s, p)) ∧
          (∀ k, w k (t, p) = φ t (show x ⟶ y from (s, p)) k) ∧
          IsNeatAt (y.level b) (x.level b)
            (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)))
            (fderiv ℝ (fun q => v (t, q)) p) (v (t, p)) fun k => w k (t, p)

/-- An embedding: different morphisms between objects of the same two levels have different
points. -/
def IsEmbedding (b : ℕ) (ι : PointMap F d) : Prop :=
  ∀ ⦃x y x' y' : FlowCategory F⦄ (f : x ⟶ y) (f' : x' ⟶ y'), x.level b = x'.level b →
    y.level b = y'.level b → y.level b < x.level b → ι f = ι f' →
      (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩

/-- An **isotopy** of framed neat embeddings: a smooth family of framed neat immersions that are
embeddings at all times. -/
def IsIsotopy (b : ℕ) (ι : unitInterval → PointMap F d) (φ : unitInterval → FrameMap F d) : Prop :=
  IsFramedFamily b ι φ ∧ ∀ t, IsEmbedding b (ι t)

/-- The number `ε` is small enough and the number `R` is large enough: the morphisms `f` between
objects of the same two levels, together with numbers `cₖ` in `[-ε, ε]`, are embedded by the points
`ι(f) + ∑ cₖ φₖ(f)`, in the box in which the coordinates `rᵢ` lie in `[0, R)` and the other
coordinates in `(-R, R)`. The coordinate `rᵢ` is zero only if it is zero for `ι(f)`. -/
def IsThickening (b : ℕ) (ι : PointMap F d) (φ : FrameMap F d) (ε R : ℝ) : Prop :=
  0 < ε ∧ 0 < R ∧ ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (c : (Σ i : Fin N, Fin (d i)) → ℝ),
    y.level b < x.level b → (∀ k, |c k| ≤ ε) →
      (∀ κ, |flowTube ι φ f c κ| < R) ∧ (∀ i : Fin N, 0 ≤ flowTube ι φ f c (.inl i)) ∧
      (∀ i : Fin N, flowTube ι φ f c (.inl i) = 0 → ι f (.inl i) = 0) ∧
      ∀ ⦃x' y' : FlowCategory F⦄ (f' : x' ⟶ y') (c' : (Σ i : Fin N, Fin (d i)) → ℝ),
        x.level b = x'.level b → y.level b = y'.level b → (∀ k, |c' k| ≤ ε) →
          flowTube ι φ f c = flowTube ι φ f' c' →
            (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩ ∧
              ∀ k, y.level b ≤ k.1 → k.1 < x.level b → c k = c' k

/-- A **cubical embedding** `(ι, φ)` of the flow category of `F`: it lies over the embedding
`(ι₀, φ₀)` of the cube flow category, within the distance `δ`.

Let `f'` be the morphism of the cube flow category under a morphism `f`. Then `f` has the vectors of
`f'`, and its point is `ι₀(f') + ∑ cₖ φₖ(f')` for some numbers `cₖ` in `(-δ, δ)`. Different
morphisms between objects of the same two levels have different points. -/
def IsCubicalEmbedding (b : ℕ) (δ : ℝ) (ι₀ : PointMap (pointDiagram.{u} n) d)
    (φ₀ : FrameMap (pointDiagram.{u} n) d) (ι : PointMap F d) (φ : FrameMap F d) : Prop :=
  IsEmbedding b ι ∧ ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    φ f = φ₀ ((cubicalFlowCategory F).map x y f) ∧ ∃ c : (Σ i : Fin N, Fin (d i)) → ℝ,
      (∀ k, |c k| < δ) ∧ ι f = flowTube ι₀ φ₀ ((cubicalFlowCategory F).map x y f) c

end FlowCategory

open FlowCategory in
/-- The formal suspension `X` is a **Cohen–Jones–Segal realisation** of the flow category of a
diagram `F` on the cube, framed by way of the cube flow category.

Let `(ι₀, φ₀)` be a framed neat embedding of the cube flow category. A cubical neat embedding of the
flow category of `F` lies over it: its points lie in the tubes around the points `ι₀(f)`, and its
frame is pulled back from the cube. An isotopy `(ι, φ)` leads from it to another framed neat
embedding, a perturbation of the framed immersion that is pulled back from the cube. `X` is the
space that Cohen, Jones and Segal build from the perturbation, desuspended so that an object of the
cube with `i` ones gives a cell of dimension `i`.

A family of immersions that starts at the immersion pulled back from the cube itself gives a space
that is stably homotopy equivalent to `X`.

Convention: the grading of an object is the number of ones of its vertex; on the Khovanov flow category the source's grading is smaller by the number of negative crossings.

See more: lipshitz-sarkar-khovanov-homotopy-type p.39
See more: lipshitz-sarkar-khovanov-homotopy-type p.27
See more: lawson-lipshitz-sarkar-burnside p.23 -/
def IsFlowRealization (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) (X : Topology.FormalSuspension.{u}) : Prop :=
  ∃ (N b : ℕ) (d : Fin N → ℕ) (ι₀ : PointMap (pointDiagram.{u} n) d)
    (φ₀ : FrameMap (pointDiagram.{u} n) d) (δ T : ℝ) (ι : unitInterval → PointMap F d)
    (φ : unitInterval → FrameMap F d) (ε R : ℝ), b + n ≤ N ∧
      IsFramedFamily b (fun _ => ι₀) (fun _ => φ₀) ∧ IsThickening b ι₀ φ₀ δ T ∧
      IsIsotopy b ι φ ∧ IsCubicalEmbedding b δ ι₀ φ₀ (ι 0) (φ 0) ∧ IsThickening b (ι 1) (φ 1) ε R ∧
      X = ⟨flowRealization (level b) (ι 1) (φ 1) ε R, -(b + ∑ i, d i : ℤ)⟩

end StatementNotions
