/-
Connected sums of 3-manifolds with coloured ribbon graphs, away from the graphs or along edges.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Manifold.Orientation.Euclidean
import Canon.RibbonGraph.InManifold
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Sums of triples along spheres

A triple `(M, T, w)` is an oriented 3-manifold `M` with a coloured ribbon graph `T` and a class `w`
of `H¹(M ∖ T; G)`.  Two triples have a connected sum along balls that do not meet the graphs, and
one along balls that meet the graphs in unknotted arcs of one colour, parts of two edges.  When the
two balls lie in one triple, the same gluing gives a sum of this triple with itself, which has one
handle more.

## Main definitions

* `Published5.IsSphereSum X T₁ w₁ T₂ w₂ T w`: the triple `(M, T, w)` is a connected sum of
  `(M₁, T₁, w₁)` and `(M₂, T₂, w₂)`, away from the graphs when `X` is `none`, and along an edge of
  each of them when `X` is their colour.
* `Published5.IsSelfSum X T₁ w₁ T w`: the triple `(M, T, w)` is `(M₁, T₁, w₁)` with two balls cut
  out and the two boundary spheres glued.
-/

universe u

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open RibbonGraphB AlgebraicTopology

namespace IsSphereSum

/-- The straight ribbon of space through the origin in the direction `p`, of the colour `X` and
framed by the vector `v` all along; nothing when `X` is `none`.  As in `RibbonGraphB.InManifold`, a
direction comes with its positive multiples, and a framing vector with its positive multiples and
their sums with multiples of the direction. -/
def line {C : Type*} (X : Option C) (p v : EuclideanSpace ℝ (Fin 3)) :
    Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ Y ∈ X, ∃ t : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨t • p, a • p, b • v + c • p, Y⟩}

variable {C : Type*} [Category C]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `i` embeds space, with its standard orientation, as an open ball of the oriented
manifold `(M, o)`: it is a smooth open embedding and preserves the orientations. -/
def IsBall [IsManifold I ∞ M] (o : Manifold.Orientation I M) (i : EuclideanSpace ℝ (Fin 3) → M) :
    Prop :=
  IsLocalDiffeomorph (𝓡 3) I ∞ i ∧ Function.Injective i ∧
    (Manifold.Orientation.euclidean 3).Preserves o i

variable (I) in
/-- The ribbons `S` of `M₁`, moved by the map `j` into `M`: the points are moved by `j`, the
directions and the framings by its differential, and the colours are kept. -/
def move (I₁ : ModelWithCorners ℝ E₁ H₁) (j : M₁ → M)
    (S : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C)) :
    Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) :=
  (fun z => ⟨j z.1, mfderiv I₁ I j z.1 z.2.1, mfderiv I₁ I j z.1 z.2.2.1, z.2.2.2⟩) '' S

/-- In the ball `i`, the figure `F`, a set of coloured framed ribbons and a set of coupons, is one
straight arc: in the coordinates of the ball, its ribbons there are those of the line in the
direction `p` with the colour `X` and the framing `v`, and it has no coupons there.  When `X` is
`none`, the ball does not meet `F`. -/
def IsArc (i : EuclideanSpace ℝ (Fin 3) → M)
    (F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C))
    (X : Option C) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  {z ∈ F.1 | z.1 ∈ range i} = move I (𝓡 3) i (line X p v) ∧
    ∀ w ∈ F.2, Disjoint (range w.1) (range i)

variable (I) in
/-- The part of the figure `F` outside the set `K`, moved by the map `j` into the manifold `M`: the
points of its ribbons which are not in `K`, with their directions, framings and colours, and its
coupons which do not meet `K`. -/
def outside (F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C)) (K : Set M₁) (j : M₁ → M) :
    Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C) :=
  (move I I₁ j {z ∈ F.1 | z.1 ∉ K}, (fun w => (j ∘ w.1, w.2)) '' {w ∈ F.2 | Disjoint (range w.1) K})

/-- The class `w` of the complement of `P` in `M₁` and the class `w'` of the complement of `Q` in
`M` agree outside the set `K` of `M₁`, which the map `j` embeds in `M`: `w` and the pull-back of
`w'` along `j` have the same restriction to the complement of `P ∪ K`. -/
def AgreeOutside {G : Type*} [AddCommGroup G] {M₁ M : Type u} [TopologicalSpace M₁]
    [TopologicalSpace M] (K : Set M₁) (j : M₁ → M) {P : Set M₁} {Q : Set M}
    (w : singularCohomologyB ℤ ↥Pᶜ G 1) (w' : singularCohomologyB ℤ ↥Qᶜ G 1) : Prop :=
  ∃ (ι : C(↥(P ∪ K)ᶜ, ↥Pᶜ)) (κ : C(↥(P ∪ K)ᶜ, ↥Qᶜ)),
    (∀ x, (ι x : M₁) = x) ∧ (∀ x, (κ x : M) = j x) ∧
      singularCohomologyB.map ℤ G 1 ι w = singularCohomologyB.map ℤ G 1 κ w'

end IsSphereSum

open IsSphereSum

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The oriented manifold `(M, o)` is made of `(M₁, o₁)` without the ball `i₁ (ball 0 1)` and of
`(M₂, o₂)` without the ball `i₂ (ball 0 1)`, which the maps `j₁` and `j₂` embed in `M`, with the two
boundary spheres glued by `i₁ x ↦ i₂ x`.

The first of the two balls reverses the orientation and the second preserves it.  Away from the
centre `i₁ 0`, `j₁` is a smooth open embedding which preserves the orientation, and likewise `j₂`
away from `i₂ 0`; their images cover `M` and meet in the image of the punctured ball
`i₁ (ℝ³ ∖ {0})`, and there `j₁ (i₁ x) = j₂ (i₂ (x / ‖x‖²))`.  This is the description of a connected
sum in `Manifold3.IsConnectedSum`. -/
def IsSphereSum.IsGluing (o₁ : Manifold.Orientation I₁ M₁) (o₂ : Manifold.Orientation I₂ M₂)
    (o : Manifold.Orientation I M) (i₁ : EuclideanSpace ℝ (Fin 3) → M₁)
    (i₂ : EuclideanSpace ℝ (Fin 3) → M₂) (j₁ : M₁ → M) (j₂ : M₂ → M) : Prop :=
  IsBall (-o₁) i₁ ∧ IsBall o₂ i₂ ∧
    IsLocalDiffeomorphOn I₁ I ∞ j₁ {i₁ 0}ᶜ ∧ InjOn j₁ {i₁ 0}ᶜ ∧
    IsLocalDiffeomorphOn I₂ I ∞ j₂ {i₂ 0}ᶜ ∧ InjOn j₂ {i₂ 0}ᶜ ∧
    (∀ x, x ≠ i₁ 0 → o₁.PreservesAt o j₁ x) ∧ (∀ y, y ≠ i₂ 0 → o₂.PreservesAt o j₂ y) ∧
    j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
    j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
    ∀ x, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))

/-- The triple `(M, T, w)` is a **connected sum** of the triples `(M₁, T₁, w₁)` and
`(M₂, T₂, w₂)`, each an oriented 3-manifold with a coloured ribbon graph and a class of the
complement of the graph.  A ball of `M₁` and a ball of `M₂` are cut out, and the two boundary
spheres are glued.  When `X` is `none`, the balls do not meet the graphs, and `T = T₁ ⊔ T₂`.  When
`X` is a colour, each ball meets its graph in an unknotted arc, a part of an edge of this colour,
and `T` is the connected sum of `T₁` and `T₂` along the two edges.

In full: there are balls `i₁ : ℝ³ → M₁` and `i₂ : ℝ³ → M₂`, maps `j₁ : M₁ → M` and `j₂ : M₂ → M`,
and vectors `p` and `v` of space, such that

* `M` consists of `M₁` and `M₂` without the two balls, glued along the boundary spheres
  (`Published5.IsSphereSum.IsGluing`);
* `T₁` runs through the first ball in the direction `p`, and `T₂` through the second ball in the
  direction `-p`, both framed by `v`, or neither meets its ball (`Published5.IsSphereSum.IsArc`).
  So where `T₁` runs into its ball, `T₂` runs out of its ball;
* `T` consists of the part of `T₁` outside the first ball and of the part of `T₂` outside the
  second ball, joined along the sphere;
* `w` restricts to `w₁` outside the first ball and to `w₂` outside the second ball.

See more: costantino-geer-patureau-surgery-non-semisimple p.12
See more: costantino-geer-patureau-surgery-non-semisimple p.26
Convention: `X` is `none` on p. 12 and the colour of the two edges on p. 26; the classes need not be compatible with the colours; balls are charts on all of `ℝ³`, glued by the inversion in the unit sphere. -/
def IsSphereSum (X : Option C)
    (T₁ : InManifold C o₁) (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1)
    (T₂ : InManifold C o₂) (w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1)
    (T : InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) : Prop :=
  ∃ (i₁ : EuclideanSpace ℝ (Fin 3) → M₁) (i₂ : EuclideanSpace ℝ (Fin 3) → M₂)
    (j₁ : M₁ → M) (j₂ : M₂ → M) (p v : EuclideanSpace ℝ (Fin 3)),
    IsGluing o₁ o₂ o i₁ i₂ j₁ j₂ ∧ IsArc i₁ T₁.figure X p v ∧ IsArc i₂ T₂.figure X (-p) v ∧
    T.figure = outside I T₁.figure (i₁ '' ball 0 1) j₁ ⊔ outside I T₂.figure (i₂ '' ball 0 1) j₂ ∧
    AgreeOutside (i₁ '' ball 0 1) j₁ w₁ w ∧ AgreeOutside (i₂ '' ball 0 1) j₂ w₂ w

/-- The oriented manifold `(M, o)` is `(M₁, o₁)` without the disjoint balls `i₁ (ball 0 1)` and
`i₂ (ball 0 1)`, mapped to `M` by `j`, with the two boundary spheres glued by `i₁ x ↦ i₂ x`.

The first of the two balls reverses the orientation and the second preserves it.  Away from the two
centres `i₁ 0` and `i₂ 0`, `j` is an orientation-preserving local diffeomorphism onto `M`, and two
different points have the same image exactly when they are `i₁ a` and `i₂ (a / ‖a‖²)` for some
`a ≠ 0`. -/
def IsSelfSum.IsGluing (o₁ : Manifold.Orientation I₁ M₁) (o : Manifold.Orientation I M)
    (i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁) (j : M₁ → M) : Prop :=
  IsBall (-o₁) i₁ ∧ IsBall o₁ i₂ ∧ Disjoint (range i₁) (range i₂) ∧
    IsLocalDiffeomorphOn I₁ I ∞ j {i₁ 0, i₂ 0}ᶜ ∧
    (∀ x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁), o₁.PreservesAt o j x) ∧
    j '' {i₁ 0, i₂ 0}ᶜ = univ ∧
    ∀ x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁), ∀ y ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁), j x = j y ↔ x = y ∨
      ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧
        (x = i₁ a ∧ y = i₂ (EuclideanGeometry.inversion 0 1 a) ∨
          y = i₁ a ∧ x = i₂ (EuclideanGeometry.inversion 0 1 a))

/-- The triple `(M, T, w)` is a **connected sum of the triple `(M₁, T₁, w₁)` with itself**, in other
words the result of a 1-surgery: two disjoint balls of `M₁` are cut out, and the two boundary
spheres are glued.  When `X` is a colour, each ball meets `T₁` in an unknotted arc, a part of an
edge of this colour.  So two balls with one arc each are replaced by a handle `S² × [0, 1]` with two
ribbons `{p, -p} × [0, 1]`.  When `X` is `none`, the balls do not meet `T₁`.

In full: there are balls `i₁, i₂ : ℝ³ → M₁`, a map `j : M₁ → M`, and vectors `p` and `v` of space,
such that

* `M` consists of `M₁` without the two balls, glued along the boundary spheres
  (`Published5.IsSelfSum.IsGluing`);
* `T₁` runs through the first ball in the direction `p` and through the second ball in the direction
  `-p`, both times framed by `v`, or it meets neither (`Published5.IsSphereSum.IsArc`);
* `T` is the part of `T₁` outside the two balls, joined along the sphere;
* `w` restricts to `w₁` outside the two balls.  The value of `w` on the curves through the handle
  is free.

See more: bcgp-non-semisimple-tqft p.22
Convention: `X` is the colour of the two arcs, or `none` for a surgery away from the graph; the classes need not be compatible with the colours; balls are charts on all of `ℝ³`, glued by the inversion in the unit sphere. -/
def IsSelfSum (X : Option C)
    (T₁ : InManifold C o₁) (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1)
    (T : InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) : Prop :=
  ∃ (i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁) (j : M₁ → M) (p v : EuclideanSpace ℝ (Fin 3)),
    IsSelfSum.IsGluing o₁ o i₁ i₂ j ∧
    IsArc i₁ T₁.figure X p v ∧ IsArc i₂ T₁.figure X (-p) v ∧
    T.figure = outside I T₁.figure (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j ∧
    AgreeOutside (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j w₁ w

end Published5
