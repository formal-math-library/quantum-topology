/-
Weights of the colourings of a shadow.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.Frame
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum

/-!
# Weights of the colourings of a shadow

The edges of a simple polyhedron are the components of its set of triple points: arcs that end at
true vertices, and circles.  In the weight of a colouring the symbols at the true vertices are
contracted along the arcs, and each circle counts by the dimension of its multiplicity space.  That
is right if no circle permutes the three sheets along it, and then the state sum is the sum of these
weights.

## Main definitions

* `StatementNotions.KeepsSheets`: no circle permutes its sheets.
* `StatementNotions.shadowWeight`: the weight of a colouring.
-/

noncomputable section

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames

universe w v u

section Circles

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] (T : SimplicialComplex ℝ E)

/-- The vertices that singular edges join to `w`. -/
def singularComponent (w : E) : Set E :=
  {x | Relation.ReflTransGen T.IsSingularEdge w x}

/-- The vertex `w` lies on a circle edge: the singular edges that lead away from it pass through
vertices of valence two alone. -/
def OnCircleEdge (w : E) : Prop :=
  ∀ x ∈ singularComponent T w, (T.branches x).ncard = 2

/-- The triangles at the edge between `w` and `x`. -/
def edgeTriangles (w x : E) : Set (Finset E) :=
  {t | t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t}

/-- **The circle edges of a triangulated simple polyhedron do not permute their sheets.**  Three
sheets run along each circle edge, and all round it they have the numbers `0`, `1` and `2`.  Here
`sheet w t` is the number at the vertex `w` of the triangle `t`.  It is the same for the triangles
of one corner at `w`, and at an edge between `w` and `x` each number belongs to one triangle, for
which `w` and `x` give the same number.

Convention: for closed simple polyhedra; nothing is asked of the edges that are arcs; for other complexes the formula is the default.

See more: standard textbooks -/
def KeepsSheets : Prop :=
  ∃ sheet : E → Finset E → Fin 3, ∀ w, OnCircleEdge T w →
    (∀ s t, T.SameCorner w s t → sheet w s = sheet w t) ∧
      ∀ x, T.IsSingularEdge w x →
        Set.BijOn (sheet w) (edgeTriangles T w x) Set.univ ∧
          Set.EqOn (sheet w) (sheet x) (edgeTriangles T w x)

end Circles

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (k : Type w) [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
  (F : T.GermFrame) (col : Finset E → ι)

/-- The number at a vertex for given vectors at its germs: at a true vertex their normalised
6j-symbol, and at a vertex of valence two their duality pairing. -/
def numberAt (vec : ∀ w x, germSpace V ε F col w x) : Nodes T → k
  | .inl w =>
    germPairing k hθ V (vec w (F.pairNumbering w 0)) (recast V (vec w (F.pairNumbering w 1)))
  | .inr w => quadValueOf k θ V ε F col vec w

open Classical in
/-- The contraction along the arcs.  For each edge of an arc a basis of the space of its first germ
and the dual basis of the opposite space are summed over, in the product of the normalised
6j-symbols at the true vertices and of the pairings at the other vertices of the arcs. -/
def arcContraction : k :=
  ∑ᶠ s : ∀ e : {e : FirstEnds F // ¬OnCircleEdge T e.1.1},
      Module.Free.ChooseBasisIndex k (firstSpace V ε F col e),
    ∏ᶠ n : {n : Nodes T // ¬OnCircleEdge T (nodePoint n)},
      numberAt k hθ V ε F col (germVectorOf k V r ε F col
        (fun e => if h : OnCircleEdge T e.1.1 then 0 else Module.Free.chooseBasis k _ (s ⟨e, h⟩))
        fun e => if h : OnCircleEdge T e.1.1 then 0 else
          dualVector k hθ V (Module.Free.chooseBasis k (firstSpace V ε F col e)) (s ⟨e, h⟩)) n

/-- The dimension of the multiplicity space of the circle edge with the vertices `c`, which is the
same at all its germs. -/
def circleDim (c : Set E) : ℕ :=
  ⨆ e : {e : E × E // e.1 ∈ c ∧ T.IsSingularEdge e.1 e.2},
    Module.finrank k (germSpace V ε F col e.1.1 e.1.2)

end Contraction

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}
  [DecidableEq E] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The weight of a colouring `φ`** of the regions of a closed shadowed polyhedron by simple
objects, if no circle edge permutes its sheets: the product of `dim (φ Y) ^ χ Y * v ^ gl Y` over the
regions `Y`, with `v` the twist of `φ Y`, times the contraction of the normalised 6j-symbols at the
true vertices along the arcs, times the product of the dimensions of the multiplicity spaces of the
circle edges.

The polyhedron is the space of the finite complex `T`, `ε` orients its regions and `F` numbers the
germs of its singular edges.  The integer `g Y` is twice the gleam of `Y`, and `r` gives square
roots of the twists, the same for dual objects, so that `v ^ gl Y` is `r (φ Y) ^ g Y`.

`ShadowCircles.shadowWeight_eq_of_orientations`: the weight is the same for all `F` and `ε`, if the
regions that are turned round get the dual colours.  `FurtherNotions.SymbolWeight.isSymbolWeight_iff`:
in a multiplicity-free category it is the product of scalar 6j-symbols.

Convention: bare weight, no powers of D and Δ; L = ∅; any half-integers g / 2 as gleams; reversed regions carry the dual of the object chosen in the class; special setting: no circle edge permutes its sheets, as in all cellular polyhedra; if T is infinite or not simple, the formula is the default.

See more: standard textbooks -/
def shadowWeight (hC : IsModular k θ) (r : TensorCat.SimpleClass C → k)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → TensorCat.SimpleClass C)
    (_hr : ∀ a, r a ^ 2 = twistScalar k θ a.out := by assumption)
    (_hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a := by assumption)
    (_hs : KeepsSheets T := by assumption) : k :=
  have := hC.1.1
  let col := faceColour φ (TensorCat.SimpleClass.unit k C)
  (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
    arcContraction k hC.1.2 TensorCat.SimpleClass.out r ε F col *
      ∏ᶠ c : {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w},
        (circleDim k TensorCat.SimpleClass.out ε F col c.1 : k)

end Weight

end StatementNotions
