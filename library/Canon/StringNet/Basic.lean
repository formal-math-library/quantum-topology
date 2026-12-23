import Canon.CombinatorialMap.Basic
import Canon.Lemmas.StringNet.ListMap
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# String nets on a cell decomposition of a surface

Let `M` be a combinatorial map, the combinatorial form of a cell decomposition `Δ` of a closed
oriented surface `Σ`, and let `C` be a linear rigid monoidal category. A coloured graph on
`Σ` without the vertices of `Δ` can be moved, by an isotopy and by evaluating the part of the graph
inside each 2-cell, to a graph with one vertex in every 2-cell and one strand across every edge
of `Δ`: a colouring of the graph dual to `Δ`. This file defines these graphs and the string-net
space they span.

## Main definitions

* `StringNet.signed`, `StringNet.toSource`, `StringNet.toTarget`: an object with a sign, and the
  two morphisms that a morphism induces on a signed strand.
* `StringNet.walk`: the darts of a face in counterclockwise order from a given dart.
* `StringNet.Graph`: colourings of the dual graph: an object on every edge and, for every face, a
  morphism from the unit object to the product of the colours of its sides.
* `StringNet.space`: the string-net space of the surface without the vertices of the
  decomposition.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An object with a sign: the object itself for `true`, its dual for `false`. -/
def signed : Bool → C → C
  | true, X => X
  | false, X => Xᘁ

/-- The source of the two morphisms that a morphism `g : X ⟶ Y` induces on a signed strand:
`X` for the sign `true` and `Yᘁ` for the sign `false`. -/
def mixed : Bool → C → C → C
  | true, X, _ => X
  | false, _, Y => Yᘁ

/-- A morphism `g : X ⟶ Y` acting on a signed strand towards the colour `X`: the identity for
the sign `true`, the dual morphism `Yᘁ ⟶ Xᘁ` for the sign `false`. -/
def toSource : ∀ (b : Bool) {X Y : C} (_ : X ⟶ Y), mixed b X Y ⟶ signed b X
  | true, X, _, _ => 𝟙 X
  | false, _, _, g => gᘁ

/-- A morphism `g : X ⟶ Y` acting on a signed strand towards the colour `Y`: the morphism
itself for the sign `true`, the identity for the sign `false`. -/
def toTarget : ∀ (b : Bool) {X Y : C} (_ : X ⟶ Y), mixed b X Y ⟶ signed b Y
  | true, _, _, g => g
  | false, _, Y, _ => 𝟙 (Yᘁ)

end Word

section Graph

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- An orientation of the edges of a combinatorial map: a choice of one of the two darts of
every edge, the positive one, recorded as the function on darts with value `true` on the
chosen darts. -/
abbrev Orientation : Type t :=
  {o : D → Bool // ∀ d, o (M.flip d) = !o d}

variable (o : Orientation M) (base : F → D)

/-- The darts along the boundary of the face to the left of the dart `d`, in counterclockwise
order, starting with `d`: each dart is followed by its image under `rot⁻¹ * flip`, and the list
stops before it returns to `d`. -/
noncomputable abbrev walk (d : D) : List D :=
  List.iterate (M.rot⁻¹ * M.flip) d (Function.minimalPeriod (M.rot⁻¹ * M.flip) d)

variable {C}

/-- The colour of the strand that leaves a face across the dart `d`, for a colouring `X` of the
edges and an orientation `o` of the edges: the colour of the edge when the dart is positively
oriented (`o.1 d = true`), and its dual otherwise. -/
abbrev leg (X : E → C) (d : D) : C :=
  signed (o.1 d) (X (M.edge d))

/-- The product of the colours of the strands leaving the face `f`, in counterclockwise order
starting with the strand across `base f`. -/
noncomputable abbrev boundaryWord (X : E → C) (f : F) : C :=
  listObj (leg M o X) (walk M (base f))

variable (C)

/-- A coloured graph dual to the cell decomposition `M`: an object `X e` of `C` on the strand
across every edge `e`, and at the vertex inside every face `f` a morphism from the unit object
to the product of the colours of the strands that leave the face, taken counterclockwise from
the side `base f`. The strand across `e` is directed from the left to the right of the positive
dart of `e`, and a strand leaving a face against its direction contributes the dual colour. -/
abbrev Graph : Type max u v t :=
  Σ X : E → C, ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f

/-- The local relations inside the 2-cells: combinations `∑ i, c i • Γ i` of graphs with the same
colours on the strands that agree outside one face `f` and whose values in that face, the
morphisms at its vertex, add up to zero with the coefficients `c i`. -/
noncomputable def cellRelations : Submodule k (Graph C M o base →₀ k) :=
  Submodule.span k
    {x | ∃ (X : E → C) (f : F) (n : ℕ) (c : Fin n → k)
        (ψ : Fin n → ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f),
      (∀ i j f', f' ≠ f → ψ i f' = ψ j f') ∧ ∑ i, c i • ψ i f = 0 ∧
      x = ∑ i, c i • Finsupp.single ⟨X, ψ i⟩ 1}

/-- The moves of vertices through edges: two graphs that differ in that morphisms
`g e : X e ⟶ Y e` on the strands across the edges are absorbed in the vertices at one end of the
strands in the first and at the other end in the second (at the end where the strand arrives as
the dual colour, by the dual morphism). -/
noncomputable def edgeRelations : Submodule k (Graph C M o base →₀ k) :=
  Submodule.span k
    {x | ∃ (X Y : E → C) (g : ∀ e, X e ⟶ Y e)
        (ψ : ∀ f : F, 𝟙_ C ⟶
          listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))),
      x = Finsupp.single
            (⟨X, fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _⟩ :
              Graph C M o base) 1 -
          Finsupp.single
            (⟨Y, fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _⟩ :
              Graph C M o base) 1}

/-- The subspace spanned by the local relations inside the 2-cells and the moves of vertices
through edges. -/
noncomputable def relations : Submodule k (Graph C M o base →₀ k) :=
  cellRelations k C M o base ⊔ edgeRelations k C M o base

/-- The string-net space `H_Δ = H(Σ − Δ⁰)` of the closed surface of the combinatorial map `M`
with all the vertices of `M` removed, for a linear pivotal category `C` with bilinear tensor
product, such as a spherical fusion category, in the presentation of Kirillov's Lemma 5.5. The
vertices being punctures, every disc of this surface can be kept away from them; the quotient
that also fills in the vertices is `StringNet.closedSpace`.

A graph transversal to the edges is written in normal form in two steps: the strands across an
edge are bundled into one strand coloured by their tensor product, and the part of the graph in
a 2-cell becomes one vertex coloured by its value in the graphical calculus of `C`. The space is
the quotient of the formal combinations of these graphs by the local relations inside the
2-cells and by the moves of vertices through edges. The orientation `o` and the first sides
`base` only fix how a graph is written: other choices give isomorphic spaces, by
`StringNet.reorientRebase`.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.13
Convention: H(Σ − Δ⁰) in the form of Lemma 5.5, graphs in normal form: one strand across each edge (⊗ of those crossing it), one vertex in each cell (the value of its content); any pivotal linear C with bilinear ⊗; base f is a side of f, any other base a default outside the source's domain. -/
def space [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] : Type max w u v t :=
  (Graph C M o base →₀ k) ⧸ relations k C M o base

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]

noncomputable instance : AddCommGroup (space k C M o base) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance : Module k (space k C M o base) :=
  Submodule.Quotient.module _

variable {C}

/-- The class in the string-net space of a coloured graph dual to the cell decomposition. -/
noncomputable def mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    space k C M o base :=
  (relations k C M o base).mkQ (Finsupp.single ⟨X, ψ⟩ 1)

end Graph

end StringNet
