import Canon.StringNet.Loop
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# String nets on a surface with marked points coloured by the Drinfeld centre

Let `Σ` be a compact oriented surface with parametrised boundary circles, each with a boundary
value, an object of the Drinfeld centre of a pivotal linear monoidal category `C`. Gluing a
disc to every boundary circle gives a closed surface with embedded discs, each with a marked
point on its boundary: an extended surface. A string net on `Σ` with these boundary values is a
string net on the closed surface that has, for every embedded disc, a strand coloured by the
object under the boundary value which starts at the marked point, and a strand that is pulled
across a marked point crosses this strand by the half-braiding. This file defines the space of
these string nets for a cell decomposition of the closed surface in which the embedded discs
are 2-cells and the marked points are vertices, recorded as a combinatorial map, in the normal
form of `StringNet.Graph`.

## Main definitions

* `StringNet.ExtendedGraph`, `StringNet.extendedSpace`, `StringNet.extendedMk`: the coloured
  graphs dual to the decomposition with a strand from the marked point of every embedded disc,
  the space that they span and the class of a graph.
* `StringNet.discCornerDress`: the vertex of a face of a coloured graph with a loop added around
  every vertex; in an embedded disc the loop around the marked point crosses the strand from
  the marked point.
* `StringNet.extendedClosedSpace`: the string-net space of the extended surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The source of the vertex in a 2-cell of an extended surface: the unit object for an
ordinary 2-cell, and for an embedded disc with the boundary value `y`, an object of the
Drinfeld centre, the object under `y`, the colour of the strand that runs from the marked
point of the disc to the vertex. -/
def discSource : Option (Center C) → C
  | none => 𝟙_ C
  | some y => y.1

/-- A vertex `ψ` with an incoming strand `H` and outgoing legs `W`, with a strand laid around
it: the strand, created with its closing strand by `cl : 𝟙 ⟶ P ⊗ Q` on the right of `H`, is
crossed by `H` through the morphism `c`, is carried through the legs by `t`, which changes
them to `L` and the strand to `P'`, and is closed around the vertex by `ev : P' ⊗ Q ⟶ 𝟙`. -/
def crossClose {P H W L P' Q : C} (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ : H ⟶ W) : H ⟶ L :=
  (ρ_ H).inv ≫ H ◁ cl ≫ (α_ H P Q).inv ≫ (c ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ L P' Q).hom ≫
    L ◁ ev ≫ (ρ_ L).hom

end Cross

section Graph

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- A coloured graph dual to the cell decomposition `M` of an extended surface: an object `X e`
of `C` on the strand across every edge `e`, and at the vertex inside every face `f` a morphism
to the product of the colours of the strands that leave the face, taken counterclockwise from
the side `base f`. For an ordinary 2-cell it is a morphism from the unit object; for an
embedded disc with the boundary value `y` (`Y f = some y`) it is a morphism from the object
under `y`, the colour of the strand that runs from the marked point of the disc to the
vertex. -/
abbrev ExtendedGraph : Type max u v t :=
  Σ X : E → C, ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f

/-- The local relations inside the 2-cells and embedded discs of an extended surface, those of
`StringNet.cellRelations`: combinations of graphs with the same colours on the strands that
agree outside one face and whose vertices in that face add up to zero with the coefficients.
The strands from the marked points keep their colours. -/
noncomputable def extendedCellRelations : Submodule k (ExtendedGraph C M o base Y →₀ k) :=
  Submodule.span k
    {x | ∃ (X : E → C) (f : F) (n : ℕ) (c : Fin n → k)
        (ψ : Fin n → ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
      (∀ i j f', f' ≠ f → ψ i f' = ψ j f') ∧ ∑ i, c i • ψ i f = 0 ∧
      x = ∑ i, c i • Finsupp.single ⟨X, ψ i⟩ 1}

/-- The moves of vertices through edges of an extended surface, those of
`StringNet.edgeRelations`: two graphs that differ in that morphisms `g e : X e ⟶ X' e` on the
strands across the edges are absorbed in the vertices at either end of the strands. -/
noncomputable def extendedEdgeRelations : Submodule k (ExtendedGraph C M o base Y →₀ k) :=
  Submodule.span k
    {x | ∃ (X X' : E → C) (g : ∀ e, X e ⟶ X' e)
        (ψ : ∀ f : F, discSource (Y f) ⟶
          listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) (walk M (base f))),
      x = Finsupp.single
            (⟨X, fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _⟩ :
              ExtendedGraph C M o base Y) 1 -
          Finsupp.single
            (⟨X', fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _⟩ :
              ExtendedGraph C M o base Y) 1}

/-- The local relations between coloured graphs dual to a cell decomposition of an extended
surface: those inside the 2-cells and embedded discs and the moves of vertices through edges. -/
noncomputable def extendedRelations : Submodule k (ExtendedGraph C M o base Y →₀ k) :=
  extendedCellRelations k C M o base Y ⊔ extendedEdgeRelations k C M o base Y

/-- The string-net space `Ĥ_Δ(Σ̂, {Y_a})` of a cell decomposition `Δ = M` of an extended surface,
that of `Σ̂` without the vertices of `Δ`: coloured graphs that leave every marked point as in
Figure 17, modulo the local relations in discs free of vertices. As for `StringNet.space`, a
graph is written in normal form: one strand across every edge and one vertex in every 2-cell,
which in a glued disc is where the strand from the marked point ends. The relations are then
those inside a 2-cell and the moves of vertices through edges. The relation of Figure 18 is not
imposed. For distinct marked points and a fusion category `C` this is the space of all coloured
graphs that are drawn off the vertices on a surface with the cell decomposition `M`:
`BordismPresentation.StringNets.markedRealise_bijective`.

See more: kirillov-string-net-turaev-viro p.23
Convention: Ĥ_Δ in the normal form of Lemma 5.5, proved to be the drawn space in `markedRealise_bijective`: one strand across each edge, one vertex in each cell, where in a disc the Y-edge ends; `o`, sides `base f` of `f` only notation, other `base` a default outside the source's domain; any linear monoidal rigid C. -/
abbrev extendedSpace : Type max w u v t :=
  (ExtendedGraph C M o base Y →₀ k) ⧸ extendedRelations k C M o base Y

variable {C}

/-- The class in the string-net space of a coloured graph dual to the cell decomposition of an
extended surface. -/
noncomputable def extendedMk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedSpace k C M o base Y :=
  (extendedRelations k C M o base Y).mkQ (Finsupp.single ⟨X, ψ⟩ 1)

end Graph

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex in the face `f` of an extended surface after loops coloured `a v` have been
added around the vertices `v`, with the morphism `κ d` in the corner of the face after the
side `d`, before the legs with the loops next to them are identified with the legs of the
graph with loops. For an ordinary 2-cell this is `StringNet.cornerDress`. For an embedded disc
with the boundary value `y` the loop around the marked point, the vertex at which `base f`
starts, passes between the marked point and the vertex of the graph and so crosses the strand
that joins them: the strand coloured by the object under `y` passes the strand `(a v)ᘁ` of the
loop by the half-braiding of `y`. -/
noncomputable def discCornerDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) :
    ∀ (y : Option (Center C)) (_ : discSource y ⟶ boundaryWord M o base X f),
      discSource y ⟶ listObj (fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗
        a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base f))
  | none, ψ => cornerDress o base a κ X f ψ
  | some y, ψ =>
      crossClose (y.2.β ((a (M.vert (base f)))ᘁ)).hom
        (pivotalCoevaluation (a (M.vert (base f))))
        (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
            (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
          ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
        (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)) ψ

end Loop

section Closed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

variable {k C M} in
/-- A graph with a loop coloured `A` around the start of the dart `d₀`, joined to the strand
across it by `φ`, minus the graph with the partial trace of `φ` on that strand. -/
noncomputable def loopContraction (A : C) (G : ExtendedGraph C M o base Y) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    extendedSpace k C M o base Y :=
  extendedMk k M o base Y (loopColour o (loopAt (M.vert d₀) A) G.1) (fun f =>
      discCornerDress o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
          G.1 f (Y f) (G.2 f) ≫
        listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base f)) ≫
        listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base f))) -
    extendedMk k M o base Y G.1 fun f =>
      G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))

/-- The relations that fill the vertices in. At a vertex that is not a marked point they are
null graphs in a disc around it; at a marked point they are the relation of Figure 18. -/
noncomputable def extendedCrossRelations : Submodule k (extendedSpace k C M o base Y) :=
  Submodule.span k
      {x | ∃ A G d₀ φ, (∀ f, (Y f).isSome → M.vert (base f) ≠ M.vert d₀) ∧
        d₀ ∈ walk M (base (M.face d₀)) ∧ x = loopContraction o base Y A G d₀ φ} ⊔
    Submodule.span k
      {x | ∃ A G d₀ φ, (∃ f, (Y f).isSome ∧ M.vert (base f) = M.vert d₀) ∧
        d₀ ∈ walk M (base (M.face d₀)) ∧ x = loopContraction o base Y A G d₀ φ}

end Closed

/-- The string-net space `Ĥ^string(Σ̂, {p_a}, {v_a}, {Y_a}) = VGraph′/N` of display (7.4), for an
extended surface: formal combinations of coloured graphs on the closed surface `Σ̂` with an edge
coloured by the object of `C` under `Y_a` leaving every marked point `p_a` in the direction
`v_a`, modulo the null graphs in embedded discs away from the marked points and, at each marked
point, the relation of Figure 18. The colours `Y_a` are objects of the Drinfeld centre of `C`,
which is spherical fusion; `k` has characteristic zero and is algebraically closed.

As for `StringNet.closedSpace`, the space is presented relative to a cell decomposition `M` of
`Σ̂` that has every marked point as a vertex and the disc glued at it as a 2-cell, by the graphs
dual to `M`: one strand across every edge, one vertex in every 2-cell, and in a glued disc the edge
from the marked point ends at this vertex. The relations are those of `StringNet.extendedSpace`, the
space of step (1) in the proof of Theorem 7.3, which hold in the discs without vertices, and at
every vertex those for a loop around it that is joined to a strand: null graphs in a disc around an
unmarked vertex, and Figure 18 at a marked point. This is the space of all coloured graphs that are
drawn on a surface with the cell decomposition `M`, modulo the null graphs in all discs and
Figure 18: `BordismPresentation.StringNets.exists_extendedClosedEquiv`. The orientation `o` of the
edges and the first sides of the other 2-cells only fix how a graph is written: other choices give
isomorphic spaces. The marked points of the source are distinct; two discs with the same marked
point are a default outside its domain.

See more: kirillov-string-net-turaev-viro p.21
See more: kirillov-string-net-turaev-viro p.23
See more: kirillov-string-net-turaev-viro p.6
Convention: (7.4) on a cellulation with the `p_a` as vertices, proved to be the drawn space in `exists_extendedClosedEquiv`: graphs dual to it modulo null graphs in discs in a cell, across an edge or around one unmarked vertex, and Figure 18 at each `p_a`; `v_a` points into disc `a`; shared `p_a`: default. -/
noncomputable def extendedClosedSpace (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (Y : F → Option (Center C)) : ModuleCat.{max w u v t} k :=
  ModuleCat.of k (extendedSpace k C M o base.1 Y ⧸ extendedCrossRelations k C M o base.1 Y)

end StringNet
