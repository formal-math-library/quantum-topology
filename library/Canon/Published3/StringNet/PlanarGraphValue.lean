import Canon.BordismPresentation.StringNet.Lines

/-!
# The value of a coloured planar graph

A coloured graph in a disc of the plane is given by its vertices: at every vertex the half-edges are
listed counterclockwise, and the vertex has a vector in the product of their outgoing colours.  In a
pivotal category such a graph has a value, which is computed by contracting one edge after the
other: a vector in the product of the outgoing colours of its legs.

Only the words of the half-edges enter, not the drawing.  A graph that is drawn on a surface is
evaluated by `BordismPresentation.StringNet.HasValue`, through straight cuts of a disc.

## Main definitions

* `Published3.PlanarGraph.HasValue`: a graph has a given value.
-/

universe w v u

namespace Published3.PlanarGraph

open CategoryTheory MonoidalCategory BordismPresentation.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}

/-- The outgoing colour of a half-edge, when the edge `e` has the colour `F e`: that object for the
half-edge `(e, true)` at which `e` leaves, and its dual for the half-edge `(e, false)` at which `e`
arrives. -/
abbrev outgoing (F : κ → C) (a : κ × Bool) : C × Bool :=
  (F a.1, a.2)

/-- The other half of the same edge. -/
abbrev otherHalf (a : κ × Bool) : κ × Bool :=
  (a.1, !a.2)

/-- A vertex of a coloured graph whose edges `e` have the colours `F e`: the half-edges at the
vertex, in counterclockwise order, and a vector in the product of their outgoing colours. -/
abbrev Vertex (F : κ → C) :=
  (L : List (κ × Bool)) × (𝟙_ C ⟶ lineObj (L.map (outgoing F)))

variable [PivotalCategoryB C] {F : κ → C}

/-- The vertex with its first half-edge moved to the last place. -/
def Vertex.rotate (a : κ × Bool) (L : List (κ × Bool))
    (c : 𝟙_ C ⟶ lineObj ((a :: L).map (outgoing F))) : Vertex F :=
  ⟨L ++ [a], rotateLine (outgoing F a) (L.map (outgoing F)) c ≫ castLine (by simp)⟩

/-- The vertex that two vertices become when the edge between them is contracted: the half-edge `a`
is the last one at the first vertex, and the other half of its edge the first one at the second. -/
def Vertex.join (U : List (κ × Bool)) (a : κ × Bool) (W : List (κ × Bool))
    (c : 𝟙_ C ⟶ lineObj ((U ++ [a]).map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ((otherHalf a :: W).map (outgoing F))) : Vertex F :=
  ⟨U ++ W, glueLines (U.map (outgoing F)) [outgoing F a] (W.map (outgoing F))
    (c ≫ castLine (by simp)) (d ≫ castLine (by simp [oppositeLine, opposite])) ≫
      castLine (by simp)⟩

/-- The vertex without a loop at it whose two half-edges are neighbours. -/
def Vertex.eraseLoop (U : List (κ × Bool)) (a : κ × Bool) (W : List (κ × Bool))
    (c : 𝟙_ C ⟶ lineObj ((U ++ a :: otherHalf a :: W).map (outgoing F))) : Vertex F :=
  ⟨U ++ W, c ≫ castLine (by simp [opposite]) ≫
    removeLine (U.map (outgoing F)) (W.map (outgoing F))
      (m := [outgoing F a, opposite (outgoing F a)]) (turnOff (outgoing F a)) ≫
        castLine (by simp)⟩

/-- The vertex `⟨U ++ W, c⟩` with the vector `d` of another vertex put in between `U` and `W`. -/
def Vertex.insert (U V W : List (κ × Bool)) (c : 𝟙_ C ⟶ lineObj ((U ++ W).map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj (V.map (outgoing F))) : Vertex F :=
  ⟨U ++ (V ++ W), c ≫ castLine (by simp) ≫
    insertLine (U.map (outgoing F)) (W.map (outgoing F)) d ≫ castLine (by simp)⟩

/-- `HasValue S ⟨L, z⟩`: the coloured graph with the vertices `S`, drawn in a disc of the plane, has
the legs `L`, listed counterclockwise from any one of them, and the value `z`, a vector in the
product of their outgoing colours.  A leg is a half-edge whose other half belongs to no vertex.  A
graph without legs has as value an endomorphism `z` of the unit object, and `L = []`.  The value is
found by contractions, which do not change it:

* an edge between two vertices is contracted, by the composition `φ ∘_X ψ` of their colours;
* a loop is left out, by the evaluation of its colour, when its half-edges are neighbours;
* the half-edges at a vertex are rotated, and the vertices are listed in another order;
* the vector of a vertex that only has legs, or no half-edges at all, is put in at the place of its
  legs, and the empty graph has the value `1`.

In a spherical category the value of a planar graph, in which every half-edge occurs once, does not
depend on the order of the contractions: this is Theorem 2.3 of the source.

See more: kirillov-string-net-turaev-viro p.5
See more: kirillov-string-net-turaev-viro p.3
Convention: the evaluation as the relation that the local relations generate; an edge `e` has the colour `F e`, read as its dual at the half-edge `(e, false)`; a graph that is not planar has no value, and data in which a half-edge occurs twice may have several. -/
inductive HasValue : List (Vertex F) → Vertex F → Prop
  /-- The empty graph. -/
  | empty : HasValue [] ⟨[], 𝟙 (𝟙_ C)⟩
  /-- A vertex that only has legs. -/
  | insert {S : List (Vertex F)} (U V W : List (κ × Bool))
      (c : 𝟙_ C ⟶ lineObj ((U ++ W).map (outgoing F))) (d : 𝟙_ C ⟶ lineObj (V.map (outgoing F))) :
      (∀ a ∈ V, otherHalf a ∉ U ++ (V ++ W)) → HasValue S ⟨U ++ W, c⟩ →
        HasValue (⟨V, d⟩ :: S) (Vertex.insert U V W c d)
  /-- The vertices in another order. -/
  | perm {S T : List (Vertex F)} {v : Vertex F} : S.Perm T → HasValue S v → HasValue T v
  /-- The half-edges at a vertex, rotated. -/
  | rotate {S : List (Vertex F)} {v : Vertex F} (a : κ × Bool) (L : List (κ × Bool))
      (c : 𝟙_ C ⟶ lineObj ((a :: L).map (outgoing F))) :
      HasValue (Vertex.rotate a L c :: S) v → HasValue (⟨a :: L, c⟩ :: S) v
  /-- An edge between two vertices. -/
  | join {S : List (Vertex F)} {v : Vertex F} (U : List (κ × Bool)) (a : κ × Bool)
      (W : List (κ × Bool)) (c : 𝟙_ C ⟶ lineObj ((U ++ [a]).map (outgoing F)))
      (d : 𝟙_ C ⟶ lineObj ((otherHalf a :: W).map (outgoing F))) :
      HasValue (Vertex.join U a W c d :: S) v →
        HasValue (⟨U ++ [a], c⟩ :: ⟨otherHalf a :: W, d⟩ :: S) v
  /-- A loop. -/
  | loop {S : List (Vertex F)} {v : Vertex F} (U : List (κ × Bool)) (a : κ × Bool)
      (W : List (κ × Bool)) (c : 𝟙_ C ⟶ lineObj ((U ++ a :: otherHalf a :: W).map (outgoing F))) :
      HasValue (Vertex.eraseLoop U a W c :: S) v →
        HasValue (⟨U ++ a :: otherHalf a :: W, c⟩ :: S) v

end Published3.PlanarGraph
