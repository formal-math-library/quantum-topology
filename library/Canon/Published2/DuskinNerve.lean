/-
The Duskin nerve of a bicategory, and the maps to it.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The Duskin nerve

A (2,1)-category `B`, a bicategory whose 2-cells are invertible, is regarded as an infinity-category
by its Duskin nerve.  A simplex of the Duskin nerve has an object of `B` at each vertex, a 1-cell on
each edge and a 2-cell on each triangle, the 2-cells on the faces of a tetrahedron being compatible,
and identities on degenerate simplices.  So these data, on the simplices of a simplicial set `K`,
are the maps from `K` to the Duskin nerve, the diagrams of shape `K` in `B`.  The simplices of the
Duskin nerve itself are those of the shapes of the standard simplices.

## Main definitions

* `Published2.DuskinNerve.Diagram K B`: the maps from `K` to the Duskin nerve of `B`.
* `Published2.DuskinNerve.duskinNerve B`: the Duskin nerve of `B`.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory

namespace Published2.DuskinNerve

/-- A *diagram* of shape `K`, a simplicial set, in a bicategory `B`, that is, a map from `K` to the
Duskin nerve of the (2,1)-category of the invertible 2-cells of `B`.  It has an object of `B` for
every vertex of `K`, a 1-cell for every edge, from the object at its start to the object at its end,
and for every triangle an invertible 2-cell from the composite of the 1-cells on the two short edges
to the 1-cell on the long edge.  Degenerate edges have identities and degenerate triangles have
unitors, and for every tetrahedron the two ways to compose the 2-cells of its faces agree.

See more: gepner-meier-equivariant-tmf p.7
See more: gepner-meier-equivariant-tmf p.43
Convention: the Duskin nerve is determined by its simplices of dimension at most three, so that a map to it is given by its values on vertices, edges and triangles; for a bicategory with 2-cells that are not invertible only the invertible ones are used. -/
structure Diagram (K : SSet.{u}) (B : Type v) [Bicategory.{w, w'} B] where
  /-- The object at a vertex. -/
  obj (x : K _⦋0⦌) : B
  /-- The 1-cell on an edge. -/
  map {x y : K _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y
  /-- The 2-cell on a triangle, from the composite of the 1-cells on the edges `e` from the first to
  the second vertex and `f` from the second to the third one to the 1-cell on the edge `g` from the
  first to the third vertex. -/
  comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g) :
    map e ≫ map f ≅ map g
  /-- The 1-cell on a degenerate edge is an identity. -/
  map_id (x : K _⦋0⦌) : map (.id x) = 𝟙 (obj x)
  /-- The 2-cell on a triangle that is degenerate at its first edge is the left unitor. -/
  comp_idComp {x y : K _⦋0⦌} (e : Edge x y) :
    (comp (.idComp e)).hom = eqToHom (by rw [map_id]) ≫ (λ_ (map e)).hom
  /-- The 2-cell on a triangle that is degenerate at its second edge is the right unitor. -/
  comp_compId {x y : K _⦋0⦌} (e : Edge x y) :
    (comp (.compId e)).hom = eqToHom (by rw [map_id]) ≫ (ρ_ (map e)).hom
  /-- The 2-cells on the four faces of a tetrahedron `s` are compatible with the associator.  The
  triangle `tᵢ` is the face of `s` opposite to the vertex `i`. -/
  comp_assoc {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d} {ac : Edge a c}
    {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd) (t₁ : Edge.CompStruct ac cd ad)
    (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac) (s : K _⦋3⦌)
    (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex) (h₂ : K.δ 2 s = t₂.simplex)
    (h₃ : K.δ 3 s = t₃.simplex) :
    (comp t₃).hom ▷ map cd ≫ (comp t₁).hom =
      (α_ (map ab) (map bc) (map cd)).hom ≫ map ab ◁ (comp t₀).hom ≫ (comp t₂).hom

namespace Diagram

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- The 2-cell on a triangle with the simplex of one that is degenerate at its first edge is the
left unitor. -/
theorem comp_of_eq_idComp (X : Diagram K B) {x y : K _⦋0⦌} {i : Edge x x} {e : Edge x y}
    (t : Edge.CompStruct i e e) (hi : i = .id x) (ht : t.simplex = K.σ 0 e.edge)
    (h : X.map i ≫ X.map e = 𝟙 _ ≫ X.map e) :
    (X.comp t).hom = eqToHom h ≫ (λ_ (X.map e)).hom := by
  subst hi
  obtain rfl : t = .idComp e := Edge.CompStruct.ext ht
  exact X.comp_idComp e

/-- The 2-cell on a triangle with the simplex of one that is degenerate at its second edge is the
right unitor. -/
theorem comp_of_eq_compId (X : Diagram K B) {x y : K _⦋0⦌} {i : Edge y y} {e : Edge x y}
    (t : Edge.CompStruct e i e) (hi : i = .id y) (ht : t.simplex = K.σ 1 e.edge)
    (h : X.map e ≫ X.map i = X.map e ≫ 𝟙 _) :
    (X.comp t).hom = eqToHom h ≫ (ρ_ (X.map e)).hom := by
  subst hi
  obtain rfl : t = .compId e := Edge.CompStruct.ext ht
  exact X.comp_compId e

/-- The restriction of a diagram of shape `L` along a map from `K` to `L`. -/
@[simps]
def comap (φ : K ⟶ L) (X : Diagram L B) : Diagram K B where
  obj x := X.obj (φ.app _ x)
  map e := X.map (e.map φ)
  comp t := X.comp (t.map φ)
  map_id x := (congrArg X.map (Edge.map_id x φ)).trans (X.map_id _)
  comp_idComp _ := X.comp_of_eq_idComp _ (Edge.map_id _ φ) (NatTrans.naturality_apply φ _ _) _
  comp_compId _ := X.comp_of_eq_compId _ (Edge.map_id _ φ) (NatTrans.naturality_apply φ _ _) _
  comp_assoc _ _ _ _ s h₀ h₁ h₂ h₃ := X.comp_assoc _ _ _ _ (φ.app _ s)
    ((NatTrans.naturality_apply φ _ _).symm.trans (congrArg _ h₀))
    ((NatTrans.naturality_apply φ _ _).symm.trans (congrArg _ h₁))
    ((NatTrans.naturality_apply φ _ _).symm.trans (congrArg _ h₂))
    ((NatTrans.naturality_apply φ _ _).symm.trans (congrArg _ h₃))

end Diagram

/-- The *Duskin nerve* of a bicategory `B`, a simplicial set.  Its `n`-simplices are the diagrams in
`B` of the shape of the standard `n`-simplex: an object for each of the vertices `0, …, n`, a 1-cell
for each pair `i ≤ j` and a 2-cell for each triple `i ≤ j ≤ k`, subject to the conditions on
degenerate simplices and on tetrahedra.  Faces and degeneracies are restrictions.

See more: gepner-meier-equivariant-tmf p.7
See more: gepner-meier-equivariant-tmf p.43
Convention: for a bicategory with 2-cells that are not invertible only the invertible ones are used. -/
def duskinNerve (B : Type v) [Bicategory.{w, w'} B] : SSet.{max v w w'} where
  obj n := Diagram (stdSimplex.{max v w w'}.obj n.unop) B
  map f := ↾Diagram.comap (stdSimplex.map f.unop)
  map_id n := congrArg (fun φ => ↾Diagram.comap φ) (stdSimplex.map_id n.unop)
  map_comp _ _ := rfl

end Published2.DuskinNerve
