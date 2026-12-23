/-
The linear monoidal category of planar webs given by vertices and local relations.
-/
import Canon.Bicategory.Presented.Diagram
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Planar webs

A planar web in a horizontal strip has ends on the two boundary lines, coloured strands between
them and vertices of prescribed kinds; a strand that turns around changes its colour into the
dual colour, which stands for the reversal of its orientation.  Webs are composed by stacking
and tensored by juxtaposition.

A web in general position with respect to the height is cut into layers, each of which holds one
cup, one cap or one vertex between vertical strands, and is read from the bottom to the top.
Two such lists of layers give isotopic webs exactly when they differ by the exchange of the
heights of distant layers, by the two zigzags, and by turning a vertex, which moves its first leg
to the last place and thereby replaces the vertex by its turn.  Imposing further linear relations
gives a presented linear monoidal category of webs.

## Main definitions

* `Skein.PlanarWebSignature`: colours with duality, and kinds of vertices with their legs and
  their turn.
* `Skein.PlanarWebSignature.IsotopyMove`: height exchange, zigzags and the turn of a vertex;
  `Skein.PlanarWebSignature.Isotopic` and `Skein.PlanarWebSignature.Contains`: isotopy of webs
  and local pictures inside them.
* `Skein.PlanarWebCategory S rel`: the `K`-linear strict monoidal category of webs of the
  signature `S` modulo isotopy and the relations `rel`.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein

/-- A point that comes back after `n` steps and not before has period `n`. -/
theorem minimalPeriod_eq_of_iterate {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (h : f^[n] x = x) (h' : ∀ i < n, f^[i] x = x → i = 0) : Function.minimalPeriod f x = n := by
  refine ((Function.IsPeriodicPt.minimalPeriod_le hn h).eq_or_lt).resolve_right fun hlt => ?_
  exact absurd (h' _ hlt (Function.iterate_minimalPeriod))
    (Function.IsPeriodicPt.minimalPeriod_pos hn h).ne'

/-- The local models of planar webs: a type of colours with a duality, and a type of vertices,
each taken together with the edge from which it is read.  A vertex has a word of legs, read from
left to right when they all point upwards.  The map `turn` starts the reading at the next edge, so
that the first leg becomes the last.  There are two sorts of vertices.  One with a distinguished
first edge is read differently from each of its edges, so its turns are as many as its legs; one
without, drawn symmetrically, reads the same from each edge and is fixed by `turn`.  Nothing else
is allowed, and a vertex without legs is of the second sort.

See more: kuperberg-spiders p.10
See more: ckm-webs-quantum-skew p.5
See more: kuperberg-spiders p.12
Convention: a `Vertex` is a labelled vertex read from one of its edges: a label in L_u gives one reading per edge of u and `turn` moves the edge, so the L_u are independent; besides marked vertices (p.10), symmetric ones are unmarked (p.12, CKM p.5), fixed by `turn`; dual = reversed orientation. -/
structure PlanarWebSignature where
  /-- The colours of the strands. -/
  Colour : Type
  /-- The kinds of vertices. -/
  Vertex : Type
  /-- The dual colour: that of the same strand read in the opposite direction. -/
  dual : Colour → Colour
  /-- The dual of the dual is the colour itself. -/
  dual_dual : ∀ c, dual (dual c) = c
  /-- The colours of the legs of a vertex, all read upwards. -/
  legs : Vertex → List Colour
  /-- The vertex with its first leg moved to the last place. -/
  turn : Vertex → Vertex
  /-- The legs of a turned vertex. -/
  legs_turn : ∀ v, legs (turn v) = (legs v).rotate 1
  /-- A vertex has no distinguished edge and is its own turn, or has one and has as many turns as
  legs. -/
  turn_orbit : ∀ v, turn v = v ∨
    (legs v ≠ [] ∧ Function.minimalPeriod turn v = (legs v).length)

namespace PlanarWebSignature

variable (S : PlanarWebSignature)

/-- A full turn gives back the vertex. -/
theorem turn_iterate (v : S.Vertex) : S.turn^[(S.legs v).length] v = v := by
  rcases S.turn_orbit v with h | ⟨-, h⟩
  · exact Function.iterate_fixed h _
  · exact h ▸ Function.iterate_minimalPeriod

/-- The pieces that one layer of a web can hold: a cup, a cap or a vertex with all legs up.

See more: kuperberg-spiders p.10
See more: ckm-webs-quantum-skew p.5
Convention: a web is cut by height into pieces: cup c goes from nothing to (c, dual c), cap c from (c, dual c) to nothing, vertex v from nothing to legs v (`Piece.dom`, `Piece.cod`); an input of a vertex, as in a fuse or fork, is a leg bent down by a cap, an inward edge an outward one of the dual. -/
inductive Piece where
  /-- The cup with left end `c` and right end the dual of `c`. -/
  | cup (c : S.Colour)
  /-- The cap with left end `c` and right end the dual of `c`. -/
  | cap (c : S.Colour)
  /-- The vertex `v`, with all its legs going up. -/
  | vertex (v : S.Vertex)

namespace Piece

variable {S}

/-- The word on the lower side of a piece. -/
def dom : S.Piece → List S.Colour
  | cap c => [c, S.dual c]
  | _ => []

/-- The word on the upper side of a piece. -/
def cod : S.Piece → List S.Colour
  | cup c => [c, S.dual c]
  | cap _ => []
  | vertex v => S.legs v

end Piece

/-- One layer of a web: a piece with the words of the vertical strands on its two sides. -/
abbrev Layer : Type :=
  List S.Colour × S.Piece × List S.Colour

/-- Formal linear combinations of lists of layers, a product standing for stacking, the left
factor below. -/
abbrev Diagram (K : Type u) [CommRing K] : Type u :=
  PreCell K S.Colour S.Piece

/-- A family of relations, one set for each pair of lower and upper boundary words: every
member is imposed to vanish. -/
abbrev Relations (K : Type u) [CommRing K] : Type u :=
  List S.Colour → List S.Colour → Set (S.Diagram K)

variable {S} (K : Type u) [CommRing K]

/-- The layer with the piece `p` between vertical strands with the words `l` and `r`. -/
def layer (l : List S.Colour) (p : S.Piece) (r : List S.Colour) : S.Diagram K :=
  FreeAlgebra.ι K (l, p, r)

/-- Drawing the strands `l` on the left and `r` on the right of every layer. -/
def whiskLayers (l r : List S.Colour) (d : List S.Layer) : List S.Layer :=
  d.map fun x => (l ++ x.1, x.2.1, x.2.2 ++ r)

/-- The product of a list of layers, the lowest first. -/
def layerProd (d : List S.Layer) : S.Diagram K :=
  (d.map (FreeAlgebra.ι K)).prod

variable (S)

/-- A list of layers read from the word `s` at the bottom fits together and ends at the word `t`
at the top. -/
abbrev IsWeb (s t : List S.Colour) (d : List S.Layer) : Prop :=
  IsDiag (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod () s t d

/-- The elementary moves of planar isotopy between lists of layers with the same two boundary
words: distant layers exchange their heights, a zigzag is straight, and a vertex whose first leg
is bent over to the last place is the turned vertex.

See more: kuperberg-spiders p.10
Convention: isotopy moves no label: turning bends the first leg over, so the same vertex is then read from its next edge, which is its `turn`: another reading of a vertex with a distinguished edge, the same of one without. -/
inductive IsotopyMove : List S.Colour → List S.Colour → List S.Layer → List S.Layer → Prop
  /-- Two distant pieces exchange their heights. -/
  | exchange (a : List S.Colour) (p : S.Piece) (b : List S.Colour) (p' : S.Piece)
      (c : List S.Colour) :
      IsotopyMove (a ++ p.dom ++ b ++ p'.dom ++ c) (a ++ p.cod ++ b ++ p'.cod ++ c)
        [(a, p, b ++ p'.dom ++ c), (a ++ p.cod ++ b, p', c)]
        [(a ++ p.dom ++ b, p', c), (a, p, b ++ p'.cod ++ c)]
  /-- A strand that turns first at a cup on its left is straight. -/
  | zigzagLeft (c : S.Colour) : IsotopyMove [c] [c]
      [([], .cup c, [c]), ([c], .cap (S.dual c), [])] []
  /-- A strand that turns first at a cup on its right is straight. -/
  | zigzagRight (c : S.Colour) : IsotopyMove [c] [c]
      [([c], .cup (S.dual c), []), ([], .cap c, [c])] []
  /-- Bending the first leg of a vertex over to the last place turns the vertex. -/
  | turn (v : S.Vertex) (c : S.Colour) (t : List S.Colour) (h : S.legs v = c :: t) :
      IsotopyMove [] (t ++ [c])
        [([], .cup (S.dual c), []), ([S.dual c], .vertex v, [c]),
          ([], .cap (S.dual c), t ++ [c])]
        [([], .vertex (S.turn v), [])]

/-- The differences of the two sides of the elementary moves of planar isotopy. -/
def isotopyRelations (K : Type u) [CommRing K] : S.Relations K := fun s t =>
  {m | ∃ x y, S.IsotopyMove s t x y ∧ m = layerProd K x - layerProd K y}

/-- A planar web from the word `s` to the word `t`, in general position with respect to the
height: the list of its layers, the lowest first. -/
abbrev Web (s t : List S.Colour) : Type :=
  {d : List S.Layer // S.IsWeb s t d}

variable {S}

/-- One move of planar isotopy inside a web: the webs agree below and above a slab, and in the
slab they are the two sides of an elementary move between the same vertical strands. -/
def IsotopyStep {s t : List S.Colour} (d d' : S.Web s t) : Prop :=
  ∃ (l r s' t' : List S.Colour) (x y below above : List S.Layer),
    S.IsotopyMove s' t' x y ∧ S.IsWeb s' t' x ∧ S.IsWeb s' t' y ∧
    S.IsWeb s (l ++ s' ++ r) below ∧ S.IsWeb (l ++ t' ++ r) t above ∧
    d.1 = below ++ whiskLayers l r x ++ above ∧ d'.1 = below ++ whiskLayers l r y ++ above

/-- Two webs are isotopic, relative to their ends, when finitely many moves join them. -/
def Isotopic {s t : List S.Colour} (d d' : S.Web s t) : Prop :=
  Relation.EqvGen IsotopyStep d d'

/-- A web contains the local picture `w` when, after an isotopy, a slab of it consists of `w`
between vertical strands. -/
def Contains {s t s' t' : List S.Colour} (d : S.Web s t) (w : S.Web s' t') : Prop :=
  ∃ (l r : List S.Colour) (below above : List S.Layer) (d' : S.Web s t),
    S.IsWeb s (l ++ s' ++ r) below ∧ S.IsWeb (l ++ t' ++ r) t above ∧
    d'.1 = below ++ whiskLayers l r w.1 ++ above ∧ Isotopic d d'

/-- Planar webs from `s` to `t` up to isotopy relative to the ends.

See more: kuperberg-spiders p.10
Convention: `W(x₁ … xₙ)` is `WebClass S [] [x₁, …, xₙ]`, the disk being a strip with all ends on top, read left to right as a vertex's legs are; other lower words are ends bent down; isotopy is exchanging heights of distant layers, straightening a zigzag, and turning a vertex, which moves only the starting leg. -/
def WebClass (S : PlanarWebSignature) (s t : List S.Colour) : Type :=
  Quot (IsotopyStep (S := S) (s := s) (t := t))

/-- The spans of lists of layers that fit together from the word `s` to the word `t`. -/
abbrev webSpan (K : Type u) [CommRing K] (s t : List S.Colour) : Submodule K (S.Diagram K) :=
  cells K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod () s t

end PlanarWebSignature

open PlanarWebSignature

/-- The category of planar webs of the signature `S` modulo the relations `rel`: an object is a
word of colours, a morphism is a linear combination of webs in a strip modulo planar isotopy and
`rel`, applied inside webs.  The composition is stacking and the tensor product is juxtaposition.

A member of `rel s t` that is not a combination of webs from `s` to `t` imposes nothing.

See more: kuperberg-spiders p.11
See more: ckm-webs-quantum-skew p.5
Convention: webs up to planar isotopy are lists of layers (cup, cap, vertex) up to height exchange, zigzags and turning a vertex, the presentation of the free strict pivotal category; any signature, commutative ring and set of relations, with `rel` empty for the free spider category. -/
structure PlanarWebCategory {K : Type u} [CommRing K] (S : PlanarWebSignature)
    (rel : S.Relations K) where
  /-- The word of colours. -/
  word : List S.Colour

namespace PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- The relations imposed on webs: isotopy and the given ones. -/
def allRelations (rel : S.Relations K) :
    Unit → List S.Colour → List S.Colour → Set (S.Diagram K) :=
  fun _ s t => S.isotopyRelations K s t ∪ rel s t

/-- The module of webs from `s` to `t`. -/
abbrev WebHom (rel : S.Relations K) (s t : List S.Colour) : Type u :=
  Hom₂ K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod (allRelations rel) () s t

/-- The category of webs: a morphism between two words is a linear combination of webs in a strip between them modulo planar isotopy and the relations, and the composition is stacking, the first morphism below.

See more: kuperberg-spiders p.11 -/
instance category : Category (PlanarWebCategory S rel) where
  Hom s t := WebHom rel s.word t.word
  id s := Hom₂.one (allRelations rel) () s.word
  comp f g := Hom₂.comp f g
  id_comp := Hom₂.one_comp
  comp_id := Hom₂.comp_one
  assoc := Hom₂.comp_assoc

/-- Morphisms of webs are added as linear combinations.

See more: kuperberg-spiders p.11 -/
instance preadditive : Preadditive (PlanarWebCategory S rel) where
  homGroup _ _ := Hom₂.addCommGroup ..
  add_comp _ _ _ f f' g := Hom₂.add_comp f f' g
  comp_add _ _ _ f g g' := Hom₂.comp_add f g g'

/-- Morphisms of webs are multiplied by scalars as linear combinations.

See more: kuperberg-spiders p.11 -/
instance linear : Linear K (PlanarWebCategory S rel) where
  homModule _ _ := Hom₂.module ..
  smul_comp _ _ _ c f g := Hom₂.smul_comp c f g
  comp_smul _ _ _ f c g := Hom₂.comp_smul c f g

/-- The morphism given by a combination of lists of layers between the two words.

See more: kuperberg-spiders p.11 -/
def homMk {s t : PlanarWebCategory S rel} (m : S.Diagram K) (hm : m ∈ webSpan K s.word t.word) :
    s ⟶ t :=
  Hom₂.mk (allRelations rel) m hm

/-- The morphism of an equality of objects is the empty web. -/
theorem eqToHom_eq_homMk {s t : PlanarWebCategory S rel} (h : s = t) :
    eqToHom h = homMk 1 (one_mem_cells_of_eq () (congrArg word h)) := by
  subst h
  rfl

/-- Two combinations of webs give the same morphism when they are equal. -/
theorem homMk_congr {s t : PlanarWebCategory S rel} {m n : S.Diagram K} (h : m = n)
    {hm : m ∈ webSpan K s.word t.word} {hn : n ∈ webSpan K s.word t.word} :
    homMk m hm = homMk n hn :=
  Hom₂.mk_congr h

/-- A morphism of webs with the strands `X` drawn on its left. -/
def leftStrands (X : PlanarWebCategory S rel) {Y Y' : PlanarWebCategory S rel} (f : Y ⟶ Y') :
    ({ word := X.word ++ Y.word } : PlanarWebCategory S rel) ⟶ { word := X.word ++ Y'.word } :=
  Hom₂.whisker X.word [] rfl (List.append_nil _) (List.append_nil _) f

/-- A morphism of webs with the strands `Y` drawn on its right. -/
def rightStrands {X X' : PlanarWebCategory S rel} (f : X ⟶ X') (Y : PlanarWebCategory S rel) :
    ({ word := X.word ++ Y.word } : PlanarWebCategory S rel) ⟶ { word := X'.word ++ Y.word } :=
  Hom₂.whisker [] Y.word rfl rfl rfl f

/-- The tensor product of words is concatenation and that of webs is juxtaposition, the left factor on the left; the unit is the empty word, and associator and unitors are identities.

See more: kuperberg-spiders p.11 -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (PlanarWebCategory S rel) where
  tensorObj X Y := ⟨X.word ++ Y.word⟩
  tensorUnit := ⟨[]⟩
  whiskerLeft := leftStrands
  whiskerRight := rightStrands
  tensorHom {_ Y₁ X₂ _} f g := rightStrands f X₂ ≫ leftStrands Y₁ g
  associator X Y Z := eqToIso (congrArg mk (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (congrArg mk (List.nil_append X.word))
  rightUnitor X := eqToIso (congrArg mk (List.append_nil X.word))

/-- The word of a tensor product of objects is the concatenation of their words. -/
@[simp]
theorem word_tensor (X Y : PlanarWebCategory S rel) : (X ⊗ Y).word = X.word ++ Y.word := rfl

/-- The word of the unit object is empty. -/
@[simp]
theorem word_unit : (𝟙_ (PlanarWebCategory S rel)).word = [] := rfl

/-- The exchange of the heights of two webs side by side. -/
theorem whisker_exchange' {X X' Y Y' : PlanarWebCategory S rel} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ▷ Y ≫ X' ◁ g = X ◁ g ≫ f ▷ Y' :=
  Hom₂.whisker_exchange (x := Y.word) (y := Y'.word) (p := X.word) (q := X'.word) rfl rfl g f

/-- Strands on the left respect stacking. -/
theorem whiskerLeft_comp' (X : PlanarWebCategory S rel) {Y Y' Y'' : PlanarWebCategory S rel}
    (f : Y ⟶ Y') (g : Y' ⟶ Y'') : X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g :=
  Hom₂.whisker_comp X.word [] rfl (List.append_nil _) (List.append_nil _) (List.append_nil _) f g

/-- Strands on the right respect stacking. -/
theorem comp_whiskerRight' {X X' X'' : PlanarWebCategory S rel} (f : X ⟶ X') (g : X' ⟶ X'')
    (Y : PlanarWebCategory S rel) : (f ≫ g) ▷ Y = f ▷ Y ≫ g ▷ Y :=
  Hom₂.whisker_comp [] Y.word rfl rfl rfl rfl f g

/-- Strands on the left of straight strands. -/
theorem whiskerLeft_id' (X Y : PlanarWebCategory S rel) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  Hom₂.mk_congr (map_one _)

/-- Strands on the right of straight strands. -/
theorem id_whiskerRight' (X Y : PlanarWebCategory S rel) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) :=
  Hom₂.mk_congr (map_one _)

/-- Straight strands side by side are straight strands. -/
theorem id_tensorHom_id' (X₁ X₂ : PlanarWebCategory S rel) :
    (𝟙 X₁ ⊗ₘ 𝟙 X₂) = 𝟙 (X₁ ⊗ X₂) := by
  change 𝟙 X₁ ▷ X₂ ≫ X₁ ◁ 𝟙 X₂ = _
  rw [whiskerLeft_id', id_whiskerRight', Category.id_comp]

/-- Stacking commutes with juxtaposition. -/
theorem tensorHom_comp_tensorHom' {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : PlanarWebCategory S rel} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  change (f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ≫ (g₁ ▷ Y₂ ≫ Z₁ ◁ g₂) = (f₁ ≫ g₁) ▷ X₂ ≫ Z₁ ◁ (f₂ ≫ g₂)
  rw [comp_whiskerRight', whiskerLeft_comp', Category.assoc, Category.assoc,
    ← Category.assoc (Y₁ ◁ f₂), ← whisker_exchange', Category.assoc]

/-- Juxtaposition is associative. -/
theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : PlanarWebCategory S rel} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  obtain ⟨m₁, h₁, rfl⟩ := Hom₂.exists_mk f₁
  obtain ⟨m₂, h₂, rfl⟩ := Hom₂.exists_mk f₂
  obtain ⟨m₃, h₃, rfl⟩ := Hom₂.exists_mk f₃
  change _ ≫ eqToHom (congrArg mk (List.append_assoc Y₁.word Y₂.word Y₃.word)) =
    eqToHom (congrArg mk (List.append_assoc X₁.word X₂.word X₃.word)) ≫ _
  rw [eqToHom_eq_homMk, eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [whisk_whisk, map_mul, mul_assoc])

/-- The empty web on the left changes nothing. -/
theorem leftUnitor_naturality' {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) :
    𝟙_ (PlanarWebCategory S rel) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  obtain ⟨m, h, rfl⟩ := Hom₂.exists_mk f
  change _ ≫ eqToHom (congrArg mk (List.nil_append Y.word)) =
    eqToHom (congrArg mk (List.nil_append X.word)) ≫ _
  rw [eqToHom_eq_homMk, eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp)

/-- The empty web on the right changes nothing. -/
theorem rightUnitor_naturality' {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) :
    f ▷ 𝟙_ (PlanarWebCategory S rel) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  obtain ⟨m, h, rfl⟩ := Hom₂.exists_mk f
  change _ ≫ eqToHom (congrArg mk (List.append_nil Y.word)) =
    eqToHom (congrArg mk (List.append_nil X.word)) ≫ _
  rw [eqToHom_eq_homMk, eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp)

/-- The pentagon of concatenations. -/
theorem pentagon' (W X Y Z : PlanarWebCategory S rel) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  change eqToHom (congrArg mk (List.append_assoc W.word X.word Y.word)) ▷ Z ≫
      eqToHom (congrArg mk (List.append_assoc W.word (X.word ++ Y.word) Z.word)) ≫
        W ◁ eqToHom (congrArg mk (List.append_assoc X.word Y.word Z.word)) =
    eqToHom (congrArg mk (List.append_assoc (W.word ++ X.word) Y.word Z.word)) ≫
      eqToHom (congrArg mk (List.append_assoc W.word X.word (Y.word ++ Z.word)))
  simp only [eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp)

/-- The triangle of concatenations. -/
theorem triangle' (X Y : PlanarWebCategory S rel) :
    (α_ X (𝟙_ (PlanarWebCategory S rel)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  change eqToHom (congrArg mk (List.append_assoc X.word [] Y.word)) ≫
      X ◁ eqToHom (congrArg mk (List.nil_append Y.word)) =
    eqToHom (congrArg mk (List.append_nil X.word)) ▷ Y
  simp only [eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp)

instance monoidalCategory : MonoidalCategory (PlanarWebCategory S rel) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id := id_tensorHom_id'
  tensorHom_comp_tensorHom := tensorHom_comp_tensorHom'
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality := associator_naturality'
  leftUnitor_naturality := leftUnitor_naturality'
  rightUnitor_naturality := rightUnitor_naturality'
  pentagon := pentagon'
  triangle := triangle'

/-- Strands on the left of a sum of webs. -/
theorem whiskerLeft_add' (X : PlanarWebCategory S rel) {Y Z : PlanarWebCategory S rel}
    (f g : Y ⟶ Z) : X ◁ (f + g) = X ◁ f + X ◁ g :=
  Hom₂.whisker_add X.word [] rfl (List.append_nil _) (List.append_nil _) f g

/-- Strands on the right of a sum of webs. -/
theorem add_whiskerRight' {Y Z : PlanarWebCategory S rel} (f g : Y ⟶ Z)
    (X : PlanarWebCategory S rel) : (f + g) ▷ X = f ▷ X + g ▷ X :=
  Hom₂.whisker_add [] X.word rfl rfl rfl f g

/-- Strands on the left of a multiple of a web. -/
theorem whiskerLeft_smul' (X : PlanarWebCategory S rel) {Y Z : PlanarWebCategory S rel} (r : K)
    (f : Y ⟶ Z) : X ◁ (r • f) = r • X ◁ f :=
  Hom₂.whisker_smul X.word [] rfl (List.append_nil _) (List.append_nil _) r f

/-- Strands on the right of a multiple of a web. -/
theorem smul_whiskerRight' (r : K) {Y Z : PlanarWebCategory S rel} (f : Y ⟶ Z)
    (X : PlanarWebCategory S rel) : (r • f) ▷ X = r • f ▷ X :=
  Hom₂.whisker_smul [] X.word rfl rfl rfl r f

instance monoidalPreadditive : MonoidalPreadditive (PlanarWebCategory S rel) where
  whiskerLeft_zero := Hom₂.mk_congr (map_zero _)
  zero_whiskerRight := Hom₂.mk_congr (map_zero _)
  whiskerLeft_add f g := whiskerLeft_add' _ f g
  add_whiskerRight f g := add_whiskerRight' f g _

instance monoidalLinear : MonoidalLinear K (PlanarWebCategory S rel) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_smul' X r f
  smul_whiskerRight r _ _ f X := smul_whiskerRight' r f X

/-- Webs that differ by a move of isotopy give the same morphism. -/
theorem homMk_eq_of_isotopyStep {s t : PlanarWebCategory S rel} {d d' : S.Web s.word t.word}
    (h : IsotopyStep d d') :
    (homMk (layerProd K d.1) (prod_mem_cells d.2) : s ⟶ t) =
      homMk (layerProd K d'.1) (prod_mem_cells d'.2) := by
  obtain ⟨l, r, s', t', x, y, below, above, hm, hx, hy, hb, ha, e, e'⟩ := h
  refine Hom₂.mk_eq_mk_iff.2 (Submodule.subset_span ⟨l, r, s', t', layerProd K x - layerProd K y,
    layerProd K below, layerProd K above, .inl (.inl ⟨x, y, hm, rfl⟩),
    sub_mem (prod_mem_cells hx) (prod_mem_cells hy), prod_mem_cells hb, prod_mem_cells ha, ?_⟩)
  simp only [layerProd, whiskLayers, e, e', List.map_append, List.prod_append, map_sub,
    whisk_prod, mul_sub, sub_mul]

/-- The morphism of a web up to isotopy. -/
def ofWebClass {s t : PlanarWebCategory S rel} : S.WebClass s.word t.word → (s ⟶ t) :=
  Quot.lift (fun d => homMk (layerProd K d.1) (prod_mem_cells d.2))
    fun _ _ h => homMk_eq_of_isotopyStep h

variable (rel)

/-- The object of one strand of colour `c`. -/
def ofColour (c : S.Colour) : PlanarWebCategory S rel where
  word := [c]

/-- The web with the single layer `(l, p, r)`. -/
def pieceHom (l : List S.Colour) (p : S.Piece) (r : List S.Colour) :
    ({ word := l ++ p.dom ++ r } : PlanarWebCategory S rel) ⟶ { word := l ++ p.cod ++ r } :=
  homMk (layer K l p r) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)

/-- The two ends of a bare strand: a strand `c` and, to its right, its dual. -/
abbrev bareEnds (c : S.Colour) : PlanarWebCategory S rel :=
  ofColour rel c ⊗ ofColour rel (S.dual c)

/-- The cup from nothing to a strand `c` and its dual. -/
def cup (c : S.Colour) : 𝟙_ (PlanarWebCategory S rel) ⟶ bareEnds rel c :=
  pieceHom rel [] (.cup c) []

/-- The cap from a strand `c` and its dual to nothing. -/
def cap (c : S.Colour) : bareEnds rel c ⟶ 𝟙_ (PlanarWebCategory S rel) :=
  pieceHom rel [] (.cap c) []

/-- The vertex `v`, as a web from nothing to its legs. -/
def vertex (v : S.Vertex) : 𝟙_ (PlanarWebCategory S rel) ⟶ { word := S.legs v } :=
  pieceHom rel [] (.vertex v) [] ≫ eqToHom (by simp [Piece.cod])

end PlanarWebCategory

end Skein
