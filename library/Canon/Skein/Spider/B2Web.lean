/-
The basis webs of Kuperberg's B2 spider, with its tetravalent vertex.
-/
import Canon.Skein.Spider.B2Spider

/-!
# The tetravalent vertex and the basis webs of the B2 spider

A basis web has no edge that is a double strand between two vertices; such an edge is traded for a
tetravalent vertex `X = H - A`, where `H` is the web of a double edge between two vertices and `A`
the pairing of its four legs with the same two pairs.

## Main definitions

* `Skein.B2.tetravalentVertex v`: the morphism `H - A` that a tetravalent vertex stands for.
* `Skein.B2.IsNonElliptic`: the basis condition on such webs up to isotopy.
* `Skein.B2.basisWeb`: the morphism of such a web, each tetravalent vertex replaced by `H - A`.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.B2

open PlanarWebSignature QuantumGroup

open Strand

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The tetravalent vertex: the morphism from the empty word to four single strands given by the
web of two trivalent vertices on a common double edge less the two arcs that join the same pairs
of legs.  The flip relation makes it invariant under rotation.

See more: kuperberg-spiders p.14
Convention: the four legs are read upwards and paired as `12|34`; by the flip relation the other pairing `23|41` gives the same morphism. -/
def tetravalentVertex :
    (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩ :=
  PlanarWebCategory.homMk (crossWeb K) (sub_mem
    (prod_mem_cells (show signature.IsWeb [] [single, single, single, single] hLayers by
      repeat' constructor))
    (prod_mem_cells (show signature.IsWeb [] [single, single, single, single] aLayers by
      repeat' constructor)))

/-- The legs outside a face of a corner at which both edges of the face are single: the double
leg of a trivalent vertex, or two single legs of a tetravalent one. -/
def cornerOuter (tetravalent : Bool) : List extendedSignature.Colour :=
  cond tetravalent [single, single] [double]

/-- The vertex of a corner, turned so that the two edges of the face are its first two legs
(`0`), its first and last legs (`1`) or its last two legs (`2`). -/
def cornerVertex (tetravalent : Bool) (i : Fin 3) : extendedSignature.Vertex :=
  cond tetravalent none (some i)

/-- A monogon. -/
def monogonLayers (a : Bool) : List extendedSignature.Layer :=
  [([], .vertex (cornerVertex a 0), []), ([], .cap single, cornerOuter a)]

/-- A bigon face. -/
def bigonFaceLayers (a b : Bool) : List extendedSignature.Layer :=
  [([], .vertex (cornerVertex a 2), []),
    (cornerOuter a ++ [single, single], .vertex (cornerVertex b 0), []),
    (cornerOuter a ++ [single], .cap single, single :: cornerOuter b),
    (cornerOuter a, .cap single, cornerOuter b)]

/-- A triangle face. -/
def triangleFaceLayers (a b c : Bool) : List extendedSignature.Layer :=
  [([], .vertex (cornerVertex a 2), []),
    (cornerOuter a ++ [single, single], .vertex (cornerVertex c 0), []),
    (cornerOuter a ++ [single], .cap single, single :: cornerOuter c),
    (cornerOuter a ++ [single], .vertex (cornerVertex b 1), single :: cornerOuter c),
    (cornerOuter a, .cap single, cornerOuter b ++ single :: single :: cornerOuter c),
    (cornerOuter a ++ cornerOuter b, .cap single, cornerOuter c)]

/-- An internal double edge: two trivalent vertices joined by a double strand. -/
def doubleEdgeLayers : List extendedSignature.Layer :=
  [([], .vertex (some 0), []), ([single, single, double], .vertex (some 2), []),
    ([single, single], .cap double, [single, single])]

/-- A monogon is a web. -/
theorem monogonLayers_isWeb (a : Bool) :
    extendedSignature.IsWeb [] (cornerOuter a) (monogonLayers a) := by
  cases a <;> (repeat' constructor)

/-- A bigon face is a web. -/
theorem bigonFaceLayers_isWeb (a b : Bool) :
    extendedSignature.IsWeb [] (cornerOuter a ++ cornerOuter b) (bigonFaceLayers a b) := by
  cases a <;> cases b <;> (repeat' constructor)

/-- A triangle face is a web. -/
theorem triangleFaceLayers_isWeb (a b c : Bool) :
    extendedSignature.IsWeb [] (cornerOuter a ++ cornerOuter b ++ cornerOuter c)
      (triangleFaceLayers a b c) := by
  cases a <;> cases b <;> cases c <;> (repeat' constructor)

/-- An internal double edge is a web. -/
theorem doubleEdgeLayers_isWeb :
    extendedSignature.IsWeb [] [single, single, single, single] doubleEdgeLayers := by
  repeat' constructor

/-- A loop of a given strand is a web. -/
theorem loop_isWeb (c : Strand) :
    extendedSignature.IsWeb [] [] [([], .cup c, []), ([], .cap c, [])] := by
  cases c <;> (repeat' constructor)

/-- A web up to isotopy, tetravalent vertices allowed, is a basis web when no web in its class
has an internal double edge, a loop, or a face with fewer than four sides: the faces whose total
exterior angle is below `360°` for the source's formal angles.  For the drawing of a web this says
that no double edge joins two vertices and that the exterior angles of each internal face, for the
formal angles `90°` and `135°` of the source, add up to at least `360°`:
`Skein.B2.isNonElliptic_iff_exteriorAngle`.

See more: kuperberg-spiders p.15
Convention: webs with tetravalent vertices; without internal double edges every corner of a face has formal exterior angle `90°`. -/
def IsNonElliptic {s t : List extendedSignature.Colour} (c : extendedSignature.WebClass s t) :
    Prop :=
  ∀ d : extendedSignature.Web s t, Quot.mk _ d = c →
    ¬ Contains d (⟨doubleEdgeLayers, doubleEdgeLayers_isWeb⟩ :
        extendedSignature.Web [] [single, single, single, single]) ∧
    (∀ l, ¬ Contains d (⟨_, loop_isWeb l⟩ : extendedSignature.Web [] [])) ∧
    (∀ a, ¬ Contains d (⟨_, monogonLayers_isWeb a⟩ : extendedSignature.Web [] (cornerOuter a))) ∧
    (∀ a b, ¬ Contains d
      (⟨_, bigonFaceLayers_isWeb a b⟩ :
        extendedSignature.Web [] (cornerOuter a ++ cornerOuter b))) ∧
    ∀ a b e, ¬ Contains d (⟨_, triangleFaceLayers_isWeb a b e⟩ :
      extendedSignature.Web [] (cornerOuter a ++ cornerOuter b ++ cornerOuter e))

variable (K) in
/-- A piece with the tetravalent vertex replaced by `H - A`. -/
def expandPiece : extendedSignature.Piece → signature.Diagram K
  | .cup c => layer K [] (.cup c) []
  | .cap c => layer K [] (.cap c) []
  | .vertex (some i) => layer K [] (.vertex i) []
  | .vertex none => crossWeb K

variable (K) in
/-- A list of layers with every tetravalent vertex replaced by `H - A`. -/
def expand (d : List extendedSignature.Layer) : signature.Diagram K :=
  (d.map fun x => whisk K x.1 x.2.2 (expandPiece K x.2.1)).prod

/-- An expanded piece is a combination of webs between the words of the piece. -/
theorem expandPiece_mem (p : extendedSignature.Piece) :
    expandPiece K p ∈ webSpan K (S := signature) p.dom p.cod := by
  rcases p with c | c | (_ | i)
  · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  · exact ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  · refine sub_mem (prod_mem_cells ?_) (prod_mem_cells ?_) <;> (repeat' constructor)
  · exact ι_mem_cells ⟨rfl, rfl, rfl, List.append_nil _⟩

/-- Expanding an isotopy-independent web gives a combination of webs with the same ends. -/
theorem expand_mem {s t : List extendedSignature.Colour} :
    ∀ {d : List extendedSignature.Layer}, extendedSignature.IsWeb s t d →
      expand K d ∈ webSpan K (S := signature) s t
  | [], h => by
    cases h
    exact one_mem_cells () _
  | x :: d, ⟨_, _, hs, hd⟩ => by
    subst hs
    rw [expand, List.map_cons, List.prod_cons]
    exact mul_mem_cells (whisk_mem_cells x.1 x.2.2 (expandPiece_mem x.2.1)) (expand_mem hd)

/-- Expansion commutes with drawing strands on both sides. -/
theorem expand_whiskLayers (l r : List extendedSignature.Colour)
    (d : List extendedSignature.Layer) :
    expand K (whiskLayers l r d) = whisk K l r (expand K d) := by
  rw [expand, expand, whiskLayers, List.map_map, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => (whisk_whisk l x.1 r x.2.2 _).symm

/-- Expansion is multiplicative. -/
theorem expand_append (d d' : List extendedSignature.Layer) :
    expand K (d ++ d') = expand K d * expand K d' := by
  simp [expand]

/-- A move of isotopy expands to a relation. -/
theorem expand_sub_mem_ideal {s t : List extendedSignature.Colour}
    {x y : List extendedSignature.Layer} (h : extendedSignature.IsotopyMove s t x y)
    (hx : extendedSignature.IsWeb s t x) (hy : extendedSignature.IsWeb s t y) :
    expand K x - expand K y ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations v)) () s t := by
  have hm : expand K x - expand K y ∈ webSpan K (S := signature) s t :=
    sub_mem (expand_mem hx) (expand_mem hy)
  cases h with
  | exchange a p b p' c =>
    have h := exchange_mem_ideal (R := PlanarWebCategory.allRelations (relations v))
      (whisk_mem_cells (a := ()) b c (expandPiece_mem (K := K) p'))
      (whisk_left_mem_cells (a := ()) a (expandPiece_mem (K := K) p))
    simpa [expand, whisk_whisk, List.append_assoc] using h
  | zigzagLeft c =>
    refine mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
      (Or.inl ⟨_, _, IsotopyMove.zigzagLeft (S := signature) c, ?_⟩) hm
    simp [expand, expandPiece, layer, layerProd]
  | zigzagRight c =>
    refine mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
      (Or.inl ⟨_, _, IsotopyMove.zigzagRight (S := signature) c, ?_⟩) hm
    simp [expand, expandPiece, layer, layerProd]
  | turn w c u hw =>
    rcases w with _ | i
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hw.symm
      refine mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
        (Or.inr ?_) hm
      show Relation _ _ _ _
      have e : expand K
            [([], .cup single, []), ([single], .vertex none, [single]),
              ([], .cap single, [single, single, single, single])] -
          expand K [([], .vertex none, [])] = rotated K (crossWeb K) - crossWeb K := by
        simp [expand, expandPiece, rotated, layer, mul_assoc]
      exact e ▸ Relation.flip
    · refine mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
        (Or.inl ⟨_, _, IsotopyMove.turn (S := signature) i c u hw, ?_⟩) hm
      simp [expand, expandPiece, layer, layerProd]

/-- The morphism of a web up to isotopy whose tetravalent vertices stand for `H - A`; it does not
depend on the web chosen in the class. -/
def expandClass {s t : List extendedSignature.Colour}
    (c : extendedSignature.WebClass s t) : (⟨s⟩ : Spider v) ⟶ ⟨t⟩ :=
  Quot.lift (fun d : extendedSignature.Web s t =>
      PlanarWebCategory.homMk (expand K d.1) (expand_mem d.2))
    (fun d d' h => by
      obtain ⟨l, r, s', t', x, y, below, above, hm, hx, hy, hb, ha, e, e'⟩ := h
      refine Hom₂.mk_eq_mk_iff.2 ?_
      rw [e, e', expand_append, expand_append, expand_append, expand_append, ← sub_mul, ← mul_sub,
        expand_whiskLayers, expand_whiskLayers, ← map_sub]
      exact mul_mem_ideal_of_mem_cells
        (mul_mem_ideal_of_mem_cells' (expand_mem hb)
          (whisk_mem_ideal l r (expand_sub_mem_ideal _ hm hx hy))) (expand_mem ha)) c

/-- The element of the web space of `s` in the B2 spider given by a basis web with the ends `s`.

See more: kuperberg-spiders p.15
Convention: the web space of `s` is the module of morphisms from the unit object, the empty word, to `s` in `Skein.B2.Spider v`; each tetravalent vertex has the value `H` less the pair of arcs. -/
def basisWeb {s : List signature.Colour}
    (c : {c : extendedSignature.WebClass [] s // IsNonElliptic c}) :
    𝟙_ (Spider v) ⟶ ⟨s⟩ :=
  expandClass v c.1

end Skein.B2
