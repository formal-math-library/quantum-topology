/-
Kuperberg's G2 spider by generators and relations.
-/
import Canon.QuantumGroup.QNumber
import Canon.Skein.Spider.G2Signature

/-!
# The relations of the G2 spider

A G2 web has unoriented single and double strands and trivalent vertices.  The relations evaluate
the two loops, the faces with at most five single sides and the two smallest faces with double legs,
and expand a double edge into single strands.  The spider on single strands
(`Canon.Skein.Spider.G2Spider`) imposes those of them that speak of single strands only.

The source's list has no relation for a face with a double leg, although it counts such a face as
reducible when its angles are small.  The invariant tensors of representations force the values of
the two that are added here, and the values of the other reducible faces with double legs follow
where `q + 2 + q⁻¹` and the denominators of the expansion are units.

A face is elliptic when its formal exterior angles add up to less than a full turn; on single
strands alone this means fewer than six sides.

## Main definitions

* `Skein.G2.relations q`: the relations on webs of single and double strands.
* `Skein.G2.singleRelations q`: those of them that are combinations of webs of single strands.
* `Skein.G2.polygonLayers m`: a face with `m + 2` sides, one leg at each corner.
* `Skein.G2.formalAngle`, `Skein.G2.faceLayers w`: the angle at a corner, and the face with the
  outer edges `w`.
* `Skein.G2.IsNonElliptic`: webs up to isotopy with no loop and no elliptic face.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.G2

open PlanarWebSignature QuantumGroup

/-- A layer between `l` strands on the left and `r` on the right. -/
abbrev between (l : ℕ) (p : singleSignature.Piece) (r : ℕ) : singleSignature.Layer :=
  (strands l, p, strands r)

/-- A loop. -/
def loopLayers : List singleSignature.Layer :=
  [between 0 (.cup ()) 0, between 0 (.cap ()) 0]

/-- A monogon with one leg. -/
def monogonLayers : List singleSignature.Layer :=
  [between 0 (.vertex ()) 0, between 0 (.cap ()) 1]

/-- A bigon on a strand. -/
def bigonLayers : List singleSignature.Layer :=
  [between 1 (.vertex ()) 0, between 0 (.cap ()) 2, between 2 (.vertex ()) 0,
    between 1 (.cap ()) 2, between 0 (.cap ()) 1]

/-- A face with `m + 2` sides and one leg at each corner: the two outer corners are joined below,
the other `m` corners are inserted above that arc from left to right. -/
def polygonLayers (m : ℕ) : List singleSignature.Layer :=
  [between 0 (.vertex ()) 0, between 3 (.vertex ()) 0, between 2 (.cap ()) 2] ++
    (List.range m).flatMap (fun i => [between (i + 2) (.vertex ()) 2, between (i + 1) (.cap ()) 4])
      ++ [between (m + 1) (.cap ()) 1]

/-- The tree of two vertices that joins four legs as `12|34`. -/
def treeLayers : List singleSignature.Layer :=
  [between 0 (.vertex ()) 0, between 3 (.vertex ()) 0, between 2 (.cap ()) 2]

/-- The tree of three vertices on five legs whose middle vertex carries the third leg. -/
def fiveTreeLayers : List singleSignature.Layer :=
  [between 0 (.vertex ()) 0, between 3 (.vertex ()) 0, between 2 (.cap ()) 2,
    between 4 (.vertex ()) 0, between 3 (.cap ()) 2]

/-- A strand joining the first two of five legs beside a vertex on the other three. -/
def strandVertexLayers : List singleSignature.Layer :=
  [between 0 (.cup ()) 0, between 2 (.vertex ()) 0]

variable {K : Type u} [CommRing K]

/-- A combination on `k` legs rotated by bending its first leg over to the last place. -/
def rotated (k : ℕ) (m : singleSignature.Diagram K) : singleSignature.Diagram K :=
  layer (S := singleSignature) K [] (.cup ()) [] * whisk K (strands 1) (strands 1) m *
    layer (S := singleSignature) K [] (.cap ()) (strands k)

variable (v : Kˣ)

/-- The power `q ^ a` in the ground ring. -/
abbrev power (a : ℤ) : K :=
  ((v ^ a : Kˣ) : K)

/-- A piece of a web of single strands among the pieces of all webs. -/
def singlePiece : singleSignature.Piece → signature.Piece
  | .cup _ => .cup Strand.single
  | .cap _ => .cap Strand.single
  | .vertex _ => .vertex none

/-- A word of single strands among all words. -/
abbrev singleWord (s : List singleSignature.Colour) : List signature.Colour :=
  s.map fun _ => Strand.single

/-- A combination of webs of single strands as a combination of webs. -/
def embedSingle : singleSignature.Diagram K →ₐ[K] signature.Diagram K :=
  FreeAlgebra.lift K fun x =>
    layer K (singleWord x.1) (singlePiece x.2.1) (singleWord x.2.2)

open Strand in
/-- A loop of a double strand. -/
def doubleLoopLayers : List signature.Layer :=
  [([], .cup double, []), ([], .cap double, [])]

open Strand in
/-- A double edge upright between a vertex on two single strands from below and one on two single
strands from above. -/
def doubleEdgeLayers : List signature.Layer :=
  [([], .vertex (some 2), [single, single]), ([double, single], .cap single, [single]),
    ([double], .cap single, []), ([], .vertex (some 0), [double]),
    ([single, single], .cap double, [])]

/-- The corners of a face from left to right, above the arc that starts it, and the arc that closes
it.  An edge leaves the face at each of them, after the edges `done` of the earlier ones. -/
def cornerLayers (done : List Strand) : List Strand → List signature.Layer
  | [] => [(done, .cap Strand.single, [])]
  | c :: w =>
    (done ++ [Strand.single], .vertex (if c = Strand.double then some 1 else none),
        [Strand.single]) ::
      (done, .cap Strand.single, [c, Strand.single, Strand.single]) :: cornerLayers (done ++ [c]) w

/-- A face with single sides that the edges `w` leave at its corners; without corners it is a
loop. -/
def faceLayers (w : List Strand) : List signature.Layer :=
  ([], .cup Strand.single, []) :: cornerLayers [] w

/-- A horizontal edge between two upright strands. -/
def rungLayers : List singleSignature.Layer :=
  [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.vertex ()) 2,
    between 3 (.cap ()) 1, between 2 (.cap ()) 0]

/-- A cap below a cup. -/
def arcsLayers : List singleSignature.Layer :=
  [between 0 (.cap ()) 0, between 0 (.cup ()) 0]

/-- A single edge upright between a vertex on two strands from below and one on two strands from
above. -/
def verticesLayers : List singleSignature.Layer :=
  [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0,
    between 0 (.vertex ()) 1, between 2 (.cap ()) 0]

/-- The single strands that replace an upright double edge, `a` and `b` standing for the inverses of
`q² - 1 + q⁻²` and `q + 1 + q⁻¹`. -/
def doubleEdgeExpansion (a b : K) : singleSignature.Diagram K :=
  1 - layerProd K rungLayers - a • layerProd K arcsLayers - b • layerProd K verticesLayers

/-- The local relations of the G2 spider, on webs of single and double strands: the loop, monogon,
bigon, triangle, square and pentagon of single strands, the loop of a double strand, the expansion
of a double edge, and the monogon and the bigon whose legs are double.

The last two are not in the source's list (4), which has no relation for a face with a double leg.
By p. 15 such faces reduce as well, since the webs without small faces are a basis.  Both have to be
added: modulo (4) alone the first face is not zero, and modulo (4) and the first the second face is
no multiple of a double strand (`FurtherTheory.G2Spider.doubleMonogon_ne_zero`,
`FurtherTheory.G2Spider.doubleBigon_ne_smul`).

See more: kuperberg-spiders p.14
See more: kuperberg-spiders p.15
Convention: our `v` squares to the source's `q`; where our reading of the source's signs is ambiguous, we take the consistent ones (pentagon: five trees minus five strands beside vertices; expansion: what arcs and vertices kill); the expansion needs both denominators invertible; two faces with double legs are added to (4). -/
inductive Relation :
    List signature.Colour → List signature.Colour → signature.Diagram K → Prop
  /-- (L) the value of a loop. -/
  | loop : Relation [] [] (embedSingle (layerProd K loopLayers -
      (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) • 1))
  /-- (M) a face with one side is zero. -/
  | monogon : Relation [] (singleWord (strands 1)) (embedSingle (layerProd K monogonLayers))
  /-- (B) a face with two sides. -/
  | bigon : Relation (singleWord (strands 1)) (singleWord (strands 1))
      (embedSingle (layerProd K bigonLayers +
        (power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) • 1))
  /-- (T) a face with three sides. -/
  | triangle : Relation [] (singleWord (strands 3)) (embedSingle (layerProd K (polygonLayers 1) -
      (power v 4 + 1 + power v (-4)) • layerProd K [between 0 (.vertex ()) 0]))
  /-- (S) a face with four sides. -/
  | square : Relation [] (singleWord (strands 4)) (embedSingle (layerProd K (polygonLayers 2) +
      (power v 2 + power v (-2)) •
        (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) -
      (power v 2 + 1 + power v (-2)) •
        (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1])))
  /-- (P) a face with five sides. -/
  | pentagon : Relation [] (singleWord (strands 5)) (embedSingle (layerProd K (polygonLayers 3) -
      ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers)))
  /-- The value of a loop of a double strand. -/
  | doubleLoop : Relation [] [] (layerProd K doubleLoopLayers -
      (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
        power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
        power v (-18)) • 1)
  /-- A double edge is expanded into single strands. -/
  | doubleEdge (a b : K) (ha : a * (power v 4 - 1 + power v (-4)) = 1)
      (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
      Relation (singleWord (strands 2)) (singleWord (strands 2))
        (layerProd K doubleEdgeLayers - embedSingle (doubleEdgeExpansion a b))
  /-- A face with one side and a double leg is zero. -/
  | doubleMonogon : Relation [] [Strand.double] (layerProd K (faceLayers [Strand.double]))
  /-- A face with two sides and two double legs is a multiple of a double strand. -/
  | doubleBigon : Relation [] [Strand.double, Strand.double]
      (layerProd K (faceLayers [Strand.double, Strand.double]) -
        (power v 2 + 2 + power v (-2)) • layerProd K [([], .cup Strand.double, [])])

/-- The relations of the G2 spider.

See more: kuperberg-spiders p.14
Convention: our `v` squares to the source's `q`, so its `q ^ a` is our `v ^ (2 * a)`; they depend on `v` only through `v ^ 2 + v ^ (-2)`, so the square root and the orientation of `q` do not matter. -/
def relations : signature.Relations K := fun s t =>
  {m | Relation v s t m}

/-- The relations of the G2 spider on webs of single strands: the combinations of such webs whose
images among all webs are relations.

See more: kuperberg-spiders p.15
See more: kuperberg-spiders p.14
Convention: the restriction of all of the relations (4) to webs of single strands, where internal double edges have been eliminated: a combination is one exactly when its image is one of them; those with double edges then follow in the spider, as the tests show. -/
def singleRelations : singleSignature.Relations K := fun s t =>
  {m | embedSingle m ∈ relations v (singleWord s) (singleWord t)}

/-- A loop is a web. -/
theorem loopLayers_isWeb : singleSignature.IsWeb [] [] loopLayers := by
  repeat' constructor

/-- A monogon is a web. -/
theorem monogonLayers_isWeb : singleSignature.IsWeb [] (strands 1) monogonLayers := by
  repeat' constructor

/-- A bigon is a web. -/
theorem bigonLayers_isWeb : singleSignature.IsWeb (strands 1) (strands 1) bigonLayers := by
  repeat' constructor

/-- The triangle, square and pentagon are webs. -/
theorem polygonLayers_isWeb (m : Fin 3) :
    singleSignature.IsWeb [] (strands (m.1 + 3)) (polygonLayers (m.1 + 1)) := by
  fin_cases m <;> (repeat' constructor)

/-- Webs of single strands are a kind of G2 webs. -/
@[reducible]
instance : Inhabited ((singleSignature = singleSignature) ⊕' (singleSignature = signature)) :=
  ⟨.inl rfl⟩

/-- Webs of single and double strands are the other. -/
@[reducible]
instance : Inhabited ((signature = singleSignature) ⊕' (signature = signature)) :=
  ⟨.inr rfl⟩

/-- The formal angle, in degrees, between two single edges at a vertex, given its third edge. -/
def formalAngle : Strand → ℕ
  | Strand.single => 120
  | Strand.double => 60

/-- The corners of a face fit together. -/
theorem cornerLayers_isWeb : ∀ w done : List Strand,
    signature.IsWeb (done ++ [Strand.single, Strand.single]) (done ++ w) (cornerLayers done w)
  | [], done => by
    simp [cornerLayers, IsWeb, isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod]
  | c :: w, done => by
    have h := cornerLayers_isWeb w (done ++ [c])
    cases c <;> simpa [cornerLayers, IsWeb, isDiag_cons_iff, Piece.dom, Piece.cod] using h

/-- A face is a web. -/
theorem faceLayers_isWeb (w : List Strand) : signature.IsWeb [] w (faceLayers w) :=
  ⟨rfl, rfl, rfl, cornerLayers_isWeb w []⟩

/-- A double edge between two vertices is a web. -/
theorem doubleEdgeLayers_isWeb :
    signature.IsWeb (singleWord (strands 2)) (singleWord (strands 2)) doubleEdgeLayers := by
  repeat' constructor

/-- A loop of a double strand is a web. -/
theorem doubleLoopLayers_isWeb : signature.IsWeb [] [] doubleLoopLayers := by
  repeat' constructor

/-- A G2 web up to isotopy is non-elliptic when no web in its class has a closed loop, an internal
double edge or an elliptic face.  On single strands alone a face is elliptic when it has fewer than
six sides; on both kinds of strands it is when its exterior angles, `180` degrees less the formal
angles, add up to less than `360` degrees.

See more: kuperberg-spiders p.15
Convention: the source's condition of no internal double edge is part of the notion, so these are its basis webs with both types too; faces are internal, an empty loop counts as one without sides; on `singleSignature` (ends of type `1`) every exterior angle is `60°`: below `360°` means under six sides; with such ends a web without internal double edge has no double edge, so these are all basis webs there. In full: on ends of type `1`, the signature `singleSignature`, a web without internal double edge has none, so these are all basis webs there; each corner's formal exterior angle is `60°`, so a face is below `360°` exactly when it has under six sides; with both types the source's condition of no internal double edge is part of the notion; faces are internal, a loop with empty inside counts as a face without sides. -/
def IsNonElliptic {S : PlanarWebSignature}
    [h : Inhabited ((S = singleSignature) ⊕' (S = signature))] {s t : List S.Colour}
    (c : S.WebClass s t) : Prop :=
  ∀ d : S.Web s t, Quot.mk _ d = c → match S, h, s, t, d with
    | _, ⟨.inl rfl⟩, _, _, d =>
      ¬ Contains d (⟨_, loopLayers_isWeb⟩ : singleSignature.Web [] []) ∧
      ¬ Contains d (⟨_, monogonLayers_isWeb⟩ : singleSignature.Web [] (strands 1)) ∧
      ¬ Contains d (⟨_, bigonLayers_isWeb⟩ : singleSignature.Web (strands 1) (strands 1)) ∧
      ∀ m : Fin 3, ¬ Contains d
        (⟨_, polygonLayers_isWeb m⟩ : singleSignature.Web [] (strands (m.1 + 3)))
    | _, ⟨.inr rfl⟩, _, _, d =>
      ¬ Contains d (⟨_, doubleEdgeLayers_isWeb⟩ : signature.Web _ _) ∧
      ¬ Contains d (⟨_, doubleLoopLayers_isWeb⟩ : signature.Web [] []) ∧
      ∀ w : List Strand, (w.map fun c => 180 - formalAngle c).sum < 360 →
        ¬ Contains d (⟨_, faceLayers_isWeb w⟩ : signature.Web [] w)

end Skein.G2
