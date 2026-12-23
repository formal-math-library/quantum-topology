import Canon.RepresentationTheory.Soergel.LightLeaves
import Canon.RepresentationTheory.Soergel.Diagrammatic.Graph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace IsotopyGraph

variable {B : Type u} {L : Type*}

/-- A generator: a vertex with bottom legs `b`, top legs `t` (left to right), a cup or cap of
colour `c`, or a decoration (`0`-valent vertex) labelled `l`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
inductive Gen (B : Type u) (L : Type*) where
  | vertex (b t : List B)
  | cup (c : B)
  | cap (c : B)
  | deco (l : L)

/-- The bottom and top colour sequences of a generator.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
def Gen.ends : Gen B L → List B × List B
  | .vertex b t => (b, t)
  | .cup c => ([], [c, c])
  | .cap c => ([c, c], [])
  | .deco _ => ([], [])

/-- A layer `id_left ⊗ gen ⊗ id_right`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
structure Layer (B : Type u) (L : Type*) where
  /-- The strands to the left. -/
  left : List B
  /-- The generator. -/
  gen : Gen B L
  /-- The strands to the right. -/
  right : List B

/-- The bottom and top colour sequences of a layer.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
def Layer.ends (a : Layer B L) : List B × List B :=
  (a.left ++ (a.gen.ends.1 ++ a.right), a.left ++ (a.gen.ends.2 ++ a.right))

/-- `Chain ls x y`: the layers `ls`, read bottom to top, compose from the bottom boundary `x` to
the top boundary `y`.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
inductive Chain : List (Layer B L) → List B → List B → Prop
  | nil (x : List B) : Chain [] x x
  | cons (a : Layer B L) {ls : List (Layer B L)} {y : List B} :
      Chain ls a.ends.2 y → Chain (a :: ls) a.ends.1 y

/-- The elementary planar isotopies: interchange of two generators on disjoint strands, the two
zigzags, and the rotation of a vertex leg round its right or left side.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
inductive Elementary : List (Layer B L) → List (Layer B L) → Prop
  | interchange (x y z : List B) (g h : Gen B L) :
      Elementary [⟨x, g, y ++ (h.ends.1 ++ z)⟩, ⟨x ++ (g.ends.2 ++ y), h, z⟩]
        [⟨x ++ (g.ends.1 ++ y), h, z⟩, ⟨x, g, y ++ (h.ends.2 ++ z)⟩]
  | zigzagRight (x z : List B) (c : B) : Elementary [⟨x, .cup c, c :: z⟩, ⟨x ++ [c], .cap c, z⟩] []
  | zigzagLeft (x z : List B) (c : B) : Elementary [⟨x ++ [c], .cup c, z⟩, ⟨x, .cap c, c :: z⟩] []
  | bendRight (x z b t : List B) (c : B) : Elementary [⟨x, .vertex b (t ++ [c]), z⟩]
      [⟨x ++ b, .cup c, z⟩, ⟨x, .vertex (b ++ [c]) t, c :: z⟩]
  | bendLeft (x z b t : List B) (c : B) : Elementary [⟨x, .vertex b (c :: t), z⟩]
      [⟨x, .cup c, b ++ z⟩, ⟨x ++ [c], .vertex (c :: b) t, z⟩]

/-- One elementary isotopy applied inside a word.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
def Step (ls ls' : List (Layer B L)) : Prop :=
  ∃ pre post A A', Elementary A A' ∧ ls = pre ++ A ++ post ∧ ls' = pre ++ A' ++ post

/-- Representatives from `x` to `y` whose generators are admissible (`A`).
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
def Rep (A : Gen B L → Prop) (x y : List B) : Type _ :=
  {ls : List (Layer B L) // Chain ls x y ∧ ∀ a ∈ ls, A a.gen}

/-- A graph with boundary, with edges coloured by `B`, decorations labelled by `L` and
admissible generators `A`: a representative up to planar isotopy. `x` is its bottom boundary and
`y` its top boundary.
See more: Elias–Williamson, *Soergel calculus*, Definition 4.1.
Catalogue: rt-def-graph-boundary. -/
def _root_.IsotopyGraph (B : Type u) (L : Type*) (A : Gen B L → Prop) (x y : List B) : Type _ :=
  Quot fun ρ σ : Rep A x y ↦ Step ρ.1 σ.1

/-- The strand-segment graph of a word. Its nodes are the segments `(level, position)` and one node
`inr i` for the generator of layer `i`. Each edge of the planar graph is a chain of segments.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.8.
Catalogue: rt-def-cycle-minimal-cycle-one-color-graph. -/
def segGraph (ls : List (Layer B L)) : SimpleGraph (ℕ × ℕ ⊕ ℕ) :=
  SimpleGraph.fromRel fun u v ↦ ∃ i a, ls[i]? = some a ∧
    ((∃ p < a.left.length, u = .inl (i, p) ∧ v = .inl (i + 1, p)) ∨
      (∃ q < a.right.length, u = .inl (i, a.left.length + a.gen.ends.1.length + q) ∧
        v = .inl (i + 1, a.left.length + a.gen.ends.2.length + q)) ∨
      (∃ j < a.gen.ends.1.length, u = .inl (i, a.left.length + j) ∧ v = .inr i) ∨
      (∃ j < a.gen.ends.2.length, u = .inl (i + 1, a.left.length + j) ∧ v = .inr i))

/-- The gap graph of a word: gap `(i, p)` lies left of strand `p` at level `i`. Its components
are the regions.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.8.
Catalogue: rt-def-cycle-minimal-cycle-one-color-graph. -/
def regionGraph (ls : List (Layer B L)) : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun u v ↦ ∃ i a, ls[i]? = some a ∧
    ((∃ p ≤ a.left.length, u = (i, p) ∧ v = (i + 1, p)) ∨
      (∃ q ≤ a.right.length, u = (i, a.left.length + a.gen.ends.1.length + q) ∧
        v = (i + 1, a.left.length + a.gen.ends.2.length + q)))

/-- The number of strands at level `i` of a word with bottom boundary `x`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.8.
Catalogue: rt-def-cycle-minimal-cycle-one-color-graph. -/
def levelLen (x : List B) (ls : List (Layer B L)) : ℕ → ℕ
  | 0 => x.length
  | i + 1 => ((ls[i]?).map fun a ↦ a.ends.2.length).getD 0

/-- The inside of a closed walk `c` of `segGraph`: the gaps from which the leftward ray crosses
`c` an odd number of times. The outside is the complement.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.8.
Catalogue: rt-def-cycle-minimal-cycle-one-color-graph. -/
def cycleInside (x : List B) (ls : List (Layer B L)) {u : ℕ × ℕ ⊕ ℕ}
    (c : (segGraph ls).Walk u u) : Set (ℕ × ℕ) :=
  {g : ℕ × ℕ | g.1 ≤ ls.length ∧ g.2 ≤ levelLen x ls g.1 ∧
    Odd ((List.range g.2).countP fun q ↦ c.support.any fun w ↦ decide (w = .inl (g.1, q)))}

/-- A minimal cycle: a cycle of `segGraph` (a circle or a closed path with no repeated edge)
whose inside is a single region.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.8.
Catalogue: rt-def-cycle-minimal-cycle-one-color-graph. -/
def IsMinimalCycle (x : List B) (ls : List (Layer B L)) {u : ℕ × ℕ ⊕ ℕ}
    (c : (segGraph ls).Walk u u) : Prop :=
  c.IsCycle ∧ ∀ g ∈ cycleInside x ls c, ∀ g' ∈ cycleInside x ls c, (regionGraph ls).Reachable g g'

/-- A representative of a simple tree with `m = |x| + |y|` boundary lines. For `m = 0` it is empty
and for `m = 1` it is one layer, a boundary dot. For `m ≥ 2` it is a trivalent tree: every vertex
trivalent, and the segments and generators connected and acyclic.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.7.
Catalogue: rt-def-simple-tree. -/
def IsSimpleTreeRep (x y : List B) (ls : List (Layer B L)) : Prop :=
  match x.length + y.length with
  | 0 => ls = []
  | 1 => ∃ a, ls = [a]
  | _ => (∀ a ∈ ls, ∀ b t, a.gen = .vertex b t → b.length + t.length = 3) ∧
      (∀ u v : ℕ × ℕ ⊕ ℕ,
        u.elim (fun g ↦ g.1 ≤ ls.length ∧ g.2 < levelLen x ls g.1) (· < ls.length) →
        v.elim (fun g ↦ g.1 ≤ ls.length ∧ g.2 < levelLen x ls g.1) (· < ls.length) →
        (segGraph ls).Reachable u v) ∧ (segGraph ls).IsAcyclic

/-- The one-colour generators of `DC_1`: univalent dots and trivalent vertices, cups, caps and
decorations, every edge of colour `s`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.3.
Catalogue: rt-def-basic-moves-associativity-needle-dotcontraction-dotextension. -/
def Gen.IsOneColor (s : B) : Gen B L → Prop
  | .vertex b t => (b.length + t.length = 1 ∨ b.length + t.length = 3) ∧ ∀ c ∈ b ++ t, c = s
  | .cup c | .cap c => c = s
  | .deco _ => True

/-- A one-colour graph of colour `s` with `m` bottom and `n` top boundary points (no
decorations; every edge, boundary strands included, has colour `s`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.3.
Catalogue: rt-def-basic-moves-associativity-needle-dotcontraction-dotextension. -/
abbrev _root_.OneColorIsotopyGraph (s : B) (m n : ℕ) : Type _ :=
  IsotopyGraph B Empty (Gen.IsOneColor s) (List.replicate m s) (List.replicate n s)

/-- A one-colour graph is a simple tree if some representative is one.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.7.
Catalogue: rt-def-simple-tree. -/
def _root_.OneColorIsotopyGraph.IsSimpleTree {s : B} {m n : ℕ} (Γ : OneColorIsotopyGraph s m n) :
    Prop :=
  ∃ ρ : Rep (Gen.IsOneColor (L := Empty) s) (List.replicate m s) (List.replicate n s),
    Quot.mk _ ρ = Γ ∧ IsSimpleTreeRep (List.replicate m s) (List.replicate n s) ρ.1

/-- A local move: a subdiagram `start` with bottom boundary `src`, replaced by any of `finish`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-reduction-move. -/
structure LocalMove (B : Type u) (L : Type*) where
  /-- The bottom boundary of the subdiagram. -/
  src : List B
  /-- The subdiagram replaced. -/
  start : List (Layer B L)
  /-- Its replacements. -/
  finish : Set (List (Layer B L))

/-- The word `pre ++ (id_l ⊗ m ⊗ id_q) ++ post`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-reduction-move. -/
def embed (pre post : List (Layer B L)) (l q : List B) (m : List (Layer B L)) :
    List (Layer B L) :=
  pre ++ m.map (fun a ↦ ⟨l ++ a.left, a.gen, a.right ++ q⟩) ++ post

/-- `T` is the set of graphs obtained from `Γ` by applying `μ` at one occurrence of its start.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-reduction-move. -/
def LocalMove.IsResult (μ : LocalMove B L) {A : Gen B L → Prop} {x y : List B}
    (Γ : IsotopyGraph B L A x y) (T : Set (IsotopyGraph B L A x y)) : Prop :=
  ∃ (pre post : List (Layer B L)) (l q : List B), Chain pre x (l ++ (μ.src ++ q)) ∧
    (∃ ρ : Rep A x y, Quot.mk _ ρ = Γ ∧ ρ.1 = embed pre post l q μ.start) ∧
    T = {Γ' | ∃ f ∈ μ.finish, ∃ ρ : Rep A x y, Quot.mk _ ρ = Γ' ∧ ρ.1 = embed pre post l q f}

/-- The six basic (strict) one-colour moves.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.3.
Catalogue: rt-def-basic-moves-associativity-needle-dotcontraction-dotextension. -/
inductive BasicMove
  | associativity | needle | dotContraction | dotExtension | doubleDotRemoval | connecting

/-- The Start and Finish of each basic move of colour `s`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.3.
Catalogue: rt-def-basic-moves-associativity-needle-dotcontraction-dotextension. -/
def BasicMove.toLocalMove (s : B) : BasicMove → LocalMove B Empty
  | .associativity => ⟨[s, s, s], [⟨[], .vertex [s, s] [s], [s]⟩, ⟨[], .vertex [s, s] [s], []⟩],
      {[⟨[s], .vertex [s, s] [s], []⟩, ⟨[], .vertex [s, s] [s], []⟩]}⟩
  | .needle => ⟨[s], [⟨[], .vertex [s] [s, s], []⟩, ⟨[], .cap s, []⟩], {[⟨[], .vertex [s] [], []⟩]}⟩
  | .dotContraction => ⟨[s], [⟨[], .vertex [] [s], [s]⟩, ⟨[], .vertex [s, s] [s], []⟩], {[]}⟩
  | .dotExtension => ⟨[s], [], {[⟨[], .vertex [] [s], [s]⟩, ⟨[], .vertex [s, s] [s], []⟩]}⟩
  | .doubleDotRemoval => ⟨[], [⟨[], .vertex [] [s], []⟩, ⟨[], .vertex [s] [], []⟩], {[]}⟩
  | .connecting => ⟨[s, s], [], {[⟨[], .vertex [s, s] [s], []⟩, ⟨[], .vertex [s] [s, s], []⟩]}⟩

/-- The weak version of a move: the Finish may also be Start with edges broken (cut, two dots).
Its width is the transitive closure: `μ`'s Finish together with every word got from `μ`'s Start
by one or more insertions of a cut (an end dot under a start dot of colour `s`, with any strands
`l`, `r` beside it), anywhere in the word, any number of times.
So its Finish is an infinite set: every nonempty stack of cuts, at any height, with `l`, `r`
unconstrained; p. 40 speaks only of a variant in which certain edges are cut, and the figure
draws the set.
Not claimed: that it equals the Finish column of that figure.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.15 (auxiliary; the
printed notion is the Finish column of the figure of Definition 4.15).
Catalogue: rt-def-broken-basic-moves-weakassociativity-weakdotcontraction. -/
def LocalMove.weaken (s : B) (μ : LocalMove B L) : LocalMove B L :=
  ⟨μ.src, μ.start, μ.finish ∪ {m | Relation.TransGen (fun w w' ↦ ∃ pre post l r, w = pre ++ post ∧
    w' = pre ++ [⟨l, .vertex [s] [], r⟩, ⟨l, .vertex [] [s], r⟩] ++ post) μ.start m}⟩

/-- The broken (weak) basic moves.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.15.
Catalogue: rt-def-broken-basic-moves-weakassociativity-weakdotcontraction. -/
inductive WeakBasicMove
  | weakAssociativity | weakDotContraction | needle | dotExtension | doubleDotRemoval

/-- The local move of each weak basic move of colour `s`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.15.
Catalogue: rt-def-broken-basic-moves-weakassociativity-weakdotcontraction. -/
def WeakBasicMove.toLocalMove (s : B) : WeakBasicMove → LocalMove B Empty
  | .weakAssociativity => (BasicMove.associativity.toLocalMove s).weaken s
  | .weakDotContraction => (BasicMove.dotContraction.toLocalMove s).weaken s
  | .needle => BasicMove.needle.toLocalMove s
  | .dotExtension => BasicMove.dotExtension.toLocalMove s
  | .doubleDotRemoval => BasicMove.doubleDotRemoval.toLocalMove s

/-- Forget the decorations of a layer.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def Layer.erase (a : Layer B L) : Option (Layer B Empty) :=
  match a.gen with
  | .vertex b t => some ⟨a.left, .vertex b t, a.right⟩
  | .cup c => some ⟨a.left, .cup c, a.right⟩
  | .cap c => some ⟨a.left, .cap c, a.right⟩
  | .deco _ => none

section Diagram

variable {M : CoxeterMatrix B} {R : Type*}

variable (M R) in
/-- The string diagram merging `m` strands of colour `s` into one (the start dot for `m = 0`):
`m - 1` merges, nested to the right.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def mergesDiagram (s : B) : (m : ℕ) → M.PlanarGraph R (List.replicate m s) [s]
  | 0 => .layer [] (CoxeterMatrix.GraphPiece.startDot s) [] (.id [s])
  | 1 => .id [s]
  | m + 2 => (StringDiagram.whiskerLeft [s] (mergesDiagram s (m + 1))).comp
      (.layer [] (CoxeterMatrix.GraphPiece.merge s) [] (.id [s]))

variable (M R) in
/-- The string diagram splitting one strand of colour `s` into `n` (the end dot for `n = 0`):
`n - 1` splits, nested to the right.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def splitsDiagram (s : B) : (n : ℕ) → M.PlanarGraph R [s] (List.replicate n s)
  | 0 => .layer [] (CoxeterMatrix.GraphPiece.endDot s) [] (.id [])
  | 1 => .id [s]
  | n + 2 => (StringDiagram.layer [] (CoxeterMatrix.GraphPiece.split s) [] (.id [s, s])).comp
      (StringDiagram.whiskerLeft [s] (splitsDiagram s (n + 1)))

/-- `d` draws the one-colour generator `g` of colour `s` with `GraphPiece`s. A vertex with `m`
legs below and `n` above (a rotated dot or trivalent vertex) is `mergesDiagram m` followed by
`splitsDiagram n`; a cup, cap or decoration `f` is the piece `cup`, `cap` or `poly f`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
inductive IsGenDiagram (s : B) : (g : Gen B R) → M.PlanarGraph R g.ends.1 g.ends.2 → Prop
  | vertex (m n : ℕ) : IsGenDiagram s (.vertex (List.replicate m s) (List.replicate n s))
      ((mergesDiagram M R s m).comp (splitsDiagram M R s n))
  | cup : IsGenDiagram s (.cup s) (.layer [] (CoxeterMatrix.GraphPiece.cup s) [] (.id [s, s]))
  | cap : IsGenDiagram s (.cap s) (.layer [] (CoxeterMatrix.GraphPiece.cap s) [] (.id []))
  | deco (f : R) :
      IsGenDiagram s (.deco f) (.layer [] (CoxeterMatrix.GraphPiece.poly f) [] (.id []))

/-- `d` draws the decorated one-colour word `ls` from `x` to `y` with `GraphPiece`s: each layer
`id_l ⊗ g ⊗ id_r` is the diagram of `g` whiskered by `l` and `r`, and the layers are stacked.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
inductive IsWordDiagram (s : B) : List (Layer B R) → (x y : List B) → M.PlanarGraph R x y → Prop
  | nil (x : List B) : IsWordDiagram s [] x x (.id x)
  | cons (a : Layer B R) {ls : List (Layer B R)} {y : List B} {g d} :
      IsGenDiagram s a.gen g → IsWordDiagram s ls a.ends.2 y d →
      IsWordDiagram s (a :: ls) a.ends.1 y
        ((StringDiagram.whiskerLeft a.left (StringDiagram.whiskerRight g a.right)).comp d)

end Diagram

end IsotopyGraph

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

open IsotopyGraph

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs) (s : B)

local notation "𝓡" => SymmetricAlgebra k (Module.Dual k h)

/-- The value in `D` of a graph drawn with `GraphPiece`s: `CoxeterMatrix.PlanarGraph.eval D.gens`,
read between the Bott–Samelson objects `D.word x`, `D.word y`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def evalDiagram {x y : List B} (d : M.PlanarGraph 𝓡 x y) : D.word x ⟶ D.word y :=
  eqToHom (StringDiagram.foldr_map_tensor_eq_tensorWord D.gens.obj x) ≫ d.eval D.gens ≫
    eqToHom (StringDiagram.foldr_map_tensor_eq_tensorWord D.gens.obj y).symm

/-- `φ` is given by `Γ` with polynomials in its regions: it is the value
`CoxeterMatrix.PlanarGraph.eval D.gens` of the diagram of a representative of `Γ` decorated by
polynomials.
Colour-`s` part only (cf. Elias–Khovanov §4.2): `Γ` ranges over `OneColorIsotopyGraph s m n`.
§4.1 states the notion for all graphs with univalent, trivalent, 4-valent and 6-valent
vertices; that multicolour version is not formalized here.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def IsGivenBy {m n : ℕ} (Γ : OneColorIsotopyGraph s m n)
    (φ : D.word (List.replicate m s) ⟶ D.word (List.replicate n s)) : Prop :=
  ∃ ρ : Rep (Gen.IsOneColor (L := Empty) s) (List.replicate m s) (List.replicate n s),
    Quot.mk _ ρ = Γ ∧ ∃ (ρ' : List (IsotopyGraph.Layer B 𝓡)) (d : M.PlanarGraph 𝓡 _ _),
      ρ'.filterMap Layer.erase = ρ.1 ∧ IsWordDiagram s ρ' _ _ d ∧ φ = D.evalDiagram d

/-- `S` underlies `φ`: `φ` is a `k`-linear combination of morphisms given by graphs of `S`
with polynomials in regions.
Colour-`s` part only (cf. Elias–Khovanov §4.2): `S` ranges over sets of
`OneColorIsotopyGraph s m n`. §4.1 states the notion for all graphs with univalent, trivalent,
4-valent and 6-valent vertices; that multicolour version is not formalized here.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-set-graphs-underlying-morphism. -/
def Underlies {m n : ℕ} (S : Set (OneColorIsotopyGraph s m n))
    (φ : D.word (List.replicate m s) ⟶ D.word (List.replicate n s)) : Prop :=
  φ ∈ Submodule.span k {ψ | ∃ Γ ∈ S, D.IsGivenBy s Γ ψ}

/-- `Γ` reduces to `S`: `S` underlies every morphism that `Γ` underlies.
Colour-`s` part only (cf. Elias–Khovanov §4.2): `Γ` and `S` range over
`OneColorIsotopyGraph s m n`. §4.1 states the notion for all graphs with univalent, trivalent,
4-valent and 6-valent vertices; that multicolour version is not formalized here.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-graph-reducing-set-graphs. -/
def ReducesTo {m n : ℕ} (Γ : OneColorIsotopyGraph s m n) (S : Set (OneColorIsotopyGraph s m n)) :
    Prop :=
  ∀ φ, D.Underlies s {Γ} φ → D.Underlies s S φ

/-- A reduction move in `D`: applying it anywhere sends a graph to a set it reduces to.
Reduction move for colour-`s` graphs only (§4.2). A `μ` whose start is not of colour `s` passes
vacuously, and finish words not of colour `s` are dropped from `T`. Page 34's ⸤within any graph⸥
is not carried here.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose).
Catalogue: rt-def-reduction-move. -/
def IsReductionMove (μ : LocalMove B Empty) : Prop :=
  ∀ (m n : ℕ) (Γ : OneColorIsotopyGraph s m n) (T : Set (OneColorIsotopyGraph s m n)),
    μ.IsResult Γ T → D.ReducesTo s Γ T

end CoxeterMatrix.Realization.DiagrammaticHeckeModel

end
