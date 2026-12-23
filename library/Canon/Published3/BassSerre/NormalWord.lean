/-
Reduced and normal words in a graph of groups.
-/
import Canon.Published3.BassSerre.FundamentalGroup
import Mathlib.GroupTheory.Complement

/-!
# Reduced and normal words in a graph of groups

A path in the graph of a graph of groups, together with an element of the group of each vertex on
its way, gives an element of the fundamental group.  The element determines the word if all the
elements but the last one are taken from fixed representatives of the cosets of the edge groups, and
if the word is reduced.

## Main definitions

* `Published3.BassSerre.Transversal Γ`: representatives of the cosets of the edge groups.
* `Published3.BassSerre.IsReducedPath S v l`: reduced paths of representatives and edges.
* `Published3.BassSerre.NormalWord S v`: the normal words that begin at the vertex `v`.
* `Published3.BassSerre.NormalWord.prod`: the element of the fundamental group of a normal word.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}}

/-- The vertex where an edge with a direction begins: for `(e, true)` the tail of `e` and for
`(e, false)` the head. -/
def source : Γ.E × Bool → Γ.V
  | (e, true) => Γ.tail e
  | (e, false) => Γ.head e

/-- The vertex where an edge with a direction ends. -/
def target : Γ.E × Bool → Γ.V
  | (e, true) => Γ.head e
  | (e, false) => Γ.tail e

/-- The homomorphism from the group of an edge with a direction to the group of the vertex where it
begins. -/
def edgeHom : (d : Γ.E × Bool) → Γ.edgeGroup d.1 →* Γ.vertexGroup (source d)
  | (e, true) => Γ.α e
  | (e, false) => Γ.ω e

variable (Γ) in
/-- **Coset representatives** for the normal words of a graph of groups: for every edge `y` with a
direction, from the vertex `P` say, a set of representatives of the left cosets in the group of `P`
of the image of the group of `y`, with the representative `1` of this image itself.

Original citation: Serre, Trees.
See more: standard notion (Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297, §3,
before Proposition 3.3) -/
structure Transversal where
  /-- The representatives. -/
  rep : ∀ d : Γ.E × Bool, Set (Γ.vertexGroup (source d))
  /-- Every left coset has exactly one representative. -/
  isComplement : ∀ d, Subgroup.IsComplement (rep d) (edgeHom d).range
  /-- The representative of the image of the edge group is `1`. -/
  one_mem : ∀ d, 1 ∈ rep d

/-- A **reduced path** from the vertex `v`, for coset representatives `S`: a sequence
`s₁, y₁, …, sₙ, yₙ` where `y₁, …, yₙ` are edges with directions that form a path from `v`, each
`sᵢ` is one of the representatives for `yᵢ`, and `sᵢ₊₁ ≠ 1` whenever `yᵢ₊₁` is `yᵢ` run backwards.

Original citation: Serre, Trees.
See more: standard notion (Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297, §3.2)
Convention: the list consists of the pairs of `yᵢ` and `sᵢ`; a reduced word in the usual sense ends with one more group element, and its elements need not be representatives. -/
def IsReducedPath (S : Transversal Γ) :
    Γ.V → List (Σ d : Γ.E × Bool, Γ.vertexGroup (source d)) → Prop
  | _, [] => True
  | v, x :: l => source x.1 = v ∧ x.2 ∈ S.rep x.1 ∧
      (∀ y ∈ l.head?, y.1 = (x.1.1, !x.1.2) → y.2 ≠ 1) ∧ IsReducedPath S (target x.1) l

/-- The vertex where a path from `v` ends. -/
def endpoint (v : Γ.V) (l : List (Σ d : Γ.E × Bool, Γ.vertexGroup (source d))) : Γ.V :=
  (l.getLast?.map fun x => target x.1).getD v

/-- A **normal word** from the vertex `v`, for coset representatives `S`: a reduced path
`s₁, y₁, …, sₙ, yₙ` from `v` and an element `g` of the group of the vertex where it ends.  It is the
normal form `s₁ y₁ ⋯ sₙ yₙ g` of an element of the fundamental group.

Original citation: Serre, Trees.
See more: standard notion (Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297,
Proposition 3.3; §3.2; Bays, Geometrische Gruppentheorie I)
Convention: the group elements stand to the left of the edges and represent left cosets. -/
structure NormalWord (S : Transversal Γ) (v : Γ.V) where
  /-- The path. -/
  path : List (Σ d : Γ.E × Bool, Γ.vertexGroup (source d))
  /-- The path is reduced. -/
  isReducedPath : IsReducedPath S v path
  /-- The element of the group of the last vertex. -/
  last : Γ.vertexGroup (endpoint v path)

/-- The element `s₁ g_{y₁} ⋯ sₙ g_{yₙ} g` of the fundamental group that a normal word stands for. -/
def NormalWord.prod (T : Set Γ.E) {S : Transversal Γ} {v : Γ.V} (w : NormalWord S v) :
    FundamentalGroup Γ T :=
  (w.path.map fun x => ofVertex T _ x.2 * stableLetter T x.1).prod * ofVertex T _ w.last

end Published3.BassSerre
