import Canon.Lemmas.StringNet.SpaceRebase
import Canon.Lemmas.StringNet.SpaceReorient

/-!
# String nets for other auxiliary choices

A coloured graph dual to a cell decomposition is written down with two choices: a direction of
every strand, given by an orientation of the edges, and a first leg at every vertex, given by a
first side of every face. In a pivotal category neither choice matters, and this file gives the
isomorphism between the string-net spaces for two such choices.

## Main definitions

* `StringNet.reorientRebase`: the isomorphism between the string-net spaces for two orientations
  of the edges and two choices of first sides of the faces.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- The isomorphism between the string-net spaces of one cell decomposition written with the
orientations `o`, `o'` of its edges and with the first sides `base`, `base'` of its faces,
`base f` and `base' f` being sides of one face. It sends a coloured graph to the same graph,
written anew: a strand whose edge changes direction gets the dual colour, the pivotal
isomorphism with the double dual being inserted at the end that needs it
(`StringNet.reorient`), and the legs at every vertex are permuted cyclically until the new
first one comes first, by the isomorphisms that the pivotal structure gives
(`StringNet.rebase`).

See more: kirillov-string-net-turaev-viro p.3
See more: kirillov-string-net-turaev-viro p.4
Convention: for string nets in normal form dual to a decomposition, the identifications of Definition 2.1 and (1.3): an oriented edge and the reversed one have dual colours, and the vector at a vertex depends on the cyclic order of the legs only. -/
noncomputable def reorientRebase (h : ∀ f, M.face (base f) = M.face (base' f)) :
    space k C M o base ≃ₗ[k] space k C M o' base' :=
  (reorient k M o o' base).trans (rebase k o' h)

end StringNet
