import Canon.Lemmas.Published5.StringNet.Strands

/-!
# The identity graph of a boundary value on the circle

Vertical strands join the points of a boundary value on the upper circle of the annulus to the same
points on the lower circle. Their class is the identity of the boundary value.

## Main definitions

* `Published5.StringNet.identityGraph`: the graph of vertical strands.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The identity graph of a boundary value `V` on the circle: for every point of `V` a vertical
strand through the annulus, with the object at this point as its colour. The strands end outside the
annulus, at vertices that count as uncoloured.

See more: kirillov-string-net-turaev-viro p.17
Convention: the source names the category and not its identities; they are the product graphs `B × I`. -/
noncomputable def identityGraph (V : CircleValue C) : AnnulusGraph V V where
  toGraphData := strands (V.points.map (vertical 2 (-1)))
  vertex_injective := (exists_verticalGraph V).elim fun G h => h ▸ G.vertex_injective
  vertex_mem := fun _ => mem_univ _
  isPLPath := (exists_verticalGraph V).elim fun G h => h ▸ G.isPLPath
  edge_zero := (exists_verticalGraph V).elim fun G h => h ▸ G.edge_zero
  edge_one := (exists_verticalGraph V).elim fun G h => h ▸ G.edge_one
  edge_injOn := (exists_verticalGraph V).elim fun G h => h ▸ G.edge_injOn
  edge_mem := (exists_verticalGraph V).elim fun G h => h ▸ G.edge_mem
  edge_disjoint := (exists_verticalGraph V).elim fun G h => h ▸ G.edge_disjoint
  nodup_halfEdges := (exists_verticalGraph V).elim fun G h => h ▸ G.nodup_halfEdges
  mem_halfEdges := (exists_verticalGraph V).elim fun G h => h ▸ G.mem_halfEdges
  star := (exists_verticalGraph V).elim fun G h => h ▸ G.star
  agree := verticalGraph_agree V

end Published5.StringNet
